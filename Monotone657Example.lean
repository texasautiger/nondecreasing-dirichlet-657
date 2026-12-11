import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MonotoneDirichletExample

noncomputable def forcing (u : ℝ) : ℝ := 12 * Real.sqrt (max u 0)

theorem forcing_continuous : Continuous forcing :=
  continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.max continuous_const))

theorem forcing_monotone : Monotone forcing := by
  intro u v h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le_max_right 0 h)) (by norm_num)

theorem forcing_flat {u : ℝ} (hu : u ≤ 0) : forcing u = 0 := by
  simp [forcing, max_eq_right hu]

/-- Classical Cauchy data at zero are shared by distinct global solutions. -/
theorem cauchy_counterexample :
    ∃ x v y w : ℝ → ℝ,
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (forcing (x t)) t) ∧
      (∀ t, HasDerivAt y (w t) t ∧ HasDerivAt w (forcing (y t)) t) ∧
      x 0 = y 0 ∧ v 0 = w 0 ∧ x 1 ≠ y 1 := by
  refine ⟨fun _ => 0, fun _ => 0, fun t => t^4, fun t => 4*t^3, ?_, ?_, ?_⟩
  · intro t
    simp only [forcing_flat (le_refl (0 : ℝ))]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  · intro t
    constructor
    · exact hasDerivAt_pow 4 t
    · have h : forcing (t^4) = 12*t^2 := by
        unfold forcing
        rw [max_eq_left (by positivity : 0 ≤ t^4), show t^4 = (t^2)^2 by ring,
          Real.sqrt_sq (sq_nonneg t)]
      rw [h]
      convert (hasDerivAt_pow 3 t).const_mul 4 using 1
      ring
  · norm_num

#print axioms forcing_continuous
#print axioms forcing_monotone
#print axioms forcing_flat
#print axioms cauchy_counterexample

end MonotoneDirichletExample
