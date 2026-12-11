import UpperLower654

open Set
namespace TimeScale.Inequalities.Green650.Window
variable {T : TimeScale} (W : Window T)

/-- BP 6.57. A continuous forcing nondecreasing in the shifted state has
an ambient Dirichlet solution, unique on the closed solution interval. -/
theorem theorem657 {f : ℝ → ℝ → ℝ} (A B : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ))
    (hm : ∀ t ∈ W.I, Monotone (f t)) :
    ∃ y v w, IsBVPSolution T f W.a W.b A B y v w ∧
      ∀ x p q, IsBVPSolution T f W.a W.b A B x p q → ∀ t ∈ W.J, x t = y t := by
  let slice : C(W.I, ℝ) := ⟨fun t ↦ f t 0,
    (W.f_cont hf).comp (continuous_id.prodMk continuous_const)⟩
  let M := ‖slice‖
  let K := max |A| |B|
  have hM : 0 ≤ M := norm_nonneg _
  have hK : 0 ≤ K := (abs_nonneg A).trans (le_max_left _ _)
  -- Give the lower barrier its final boundary values in the frozen solve.
  let l := green T W.a W.d (-K) (-K) (fun _ ↦ M)
  let v := velocity T W.a W.d (-K) (-K) (fun _ ↦ M)
  have hl : IsBVPSolution T (fun _ _ ↦ M) W.a W.b (-K) (-K) l v (fun _ ↦ M) :=
    frozen W.ha W.had (isRdContinuous_const T M)
  have nonpos : ∀ t ∈ W.J, l t ≤ 0 :=
    W.shifted_maximum hl.toIsC2rd (hl.left.le.trans (neg_nonpos.mpr hK))
      (hl.right.le.trans (neg_nonpos.mpr hK)) (fun _ _ _ ↦ hM)
  have hu : IsC2rd T (fun t ↦ -l t) (fun t ↦ -v t) (fun _ ↦ -M) :=
    ⟨fun t ht ↦ (hl.hasDeltaDerivAt t ht).neg,
     fun t ht ↦ (hl.hasDeltaDerivAt_deriv t ht).neg, isRdContinuous_const T (-M)⟩
  have bound (t : ℝ) (ht : t ∈ W.I) : |f t 0| ≤ M := slice.norm_coe_le_norm ⟨t,ht⟩
  have lo : IsLowerSolution T f W.a W.b l v (fun _ ↦ M) := by
    refine ⟨hl.toIsC2rd, fun t ht ↦ ?_⟩
    exact (hm t ht (nonpos _ (W.jump ⟨t,ht⟩).property)).trans (abs_le.mp (bound t ht)).2
  have up : IsUpperSolution T f W.a W.b (fun t ↦ -l t) (fun t ↦ -v t) (fun _ ↦ -M) := by
    refine ⟨hu, fun t ht ↦ ?_⟩
    exact (abs_le.mp (bound t ht)).1.trans (hm t ht (neg_nonneg.mpr (nonpos _ (W.jump ⟨t,ht⟩).property)))
  have endsA := abs_le.mp (show |A| ≤ K from le_max_left _ _)
  have endsB := abs_le.mp (show |B| ≤ K from le_max_right _ _)
  obtain ⟨y,p,q,hy,_⟩ := W.theorem654 hf lo up
    (fun t ht ↦ (nonpos t ht).trans (neg_nonneg.mpr (nonpos t ht)))
    (by simpa [hl.left] using endsA) (by simpa [hl.right] using endsB)
  exact ⟨y,p,q,hy,fun _ _ _ hx _ ht ↦ bvp_unique W.ha W.hb W.hab hm hx hy _ ht.1 ht.2.1 ht.2.2⟩

#print axioms theorem657
end TimeScale.Inequalities.Green650.Window
