# Uniqueness under ordinary nondecrease for a Dirichlet problem on time scales

John M. Davis · December 11, 2026

[Paper (PDF)](paper/nondecreasing-dirichlet-657.pdf) · [LaTeX source](paper/nondecreasing-dirichlet-657.tex) · [Axiom audit](audit.txt)

Bohner and Peterson’s Theorem 6.57 gives Dirichlet existence for continuous forcing nondecreasing in the state and uniqueness under strict increase. The note gives existence and uniqueness on the full closed boundary interval under ordinary nondecrease. The proof uses barriers from a constant-forcing problem and an energy identity. On the real line, the continuous nondecreasing forcing 12√max(u,0) admits two distinct solutions with zero initial data, even though the Dirichlet solution with zero boundary data is unique.

## Verification

[Monotone657.lean](Monotone657.lean) proves the ambient time scale existence theorem with uniqueness of solution values on the boundary interval. [Monotone657Example.lean](Monotone657Example.lean) checks the properties of the real forcing and the two classical Cauchy solutions. The [audit script](scripts/audit_axioms.lean) reports the axiom dependencies of the boundary value theorem and four declarations for the example.

The Lake project uses Lean 4.36.0 with the [pinned AFTS library](https://github.com/timescales-lean/TimeScales/tree/28a1f47482f58a00d91088b7914eacc8bb51e6c1) and the [pinned 6.54 companion](https://github.com/texasautiger/upper-lower-solutions-654/tree/7bd138489dd90333b7bbd32f72a0a0209a8aef5b). From the repository root, run

~~~sh
lake update
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
~~~

## Licenses

Copyright 2026 John M. Davis. The original Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). The LaTeX exposition and PDF are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The dependency repositories retain their licenses.
