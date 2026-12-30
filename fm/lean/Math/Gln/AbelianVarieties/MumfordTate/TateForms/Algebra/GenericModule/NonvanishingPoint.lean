import Mathlib

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem eval_bind_eq_eval_eval₂ {K V : Type} [Field K] (x : V → K) (h : V → MvPolynomial V K)
    (φ : MvPolynomial V K) :
    MvPolynomial.eval x (MvPolynomial.bind₁ h φ) = MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem exists_point_eval_translates_ne_zero {K V ι : Type} [Field K] [Infinite K] [Fintype ι]
    (D : MvPolynomial V K) (hD : D ≠ 0) (sh : ι → V → K) :
    ∃ a : V → K, ∀ s, MvPolynomial.eval (fun v => a v + sh s v) D ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  let Q : MvPolynomial V K :=
    ∏ s, MvPolynomial.bind₁ (fun v => MvPolynomial.X v + MvPolynomial.C (sh s v)) D
  have hQ : Q = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨s, hs⟩ := hcon x
    rw [map_zero, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [eval_bind_eq_eval_eval₂]
    simpa using hs
  obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.mp hQ
  apply hD
  apply MvPolynomial.funext
  intro x
  have := congrArg (MvPolynomial.eval (fun v => x v - sh s v)) hs
  rw [eval_bind_eq_eval_eval₂, map_zero] at this
  simpa using this

end MumfordTateTateForms.LU
