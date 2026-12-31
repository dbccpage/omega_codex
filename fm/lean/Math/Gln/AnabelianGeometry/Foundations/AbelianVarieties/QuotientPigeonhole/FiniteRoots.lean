import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Dehomogenization

noncomputable section

open MvPolynomial

namespace PadicSections.G.ZarhinThetaJacobians

theorem finite_roots_aeval_last_variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    (h D : ℕ) (G : MvPolynomial (Fin (h + 2)) L) (τ : Fin h → Ω) (w : Ω → Fin (h + 2) → Ω)
    (hG0 : G ≠ 0) (hG : G.IsHomogeneous D) (hτ : AlgebraicIndependent L τ)
    (hw0 : ∀ t, w t 0 = 1) (hwm : ∀ t a, w t (Fin.succ (Fin.castSucc a)) = τ a)
    (hwl : ∀ t, w t (Fin.succ (Fin.last h)) = t) :
    {t : Ω | MvPolynomial.aeval (w t) G = 0}.Finite := by
  set P : Polynomial Ω := Polynomial.map (MvPolynomial.aeval τ).toRingHom
    (optionEquivLeft L (Fin h) (rename finSuccEquivLast
      (Polynomial.eval 1 (finSuccEquiv L (h + 1) G)))) with hP
  have hP0 : P ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.aeval τ : MvPolynomial (Fin h) L →ₐ[L] Ω) := hτ
    intro he
    apply eval_one_finSuccEquiv_ne_zero_of_isHomogeneous G hG0 hG
    apply rename_injective _ finSuccEquivLast.injective
    rw [map_zero]
    apply (optionEquivLeft L (Fin h)).injective
    rw [map_zero]
    apply Polynomial.map_injective (MvPolynomial.aeval τ).toRingHom hinj
    rw [Polynomial.map_zero]; exact he
  have heq : ∀ t, MvPolynomial.aeval (w t) G = P.eval t := by
    intro t
    let φ : MvPolynomial (Fin (h + 2)) L →+* Ω :=
      (Polynomial.evalRingHom t).comp ((Polynomial.mapRingHom (MvPolynomial.aeval τ).toRingHom).comp
        ((optionEquivLeft L (Fin h)).toRingEquiv.toRingHom.comp ((rename finSuccEquivLast).toRingHom.comp
          ((Polynomial.evalRingHom 1).comp (finSuccEquiv L (h + 1)).toRingEquiv.toRingHom))))
    have hφ : (MvPolynomial.aeval (w t)).toRingHom = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ, finSuccEquiv_apply, optionEquivLeft_C]
      · intro i
        induction i using Fin.cases with
        | zero => simp [φ, finSuccEquiv_X_zero, hw0]
        | succ j =>
          induction j using Fin.lastCases with
          | last => simp [φ, -Fin.succ_last, finSuccEquiv_X_succ, finSuccEquivLast_last, optionEquivLeft_X_none, hwl]
          | cast a => simp [φ, finSuccEquiv_X_succ, finSuccEquivLast_castSucc, optionEquivLeft_X_some, hwm]
    have := congrArg (fun f : MvPolynomial (Fin (h + 2)) L →+* Ω => f G) hφ
    simpa [φ, hP] using this
  refine (Polynomial.finite_setOfPred_isRoot hP0).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [Polynomial.IsRoot, ← heq]; exact ht

end PadicSections.G.ZarhinThetaJacobians
