import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.PolynomialInduction
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem T_eq (m : ℕ) (w : PlaceOutsideLevel D m) (i : Fin D.N) :
    T D c m w (i.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))) := by
  unfold T
  rw [dif_pos ⟨by omega, by omega⟩]
  exact congrArg (fun j => AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) (Fin.ext (by simp))

theorem forall_mvPolynomial_of_variables {C : Cx D c H} {n : ℕ} {R : Type} [CommRing R] {hn : LevelWeightDiamondAlgebra D c n →+* R} {h0 : LevelWeightDiamondAlgebra D c 0 →+* R}
    {ι : C.base n hn ⟶ C.base 0 h0} {π : C.base 0 h0 ⟶ C.base n hn} (hsc : ∀ a, hn a = h0 (sn0 n a))
    (Φ : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →+* MvPolynomial (Gen D 0) (LevelWeightDiamondAlgebra D c 0))
    (hΦC : ∀ a, Φ (MvPolynomial.C a) = MvPolynomial.C (sn0 n a))
    (hgen : ∀ x : Gen D n, Good C n hn h0 ι π (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x)) (AbstractLevelHeckeAlgebra.mk D c (Φ (MvPolynomial.X x)))) :
    ∀ P, Good C n hn h0 ι π (AbstractLevelHeckeAlgebra.mk D c P) (AbstractLevelHeckeAlgebra.mk D c (Φ P)) := by
  intro P
  refine MvPolynomial.induction_on (motive := fun P => Good C n hn h0 ι π (AbstractLevelHeckeAlgebra.mk D c P) (AbstractLevelHeckeAlgebra.mk D c (Φ P))) P
    (fun a => ?_) (fun p q hp hq => ?_) (fun p x hp => ?_)
  · rw [hΦC]
    exact good_alg hsc a
  · rw [map_add]
    have e1 : AbstractLevelHeckeAlgebra.mk D c (p + q) = AbstractLevelHeckeAlgebra.mk D c p + AbstractLevelHeckeAlgebra.mk D c q := map_add (Ideal.Quotient.mk _) p q
    have e2 : AbstractLevelHeckeAlgebra.mk D c (Φ p + Φ q) = AbstractLevelHeckeAlgebra.mk D c (Φ p) + AbstractLevelHeckeAlgebra.mk D c (Φ q) := map_add (Ideal.Quotient.mk _) _ _
    rw [e1, e2]
    exact good_add hp hq
  · rw [map_mul]
    have e1 : AbstractLevelHeckeAlgebra.mk D c (p * MvPolynomial.X x) = AbstractLevelHeckeAlgebra.mk D c p * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x) :=
      map_mul (Ideal.Quotient.mk _) _ _
    have e2 : AbstractLevelHeckeAlgebra.mk D c (Φ p * Φ (MvPolynomial.X x)) = AbstractLevelHeckeAlgebra.mk D c (Φ p) * AbstractLevelHeckeAlgebra.mk D c (Φ (MvPolynomial.X x)) :=
      map_mul (Ideal.Quotient.mk _) _ _
    rw [e1, e2]
    exact good_mul hp (hgen x)

theorem levelZeroDirectSummand_of (hops : OpsIn2) (hGS : GalStabIn) (hOF : OpenFin) (hGP : GaloisConjugationOfOperators) (hRC : ResCor) (hE4 : IdempotentSandwichIdentity) : LevelZeroDirectSummand := by
  intro B D c W0 hD hNS C hC n 𝔞 hpn hk
  obtain ⟨ι, π, hιπ, hω⟩ := main_levels hops hGS hOF hGP hRC hE4 W0 hD C hC n 𝔞 hpn hk
  have hgen : ∀ x : Gen D n, Good C n (toLevelZeroQuotient n 𝔞) (Ideal.Quotient.mk 𝔞) ι π (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x))
      (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (match x with
        | Sum.inl (w, i) => Sum.inl (⟨w.1, gn0 w.2⟩, i)
        | Sum.inr w => Sum.inr ⟨w.1, gn0 w.2⟩))) := by
    rintro (⟨w, i⟩ | w)
    · have h := hω (Sum.inl (w, i))
      show Good C n (toLevelZeroQuotient n 𝔞) (Ideal.Quotient.mk 𝔞) ι π (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))))
        (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (⟨w.1, gn0 w.2⟩, i))))
      rw [← T_eq n w i, ← T_eq 0 ⟨w.1, gn0 w.2⟩ i]
      exact h
    · exact hω (Sum.inr (Sum.inl w))
  refine ⟨ι, π, ScalarRestrictionHomotopy.homotopy hιπ, fun t t0 htt => ?_, fun h => ?_, fun g hg => ?_⟩
  · suffices hG : Good C n (toLevelZeroQuotient n 𝔞) (Ideal.Quotient.mk 𝔞) ι π t t0 from ⟨ScalarRestrictionHomotopy.homotopy hG.1, ScalarRestrictionHomotopy.homotopy hG.2⟩
    obtain ⟨P, rfl, rfl⟩ := htt
    refine forall_mvPolynomial_of_variables (fun a => rfl) _ (fun a => ?_) (fun x => ?_) P
    · rw [MvPolynomial.eval₂Hom_C]; rfl
    · rw [MvPolynomial.eval₂Hom_X']
      rcases x with ⟨w, i⟩ | w
      · dsimp only
        rw [dif_pos (gn0 w.2)]
        exact hgen (Sum.inl (w, i))
      · dsimp only
        rw [dif_pos (gn0 w.2)]
        exact hgen (Sum.inr w)
  · have := hω (Sum.inr (Sum.inr (Sum.inl h)))
    exact ⟨ScalarRestrictionHomotopy.homotopy this.1, ScalarRestrictionHomotopy.homotopy this.2⟩
  · have := hω (Sum.inr (Sum.inr (Sum.inr ⟨g, hg, galK_inv hg⟩)))
    exact ⟨ScalarRestrictionHomotopy.homotopy this.1, ScalarRestrictionHomotopy.homotopy this.2⟩

end ArtinGaloisProofs.ResCorHomologicalComparison
