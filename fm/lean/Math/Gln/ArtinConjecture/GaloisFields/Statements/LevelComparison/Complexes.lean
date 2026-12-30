import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}
def toLevelZeroQuotient (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : LevelWeightDiamondAlgebra D c n →+* LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞 :=
  (Ideal.Quotient.mk 𝔞).comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _))
def sn0 (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* LevelWeightDiamondAlgebra D c 0 :=
  (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _)
def Cx.base (C : Cx D c H) (n : ℕ) {A : Type} [CommRing A] (f : LevelWeightDiamondAlgebra D c n →+* A) : CochainComplex (ModuleCat A) ℕ :=
  toCC (C.rk n) (fun i => (C.d n i).map f) (fun i => by rw [← Matrix.map_mul, C.dd n i, Matrix.map_zero _ (map_zero f)])
def HeckeMapsToLevelZero (n : ℕ) (t : AbstractLevelHeckeAlgebra D c n) (t0 : AbstractLevelHeckeAlgebra D c 0) : Prop :=
  ∃ P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n), AbstractLevelHeckeAlgebra.mk D c P = t ∧
    AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (sn0 n)) (fun x => match x with
      | Sum.inl (w, i) => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 then MvPolynomial.X (Sum.inl (⟨w.1, h⟩, i)) else 0
      | Sum.inr w => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 then MvPolynomial.X (Sum.inr ⟨w.1, h⟩) else 0) P) = t0
def ComplexDirectSummandModIdeal (Spec : Cx D c H → Prop) : Prop := ∀ (C : Cx D c H), Spec C → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)),
  (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞 → (∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) →
  ∃ (ι : C.base n (toLevelZeroQuotient n 𝔞) ⟶ C.base 0 (Ideal.Quotient.mk 𝔞)) (π : C.base 0 (Ideal.Quotient.mk 𝔞) ⟶ C.base n (toLevelZeroQuotient n 𝔞)),
    Nonempty (Homotopy (ι ≫ π) (𝟙 _)) ∧
    (∀ (t : AbstractLevelHeckeAlgebra D c n) (t0 : AbstractLevelHeckeAlgebra D c 0), HeckeMapsToLevelZero n t t0 →
      Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opT n t i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opT_isChain n t i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opT 0 t0 i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opT_isChain 0 t0 i; simp only [← Matrix.map_mul, this])))) ∧
    (∀ h : H, Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opH n h i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opHc n h i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opH 0 h i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opHc 0 h i; simp only [← Matrix.map_mul, this])))) ∧
    ∀ g : DworkFamily.St.AbsGaloisRat, GalK D g → Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opG n g i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opGc n g i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opG 0 g i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opGc 0 g i; simp only [← Matrix.map_mul, this])))
def ComplexRanksBounded (Spec : Cx D c H → Prop) : Prop := ∀ (C : Cx D c H), Spec C →
  (∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i) ∧
  ∀ χ : Arith D, ∃ M : ℕ, ∀ n, χ.Lev n →
    {f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p | ∃ φ, IsForm n χ φ ∧ EvF n χ φ f}.ncard ≤ M ∧
    ∀ φ (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p) (t : AbstractLevelHeckeAlgebra D c n), IsForm n χ φ → EvF n χ φ f →
      Module.finrank ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] {f t}) ≤ M
end ArtinGalois.Fam
