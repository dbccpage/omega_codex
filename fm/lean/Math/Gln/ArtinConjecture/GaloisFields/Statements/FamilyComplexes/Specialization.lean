import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def InterpolatingComplexExists : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∃ C : Cx D c (RamifiedHeckeFunction D c W0), C.Spec2 W0
def SpecIndepS : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C C' : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → C'.Spec2 W0 → ∀ (L : Type) [Field L] (y : bT D c →+* L),
    (∀ i, C.OccursInDegree i y ↔ C'.OccursInDegree i y) ∧ (C.Simple D.β y ↔ C'.Simple D.β y) ∧ (C.IsUnobstructed₂ D.β y ↔ C'.IsUnobstructed₂ D.β y) ∧
    (C.InE y ↔ C'.InE y) ∧ (C.Good y ↔ C'.Good y)
def LevelZeroDirectSummand : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)),
  (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞 → (∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) →
  ∃ (ι : C.base n (toLevelZeroQuotient n 𝔞) ⟶ C.base 0 (Ideal.Quotient.mk 𝔞)) (π : C.base 0 (Ideal.Quotient.mk 𝔞) ⟶ C.base n (toLevelZeroQuotient n 𝔞)),
    Nonempty (Homotopy (ι ≫ π) (𝟙 _)) ∧
    (∀ (t : AbstractLevelHeckeAlgebra D c n) (t0 : AbstractLevelHeckeAlgebra D c 0), HeckeMapsToLevelZero n t t0 →
      Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opT n t i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opT_isChain n t i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opT 0 t0 i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opT_isChain 0 t0 i; simp only [← Matrix.map_mul, this]))) ∧
      Nonempty (Homotopy (π ≫ toCCHom _ _ _ (fun i => (C.opT n t i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opT_isChain n t i; simp only [← Matrix.map_mul, this]))
        (toCCHom _ _ _ (fun i => (C.opT 0 t0 i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opT_isChain 0 t0 i; simp only [← Matrix.map_mul, this]) ≫ π))) ∧
    (∀ h : RamifiedHeckeFunction D c W0, Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opH n h i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opHc n h i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opH 0 h i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opHc 0 h i; simp only [← Matrix.map_mul, this]))) ∧
      Nonempty (Homotopy (π ≫ toCCHom _ _ _ (fun i => (C.opH n h i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opHc n h i; simp only [← Matrix.map_mul, this]))
        (toCCHom _ _ _ (fun i => (C.opH 0 h i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opHc 0 h i; simp only [← Matrix.map_mul, this]) ≫ π))) ∧
    ∀ g : DworkFamily.St.AbsGaloisRat, GalK D g →
      Nonempty (Homotopy (toCCHom _ _ _ (fun i => (C.opG n g i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opGc n g i; simp only [← Matrix.map_mul, this]) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (C.opG 0 g i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opGc 0 g i; simp only [← Matrix.map_mul, this]))) ∧
      Nonempty (Homotopy (π ≫ toCCHom _ _ _ (fun i => (C.opG n g i).map (toLevelZeroQuotient n 𝔞)) (by
          intro i; have := C.opGc n g i; simp only [← Matrix.map_mul, this]))
        (toCCHom _ _ _ (fun i => (C.opG 0 g i).map (Ideal.Quotient.mk 𝔞)) (by
          intro i; have := C.opGc 0 g i; simp only [← Matrix.map_mul, this]) ≫ π))
def EigensystemBoundsFinite : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (C : Cx D c (RamifiedHeckeFunction D c W0)), C.Spec2 W0 →
  (∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i) ∧
  ∀ χ : Arith D, IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → ∃ M : ℕ, ∀ n, χ.Lev n →
    {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p | ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f}.Finite ∧
    {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p | ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f}.ncard ≤ M ∧
    ∀ φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (t : AbstractLevelHeckeAlgebra D c n), IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
      Module.finrank ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] {f t}) ≤ M
section f53
variable {B : Base} {D : Datum B}
def FixedVectorsOfSet {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (S : Set (GL (Fin n) x.K)) : Submodule ℂ σ.V :=
  ⨅ g ∈ S, LinearMap.ker (σ.π g - 1)
def IsLevelFixedDimension (φ : RamanujanSelberg.G D.K D.N → ℂ) (d : ℕ) : Prop :=
  ∃ σ : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, ArtinGalois.Aut.Loc w φ (σ w)) ∧
    d = ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w), Module.finrank ℂ (FixedVectorsOfSet (σ w) (Ucg (D := D) w))
def Cx.dimH2 {c : Coef B} {H : Type} (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (i : ℕ) : ℕ :=
  Module.finrank L (Submodule.span L (GEy y C.rk C.d C.opT i)) - Module.finrank L (BoundariesAtPoint₂ y C.rk C.d i)
end f53
def SpecializedCohomologyOfCuspForm : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∃ h : ℕ → ℕ, (∀ i < D.β, h i = 0) ∧ h D.β = 1 ∧
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    (IsForm n χ φ → ∀ d, IsLevelFixedDimension φ d → ∀ i, C.dimH2 (f.comp (evN n)) i = h i * d) ∧
    (¬ IsForm n χ φ → ∀ i, C.dimH2 (f.comp (evN n)) i = 0)
end ArtinGalois.Fam
