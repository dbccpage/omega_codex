import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

def F1Cone : Prop :=
  ∀ (R 𝕋 F : Type) [CommRing R] [CommRing 𝕋] [CommRing F] [IsDomain F] (θ : 𝕋 →+* F)
    (Y Y' : ArtinAllFields.OperatorCalculus.Cx R) (f : Y ⟶ Y') (a : 𝕋 →+* End Y) (a' : 𝕋 →+* End Y') (c : 𝕋 →+* End (mappingCone f)),
    (∀ t, mappingCone.inr f ≫ c t = a' t ≫ mappingCone.inr f) →
    (∀ t, c t ≫ (mappingCone.triangle f).mor₃ = (mappingCone.triangle f).mor₃ ≫ (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx R) (1 : ℤ)).map (a t)) →
    ArtinAllFieldsProofs.EfAuto.Absent Y ⇑a ⇑θ → ArtinAllFieldsProofs.EfAuto.Absent Y' ⇑a' ⇑θ → ArtinAllFieldsProofs.EfAuto.Absent (mappingCone f) ⇑c ⇑θ

def F1Isog : Prop :=
  ∀ (R 𝕋 F : Type) [CommRing R] [CommRing 𝕋] [CommRing F] [IsDomain F] (θ : 𝕋 →+* F)
    (Y Y' : ArtinAllFields.OperatorCalculus.Cx R) (f : Y ⟶ Y') (g : Y' ⟶ Y) (c : R) (a : 𝕋 →+* End Y) (a' : 𝕋 →+* End Y') (t₀ : 𝕋),
    (∀ t, f ≫ a' t = a t ≫ f) → θ t₀ ≠ 0 → a t₀ = c • 𝟙 Y → a' t₀ = c • 𝟙 Y' →
    Nonempty (Homotopy (f ≫ g) (c • 𝟙 Y)) → Nonempty (Homotopy (g ≫ f) (c • 𝟙 Y')) →
    (ArtinAllFieldsProofs.EfAuto.Absent Y ⇑a ⇑θ ↔ ArtinAllFieldsProofs.EfAuto.Absent Y' ⇑a' ⇑θ)

def NullAt {R : Type} [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} (u : Y ⟶ Y) (k : ℤ) : Prop :=
  ∃ (h₁ : Y.X k ⟶ Y.X (k - 1)) (h₂ : Y.X (k + 1) ⟶ Y.X k), u.f k = Y.d k (k + 1) ≫ h₂ + h₁ ≫ Y.d (k - 1) k

def F1Null : Prop :=
  ∀ (R : Type) [CommRing R] (Y : ArtinAllFields.OperatorCalculus.Cx R) (u : Y ⟶ Y) (k : ℤ), NullAt u k → homologyMap u k = 0

def F1Stage : Prop :=
  ∀ (R R' : Type) [CommRing R] [CommRing R'] (Φ : ModuleCat.{0} R ⥤ ModuleCat.{0} R') [Φ.Additive]
    (Y : ArtinAllFields.OperatorCalculus.Cx R) (u : Y ⟶ Y) (k : ℤ), NullAt u k → NullAt ((Φ.mapHomologicalComplex _).map u) k

def F1Patch : Prop :=
  ∀ (R : ℕ → Type) [∀ j, CommRing (R j)] (A : Type) [CommRing A] (x : ArtinAllFields.EF.Sh.StageRingProduct R →+* A)
    (Y : ∀ i : ArtinAllFields.EF.Sh.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (u : ∀ i, Y i ⟶ Y i) (k : ℤ),
    (∀ i, NullAt (u i) k) → NullAt ((ArtinAllFields.EF.Sh.patchingFunctor x).map (show Y ⟶ Y from u)) k

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
