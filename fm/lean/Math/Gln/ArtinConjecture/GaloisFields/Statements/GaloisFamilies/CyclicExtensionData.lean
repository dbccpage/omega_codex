import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum F0 DatumLiesOver CanP)
variable [CanP]
def CycJoin : Prop := FIn → ∀ (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (L : DatumLiesOver D D')
  (S S' : Setting B.p) (n : ℕ) (C : Cyc S.F (B.p ^ n)) (τ : S.GK), BelongsToGroundField Δ A → BelongsToGroundField Δ A' → Fits Δ A S → Fits Δ A' S' → Ext S S' →
  D'.nn = D.nn.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion L.hF).toRingHom) →
  C.Cuts S'.F → (∀ v ∈ pPlaces B.p, C.Split v) → C.π ⟨τ, S.K_le_F τ.2⟩ = .ofAdd 1 →
  ∃ Y : ArtinGalois.Fam.Cyc A A' (B.p ^ n), Y.L = L ∧ Y.γ = toAbsoluteGalois B.p τ ∧ Y.Spl
end ArtinGalois.ReciprocityTheoremAssembly
