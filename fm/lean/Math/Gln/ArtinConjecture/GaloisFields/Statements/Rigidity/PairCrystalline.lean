import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.PairRingCrystallinity

def PairCrys : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A],
  FiniteDimensional ℚ_[p] E → FiniteDimensional E A →
  (∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A) →
  ∀ (F : Fld) (P : Ideal Zb), FiniteDimensional ℚ F → P.IsMaximal → (p : Zb) ∈ P →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ (ρ₁ ρ₂ : Rep p A) (r : Rep p E) (w : G → Matrix (Fin p) (Fin p) E),
  CrysAAt E A F P ρ₁ → CrysAAt E A F P ρ₂ →
  (∀ g ∈ Gal F, (ρ₁ g).val = (1 + (w g).map fun x => η * algebraMap E A x) * (ρ₂ g).val) →
  (∀ g ∈ Gal F, ∀ a b, (ρ₂ g).val a b - algebraMap E A ((r g).val a b) ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρε : Rep p (DualNumber E),
  (∀ g ∈ Gal F, (ρε g).val = (1 + (w g).map fun x => (TrivSqZeroExt.inr x : DualNumber E)) *
    (r g).val.map (algebraMap E (DualNumber E))) →
  CrysAAt E (DualNumber E) F P ρε

def ConjugateOnConstantsOfCrystalline : Prop := PairCrys → ArtinGaloisProofs.RigidityModEta.ConjugateOnConstants

end ArtinGaloisProofs.PairRingCrystallinity
