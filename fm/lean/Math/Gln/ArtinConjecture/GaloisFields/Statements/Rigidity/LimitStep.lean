import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open ArtinSoluble.Main (Cond ImpLarge)
open Filter
noncomputable section
namespace ArtinGaloisProofs.RigidityLimitStep

def Data (P : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p)
  (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs) (r₀ : Rep p (OE S.E)) (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A]
  (ρ ρ' : (ℕ → G) → GL (Fin p) A) (η : A) (X Y : GL (Fin p) A), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8)
  (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ModEta d9.F S.δ η X ρ ρ' →
  ∀ Y : GL (Fin p) A, (∀ a b, Y.val a b - X.val a b ∈ Ideal.span {η}) →
  P p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S d11 Q r₀ A ρ ρ' η X Y

def AgreeOnTameGenerators : Prop := Data fun _ _ _ _ _ _ _ _ _ _ d9 _ S d11 Q _ _ _ _ _ ρ ρ' _ _ Y =>
  ∀ i : d11.gs, ρ' (fun n => (Q n).τ i) = Y * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) Y⁻¹

def ConjugacyInLimit : Prop := FiniteContinuousCocycles → Data fun _ _ _ _ _ _ _ _ _ _ d9 _ S d11 Q _ _ _ _ _ ρ ρ' _ _ Y =>
  (∀ c ∈ Gal d9.F, ρ' (fun _ => c) = Y * ρ (fun _ => c) * th (ultralimitQuadraticCharacter S.δ fun _ => c) Y⁻¹) →
  (∀ i : d11.gs, ρ' (fun n => (Q n).τ i) = Y * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) Y⁻¹) →
  Conj d9.F S.δ Y ρ ρ'

def TwistedConjugationDifference {n : ℕ} {A : Type} [CommRing A] (δ : Qb) (Y : GL (Fin n) A) (ρ ρ' : (ℕ → G) → GL (Fin n) A) (g : ℕ → G) :
    Matrix (Fin n) (Fin n) A :=
  (ρ' g).val - (Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹).val

def SoclePartAgreesAtLevel : Prop := FiniteContinuousCocycles → Data fun p _ _ _ _ _ _ _ _ _ d9 _ S d11 Q _ A _ _ _ ρ ρ' η _ Y =>
  (∀ i : d11.gs, ρ' (fun n => (Q n).τ i) = Y * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) Y⁻¹) →
  ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ e : S.E,
    ‖(e : Ql p)‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧ TwistedConjugationDifference S.δ Y ρ ρ' g a b - TwistedConjugationDifference S.δ Y ρ ρ' (fun _ => g n) a b = η * algebraMap S.E A e

def ConjugateInLimitOfTame : Prop := AgreeOnTameGenerators → ConjugacyInLimit → ConjugateInLimit

def LimitOfPinning : Prop := SoclePartAgreesAtLevel → ConjugacyInLimit

end ArtinGaloisProofs.RigidityLimitStep
