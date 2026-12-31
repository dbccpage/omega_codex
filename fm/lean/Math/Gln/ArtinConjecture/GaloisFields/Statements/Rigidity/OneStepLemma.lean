import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PoitouTateDuality
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntegralModelContinuity
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.EulerCharacteristic

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.RigidityModEta
variable {p : ℕ} [Fact p.Prime]

def Conj {A : Type} [CommRing A] (F : Fld) (δ : Qb) (X : GL (Fin p) A) (ρ ρ' : (ℕ → G) → GL (Fin p) A) : Prop :=
  ∀ g ∈ EventuallyGaloisSequences F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹
def ModEta {A : Type} [CommRing A] (F : Fld) (δ : Qb) (η : A) (X : GL (Fin p) A) (ρ ρ' : (ℕ → G) → GL (Fin p) A) :
    Prop :=
  ∀ g ∈ EventuallyGaloisSequences F, ∀ a b, (ρ' g).val a b - (X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹).val a b ∈ Ideal.span {η}

def RigidityPremises (C : Cond) : Prop := ImpLarge C ∧ SeedStep ∧ ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) ∧
  ArtinGalois.Newton.LemmaB7_1 ∧ ArtinGalois.Newton.LemmaB7_2 ∧ ArtinGaloisProofs.SelmerVanishingRigidity.Claims8

def ConjugateOfSocleCongruence (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ModEta d9.F S.δ η X ρ ρ' → ∃ Y : GL (Fin p) A, Conj d9.F S.δ Y ρ ρ'

def FiniteContinuousCocycles : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) (X : Type) [AddCommGroup X] [Finite X] (a : G → X → X),
  FiniteDimensional ℚ F → C1S F (fun P => (p : Zb) ∈ P) a →
  Set.Finite {z : G → X | Z1 (Gal F) a z ∧ C1S F (fun P => (p : Zb) ∈ P) z ∧ ∀ g ∉ Gal F, z g = 0}

def IsSocleCocycle {A : Type} [CommRing A] {E : Cf p} [Algebra E A] (F : Fld) (δ : Qb) (η : A) (X : GL (Fin p) A)
    (ρ ρ' : (ℕ → G) → GL (Fin p) A) (z : G → Matrix (Fin p) (Fin p) E) : Prop :=
  ∀ c ∈ Gal F, (ρ' fun _ => c).val =
    (1 + (z c).map fun x => η * algebraMap E A x) * (X * ρ (fun _ => c) * th (ultralimitQuadraticCharacter δ fun _ => c) X⁻¹).val

def UltraContinuityTransfer : Prop := FiniteContinuousCocycles → ∀ C : Cond, RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ModEta d9.F S.δ η X ρ ρ' →
    ∃ z : G → Matrix (Fin p) (Fin p) S.E, IsSocleCocycle d9.F S.δ η X ρ ρ' z ∧
      ContinuousOn (fun g => (z g).map fun x : S.E => (x : Ql p)) (Gal d9.F) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal d9.F, ∀ g ∈ Gal d9.F, z (g * u) = z g

def ConjugateOnConstants : Prop := ∀ C : Cond, RigidityPremises C → ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ModEta d9.F S.δ η X ρ ρ' →
  ∀ z : G → Matrix (Fin p) (Fin p) S.E, IsSocleCocycle d9.F S.δ η X ρ ρ' z →
    ContinuousOn (fun g => (z g).map fun x : S.E => (x : Ql p)) (Gal d9.F) →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal d9.F, ∀ g ∈ Gal d9.F, z (g * u) = z g) →
    ∃ Y : GL (Fin p) A, (∀ a b, Y.val a b - X.val a b ∈ Ideal.span {η}) ∧
      ∀ c ∈ Gal d9.F, ρ' (fun _ => c) = Y * ρ (fun _ => c) * th (ultralimitQuadraticCharacter S.δ fun _ => c) Y⁻¹

def ConjugateInLimit : Prop := FiniteContinuousCocycles → ∀ C : Cond, RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ModEta d9.F S.δ η X ρ ρ' →
  ∀ Y : GL (Fin p) A, (∀ a b, Y.val a b - X.val a b ∈ Ideal.span {η}) →
    (∀ c ∈ Gal d9.F, ρ' (fun _ => c) = Y * ρ (fun _ => c) * th (ultralimitQuadraticCharacter S.δ fun _ => c) Y⁻¹) →
    Conj d9.F S.δ Y ρ ρ'

def ContinuousRigidityOfSelmerVanishing : Prop := ∀ C : Cond, RigidityPremises C → ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes C → LemmaB8_1Lc C

def RigJoin : Prop := FiniteContinuousCocycles → UltraContinuityTransfer → ConjugateOnConstants → ConjugateInLimit → ContinuousRigidityOfSelmerVanishing

def RigUp : Prop := ContinuousRigidityOfSelmerVanishing → ArtinGalois.Sel.RigidityOfContinuousRigidity → ArtinGalois.BNodes30.RigidityOfSelmerVanishing

end ArtinGaloisProofs.RigidityModEta
