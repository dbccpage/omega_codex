import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LimitStep

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.EtaPartContinuity

def EtaPartContinuous : Prop := ArtinGaloisProofs.RigidityModEta.FiniteContinuousCocycles → ∀ C : Cond, ArtinGaloisProofs.RigidityModEta.RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1)
  (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ArtinGaloisProofs.RigidityModEta.ModEta d9.F S.δ η X ρ ρ' →
  ∀ z : G → Matrix (Fin p) (Fin p) S.E, ArtinGaloisProofs.RigidityModEta.IsSocleCocycle d9.F S.δ η X ρ ρ' z →
    ContinuousOn (fun g => (z g).map fun x : S.E => (x : Ql p)) (Gal d9.F)

def LevelCocyclesLosTransfer : Prop := ∀ C : Cond, ArtinGaloisProofs.RigidityModEta.RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1)
  (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ArtinGaloisProofs.RigidityModEta.ModEta d9.F S.δ η X ρ ρ' →
  ∀ z : G → Matrix (Fin p) (Fin p) S.E, ArtinGaloisProofs.RigidityModEta.IsSocleCocycle d9.F S.δ η X ρ ρ' z →
  ∀ ε : ℝ, 0 < ε → ∃ (Xf : Type) (_ : AddCommGroup Xf) (_ : Finite Xf) (a : G → Xf → Xf)
    (π : Matrix (Fin p) (Fin p) S.E → Xf),
    C1S d9.F (fun P => (p : Zb) ∈ P) a ∧
    (∀ c ∈ Gal d9.F, ∀ c' ∈ Gal d9.F, π (z c) = π (z c') → ∀ i j,
      ‖((z c i j : S.E) : Ql p) - ((z c' i j : S.E) : Ql p)‖ < ε) ∧
    ∃ w : ℕ → G → Xf, (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Z1 (Gal d9.F) a (w n) ∧
      C1S d9.F (fun P => (p : Zb) ∈ P) (w n) ∧ ∀ g ∉ Gal d9.F, w n g = 0) ∧
      ∀ c ∈ Gal d9.F, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), w n c = π (z c)

def TauConj : Prop := ∀ C : Cond, ArtinGaloisProofs.RigidityModEta.RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1)
  (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ArtinGaloisProofs.RigidityModEta.ModEta d9.F S.δ η X ρ ρ' →
  ∀ i, ρ' (fun n => (Q n).τ i) = X * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) X⁻¹

def LevelOfTau : Prop := ∀ C : Cond, ArtinGaloisProofs.RigidityModEta.RigidityPremises C → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1)
  (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ → IsContinuousTameTypeDeformation S.E A S.δ S.s d9.F Q r₀ d ρ' →
  ∀ η : A, η ≠ 0 → η ∈ IsLocalRing.maximalIdeal A → (∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) →
  ∀ X : GL (Fin p) A, ArtinGaloisProofs.RigidityModEta.ModEta d9.F S.δ η X ρ ρ' →
  (∀ i, ρ' (fun n => (Q n).τ i) = X * ρ (fun n => (Q n).τ i) * th (ultralimitQuadraticCharacter S.δ fun n => (Q n).τ i) X⁻¹) →
  ∀ z : G → Matrix (Fin p) (Fin p) S.E, ArtinGaloisProofs.RigidityModEta.IsSocleCocycle d9.F S.δ η X ρ ρ' z →
  ∀ ε : ℝ, 0 < ε → ∃ (Xf : Type) (_ : AddCommGroup Xf) (_ : Finite Xf) (a : G → Xf → Xf)
    (π : Matrix (Fin p) (Fin p) S.E → Xf),
    C1S d9.F (fun P => (p : Zb) ∈ P) a ∧
    (∀ c ∈ Gal d9.F, ∀ c' ∈ Gal d9.F, π (z c) = π (z c') → ∀ i j,
      ‖((z c i j : S.E) : Ql p) - ((z c' i j : S.E) : Ql p)‖ < ε) ∧
    ∃ w : ℕ → G → Xf, (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Z1 (Gal d9.F) a (w n) ∧
      C1S d9.F (fun P => (p : Zb) ∈ P) (w n) ∧ ∀ g ∉ Gal d9.F, w n g = 0) ∧
      ∀ c ∈ Gal d9.F, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), w n c = π (z c)

def UltraContinuityOfEtaContinuous : Prop := EtaPartContinuous → ArtinGaloisProofs.RigidityModEta.UltraContinuityTransfer
def LevelJ : Prop := LevelCocyclesLosTransfer → EtaPartContinuous
def LevelCocyclesOfTameConjugacy : Prop := TauConj → LevelOfTau → LevelCocyclesLosTransfer
def TameConjugacyOfAgreement : Prop := ArtinGaloisProofs.RigidityLimitStep.AgreeOnTameGenerators → TauConj

end ArtinGaloisProofs.EtaPartContinuity
