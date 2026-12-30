import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def crossedHomRestrictionIso : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (V U : Subgroup F) (hUV : U ≤ V),
    IsOpen (V : Set F) → IsOpen (U : Set F) →
    ∀ hN : (∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U),
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → (∀ u : U, ψ ⟨u, hUV u.2⟩ = 1) →
      (∀ φ ∈ crossedHomSubmodule p V ψ, (∀ u : U, φ ⟨u, hUV u.2⟩ = 0) ↔ φ ∈ coboundarySubmodule p V ψ) ∧
      ∀ f : U → ℂ_[p], isContinuousHomToCp p U f →
        (∀ (v : V) (u : U), f ⟨(v : F) * u * (v : F)⁻¹, hN v v.2 u u.2⟩ =
          (ψ v : ℂ_[p]) * f u) →
        ∃ φ ∈ crossedHomSubmodule p V ψ, ∀ u : U, φ ⟨u, hUV u.2⟩ = f u

def crossedHomHasWeights : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        PreservesSubgroupChar p ρ H V ψ) →
      ∃ (d : ℕ) (ks : Fin d → ℤ), HasCohomologyWeights p ρ V ψ d ks

def traceSqSubEqWeightSum : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (V : Subgroup F) (e : ℕ) (g : Fin e → V), IsOpen (V : Set F) → IsFreeProPBasis p V e g →
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
    ∀ T : Matrix (Fin e) (Fin e) ℂ_[p],
      (∀ φ ∈ crossedHomSubmodule p V ψ, ∀ (k : ℤ) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
        H ≤ H0 → (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ) →
        ∃ a : ℂ_[p], Matrix.vecMul (fun j => φ (g j)) T =
          (k : ℂ_[p]) • (fun j => φ (g j)) + a • (fun j => (ψ (g j) : ℂ_[p]) - 1)) →
      Matrix.vecMul (fun j => (ψ (g j) : ℂ_[p]) - 1) T = 0 →
      ∀ (d : ℕ) (ks : Fin d → ℤ), HasCohomologyWeights p ρ V ψ d ks →
        Matrix.trace (T * T - T) = (weightQuadraticSum ks : ℂ_[p])

def weightSumUniqueness : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      ∀ (d : ℕ) (ks : Fin d → ℤ) (d' : ℕ) (ks' : Fin d' → ℤ),
        HasCohomologyWeights p ρ V ψ d ks → HasCohomologyWeights p ρ V ψ d' ks' → weightQuadraticSum ks = weightQuadraticSum ks'

def finiteOrderCharacterExtensions {F : Type} [Group F] [TopologicalSpace F] (V V' : Subgroup F) (h : V' ≤ V)
    (ψ' : V' →* ℂ_[p]ˣ) : Type :=
  {ψ : V →* ℂ_[p]ˣ // IsPPowerOrderChar p V ψ ∧ ∀ v : V', ψ ⟨v, h v.2⟩ = ψ' v}

def weightSumShapiro : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ (V V' : Subgroup F) (h : V' ≤ V), IsOpen (V : Set F) → IsOpen (V' : Set F) →
      (∀ v ∈ V, ∀ u ∈ V', v * u * v⁻¹ ∈ V') →
      (∃ t ∈ V, ∀ v ∈ V, ∃ n : ℤ, v * (t ^ n)⁻¹ ∈ V') →
      (∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        actionPreservesSubgroup p ρ H V ∧ actionPreservesSubgroup p ρ H V') →
      ∀ ψ' : V' →* ℂ_[p]ˣ, IsPPowerOrderChar p V' ψ' → Nonempty (finiteOrderCharacterExtensions p V V' h ψ') →
        cohomologyWeightQuadratic p ρ V' ψ' = ∑ᶠ ψ : finiteOrderCharacterExtensions p V V' h ψ', cohomologyWeightQuadratic p ρ V ψ.1

def weightSumTrivialCharacterZero : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    cohomologyWeightQuadratic p ρ (⊤ : Subgroup F) 1 = 0

def weightSumGaloisInvariance : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ σ : H0, (∀ u : F, ρ σ u ∈ V ↔ u ∈ V) →
    ∀ ψ ψ' : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      (∀ v : V, ∀ hv : ρ σ (v : F) ∈ V, (ψ' ⟨ρ σ (v : F), hv⟩ : ℂ_[p]) =
        (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p])) →
      cohomologyWeightQuadratic p ρ V ψ' = cohomologyWeightQuadratic p ρ V ψ

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
