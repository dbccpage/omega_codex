import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Defs
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

section general
variable {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A]

def act (Φ : Sys R Γ I A) {ι : Type} (h : ι → A → A) : FreeAlgebra R ι →ₐ[R] Module.End R Φ.Ch :=
  FreeAlgebra.lift R fun j => Φ.map Φ id (h j)

def KillsChainHomology (Φ : Sys R Γ I A) (F : Module.End R Φ.Ch) (n : ℤ) : Prop :=
  ∀ x ∈ DifferentialGrading.X (M := Φ.Ch) n, d x = 0 → ∃ y : Φ.Ch, F x = d y

def AbsentSys (Φ : Sys R Γ I A) {ι : Type} (h : ι → A → A) (θ : FreeAlgebra R ι →ₐ[R] R) : Prop :=
  ∀ n : ℤ, ∃ T : FreeAlgebra R ι, θ T ≠ 0 ∧ KillsChainHomology Φ (act Φ h T) n

def HStable (Φ : Sys R Γ I A) {ι : Type} (h : ι → A → A) : Prop := ∀ j, Φ.IsMap Φ id id (h j)
end general

variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]

def SharesDim (s : List (SubspaceFlagVertex K N)) (d : ℕ) : Prop := ∃ F : CoordSubspace K N, Module.finrank K F = d ∧ Shares s F

def Y (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ) (i : ℕ) : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) :=
  { X.sys 𝒮 ∅ with
    sub := fun s => if ∀ d ∈ σ, SharesDim s d then 𝒮 else ⊥
    null := fun s => if ∃ d ∈ Finset.Icc 1 i, SharesDim s d then ⊤ else ⊥ }

def stdSub (K : Type) [Field K] (N j : ℕ) : CoordSubspace K N := Submodule.span K {v | ∃ k : Fin N, k.val < j ∧ v = Pi.single k 1}

abbrev StandardFlagVertex (K : Type) [Field K] (N : ℕ) (σ : Finset ℕ) : Type := {v : SubspaceFlagVertex K N // ∀ j ∈ σ, stdSub K N j ∈ v.fl}

def stdAct (σ : Finset ℕ) (γ : AutomorphicCohomology.standardParabolic K N σ) (v : StandardFlagVertex K N σ) : StandardFlagVertex K N σ :=
  if hv : ∀ j ∈ σ, stdSub K N j ∈ ((γ : GeneralLinearOver K N) • v.1).fl then ⟨(γ : GeneralLinearOver K N) • v.1, hv⟩ else v

def Φstd (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ) :
    Sys R (AutomorphicCohomology.standardParabolic K N σ) (StandardFlagVertex K N σ) (GA K N → W) :=
  ⟨stdAct σ, fun γ => (X.sys 𝒮 ∅).ρ (γ : GeneralLinearOver K N), fun _ => 𝒮, fun _ => ⊥⟩

def parabolicSubmoduleRep (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (σ : Finset ℕ)
    (hs : ∀ (γ : GeneralLinearOver K N), ∀ f ∈ 𝒮, (X.sys 𝒮 ∅).ρ γ f ∈ 𝒮) : Representation R (AutomorphicCohomology.standardParabolic K N σ) 𝒮 where
  toFun γ :=
    { toFun := fun f => ⟨(X.sys 𝒮 ∅).ρ (γ : GeneralLinearOver K N) f, hs _ _ f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f a
    simp [Side.sys]
  map_mul' γ γ' := by
    ext f a
    simp [Side.sys, mul_assoc]

def hEnd (𝒮 : Submodule R (GA K N → W)) {ι : Type} (h : ι → (GA K N → W) → (GA K N → W))
    (hl : ∀ j, ∃ g : 𝒮 →ₗ[R] 𝒮, ∀ f : 𝒮, (g f : GA K N → W) = h j f) : FreeAlgebra R ι →ₐ[R] Module.End R 𝒮 :=
  FreeAlgebra.lift R fun j => (hl j).choose

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
