import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory MonoidalCategory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

def Kills {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A] (Φ : ArtinAllFields.Ch.Sys R Γ I A) (c : R) : Prop :=
  ∀ z : Φ.Ch, ArtinAllFields.Ch.DifferentialGrading.d z = 0 → ∃ z', ArtinAllFields.Ch.DifferentialGrading.d z' = c • z

theorem Kills.of_dvd {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A] {Φ : ArtinAllFields.Ch.Sys R Γ I A} {c c' : R}
    (h : Kills Φ c) (hc : c ∣ c') : Kills Φ c' := by
  obtain ⟨a, rfl⟩ := hc
  intro z hz
  obtain ⟨z', e⟩ := h z hz
  refine ⟨a • z', ?_⟩
  have k : ArtinAllFields.Ch.DifferentialGrading.d (a • z') = a • ArtinAllFields.Ch.DifferentialGrading.d z' := ArtinAllFields.Ch.Sys.d_smul a z'
  rw [k, e, smul_smul, mul_comm]

def OneKey {N M : ℕ} {K : Type} [Field K] [NumberField K] (S : Set (Pl K)) (B : Blk N M K) (A₁ A : Set (Pos K)) : Prop :=
  ∀ I ∈ A \ A₁, ∀ I' ∈ A \ A₁, IsFamily N I → IsFamily N I' → ∀ v ∈ S,
    (I v).card = (I' v).card ∧ ∀ i, ¬ B.Has v i → (i ∈ I v ↔ i ∈ I' v)

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

abbrev blockCoefficients {R : Type} [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ)
    (B : Blk N M K) (V : Rep.{0} R (GA K M)) : Submodule R (GA K N → V) :=
  coef S (cong p K N) (indSub (parRel X S δ B) V)

def flatB {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Side p K) (𝒮 : Submodule R (GA K N → V))
    (A₁ A : Set (Pos K)) (k : ℕ) : Sys R (ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (SubspaceFlagVertex K N) (GA K N → V) :=
  { (X.rel 𝒮 A₁ A).res Subtype.val with
    sub := fun s => if Shares s (EndAndLeviPositions.stp N K k) then 𝒮 ⊓ vanish R V {a | X.Allows A₁ (EndAndLeviPositions.stp N K k) a} else ⊥
    null := fun s => if Shares s (EndAndLeviPositions.stp N K k) then vanish R V (X.alive A s) else ⊥ }

def IsBlockScalarElement (k : ℕ) (u : Kˣ) (z : GeneralLinearOver K N) : Prop :=
  ∀ i j : Fin N, z.1 i j = if i = j then (if i.1 < k then (u : K) else 1) else 0

end ArtinAllFieldsProofs.StrataBlockAnnihilation
