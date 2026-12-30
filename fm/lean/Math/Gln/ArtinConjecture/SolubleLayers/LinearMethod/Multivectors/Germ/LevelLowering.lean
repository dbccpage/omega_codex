import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.JetLimit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.TameVariableMeasure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.AuxiliarySets
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]
  {𝔈 : Curve p} (V : Values B W) (F : ∀ v : B.PrimesAboveP L, Model 𝔈 v.K) (𝒱 : Weight W.N)

def Jet.ScalarsFrom (J : Jet X R A) (c : Bool → Aˣ) (y : Bool → L.toSubgroup) (S₀ : Set (Place p)) : Prop :=
  ∀ S [Fact (IsLevel L.toSubgroup S)], S₀ ⊆ S →
    (∃ l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], l ≠ 1 ∧ ∀ (v : B.PrimesAboveP L) u, l (B.comp v.emb (toCl _ S) u) = 1) →
    ∃ σ : Scalar F 𝒱 (Cl L.toSubgroup S) A, J.IsJetEquivariant 1 σ ∧ ∀ t, J.Interp V 1 σ t (c t) (y t) fun χ => IsCrit B W t (tw 1 χ)

variable {V F 𝒱}

namespace Low
variable (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A] [FiniteDimensional C A] {J : Jet X R A} {c : Bool → Aˣ} {y : Bool → L.toSubgroup}
  {S T Q : Set (Place p)} {w : Place p}

variable (V F 𝒱 J c y S) in
def HasScalarAtLevel : Prop := ∀ _ : Fact (IsLevel L.toSubgroup S),
  ∃ σ : Scalar F 𝒱 (Cl L.toSubgroup S) A, J.IsJetEquivariant 1 σ ∧ ∀ t, J.Interp V 1 σ t (c t) (y t) fun χ => IsCrit B W t (tw 1 χ)

variable (B L S w) in
def Moves : Prop := ∃ l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], (∀ (v : B.PrimesAboveP L) u, l (B.comp v.emb (toCl _ S) u) = 1) ∧
  ∃ φ : L.toSubgroup, w.IsFrob L φ ∧ l (toCl _ S φ) ≠ 1

theorem map_toCl (h : S ⊆ T) (g : L.toSubgroup) : Cl.map le_rfl h (toCl _ T g) = toCl _ S g := by
  simpa only [cl_coe] using Cl.map_cl le_rfl h g.2

end Low

end ArtinSoluble.L.Multivectors
