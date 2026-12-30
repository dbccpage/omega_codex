import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Statement
noncomputable section
namespace ArtinSoluble.T
open Filter Ultra Z
variable {p : ℕ} [Fact p.Prime]

namespace Setting
variable {B : Base p} {ι Γ : Type} [Fintype ι] [DecidableEq ι] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (X : Setting B ι Γ) (F : Flip B) (τ : GQ) (S₁ : Set (Place p))

structure FlippedC : Prop where
  fixed : IsFixedField X.K.toSubgroup
  le_k : ∀ g ∈ X.K, toAbsoluteGalois p g ∈ F.k
  complex : ∀ σ, ¬ OverReal X.K X.c σ
  conj_k : Qb.conj⁻¹ * toAbsoluteGalois p X.c ∈ F.k
  induces : F.Induces τ
  deep : ∀ w ∈ X.S, w ∉ pPlaces p → w.IsDeep X.K
  basis : X.ker ∅ = ⊤
  trivialOnDecompositionComplex : ∀ w ∈ pPlaces p, ∀ g : X.K.toSubgroup, ↑g ∈ w.D → X.γ g = 1
  level : IsLevel X.K S₁
  sub : S₁ ⊆ X.S
  spare : ∃ l₀ : Place p, ∀ x : 𝔾 p, x • l₀ ∈ X.S \ S₁ ∧ (x • l₀).D ≤ X.K.toSubgroup
  unr : ∀ w ∈ X.S \ S₁, ∀ g : X.K.toSubgroup, ↑g ∈ w.I → X.γ g = 1
end Setting

def TotallyComplexCase {B : Base p} (F : Flip B) (k₀ : ℕ) : Prop :=
  ∀ (ι Γ : Type) [Fintype ι] [LinearOrder ι] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (X : Setting B ι Γ) (τ : GQ) (S₁ : Set (Place p)), X.FlippedC F τ S₁ →
    ∃ sign : ι → ℤˣ, ∀ Y : X.Pair F τ, (∀ᶠ n in NatHyperfilter, Steps p k₀ (Y.π n).wt) →
    (∀ v, Place.ofSeq p v ∉ S₁ → ∀ᶠ n in NatHyperfilter, (Y.π n).Unr (v n)) → (∃ S', IsSetSeq S₁ S' ∧ ∀ᶠ n in NatHyperfilter, IsChar (Y.π n).G (S' n) (Y.α n)) →
    (∀ J : Finset ι, Odd J.card → (∀ Θ, X.IsKatz Y.π (.id _) Y.η Θ → ∀ star, Θ star J = 0) ∧
      ∀ b ≠ 0, ∀ Θ, Y.IsFlipped 1 b Θ → Θ J = 0) ∧
    ∀ (ν : ℕ → ℕ) (θ : ℕ → X.K.toSubgroup →ₜ* ℂ_[p]) (Θ : ℕ → Bool → X.Series (UltrapowerIntegers p)) (b : ℕ → _) (Θτ : ℕ → X.Series (UltrapowerIntegers p)),
      (∀ i, UnrOut S₁ (θ i)) → Tendsto ν NatHyperfilter atTop →
      (∀ᶠ i in NatHyperfilter, X.IsDepth F (ν i) (θ i) ∧ Y.IsPoint (θ i) ∧ X.IsKatz Y.π (.id _) (Y.twist (θ i)) (Θ i) ∧
        b i ≠ 0 ∧ Y.IsFlipped (θ i) (b i) (Θτ i)) →
      ∃ (D : ℕ → Bool → _) (Dτ : ℕ → _) (E : Bool → Finset ι → Ball (Ultra (Ultra ℂ_[p])))
        (Eb : Finset ι → Ball (Ultra (Ultra ℂ_[p]))),
        (∀ᶠ i in NatHyperfilter, (∀ star, X.IsLead (Θ i star) (D i star)) ∧ X.IsLead (Θτ i) (Dτ i)) ∧
        (∀ star J, HasLim (fun i => (Iwasawa.aug (UltrapowerIntegers p) _ (D i star J)).1) (E star J).1) ∧
        (∀ J, HasLim (fun i => (p : Ultra ℂ_[p]) ^ (ν i * Y.e) * b i * (Iwasawa.aug (UltrapowerIntegers p) _ (Dτ i J)).1) (Eb J).1) ∧
        HasThreeRoots (p ^ X.m) X.r (X.d F) sign (E false) (E true) Eb
end ArtinSoluble.T
