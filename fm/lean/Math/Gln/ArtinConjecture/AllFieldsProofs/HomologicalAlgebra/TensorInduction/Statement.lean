import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Reduction

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits

def HasSignedResolution (Γ : Type) [Group Γ] (D : ℕ) (P : Subgroup Γ → Prop) : Prop :=
  ∃ (X : ℕ → Type) (π : ∀ i : ℕ, Representation ℤ Γ (X i →₀ ℤ))
    (ρ : ∀ i : ℕ, Γ →* Equiv.Perm (X i)),
    (∀ (i : ℕ) (g : Γ) (x : X i),
      π i g (Finsupp.single x 1) = Finsupp.single (ρ i g x) 1 ∨
        π i g (Finsupp.single x 1) = -Finsupp.single (ρ i g x) 1) ∧
    (∀ (i : ℕ) (x : X i), P (stabOf (ρ i) x)) ∧
    (∀ i : ℕ, D < i → IsEmpty (X i)) ∧
    ∃ (d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ)) (ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ),
      (∀ (i : ℕ) (g : Γ), d i ∘ₗ π (i + 1) g = π i g ∘ₗ d i) ∧
      (∀ (g : Γ) (c : X 0 →₀ ℤ), ε (π 0 g c) = ε c) ∧
      Function.Surjective ε ∧
      LinearMap.range (d 0) = LinearMap.ker ε ∧
      ∀ i : ℕ, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)

def FlatToFree : Prop :=
  ∀ (Δ : Type) [Group Δ] [Countable Δ] (b : ℕ), HomologicalDimensionLE Δ b →
    HasStabResolution Δ (b + 1) (fun H => H = ⊥)

def SignedInd : Prop :=
  ∀ (Γ : Type) [Group Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex] (D : ℕ),
    HasStabResolution Δ D (fun H => H = ⊥) →
    HasSignedResolution Γ (D * Δ.index) (fun H => Finite H)

def SignedAction : Prop :=
  ∀ (Γ : Type) [Group Γ] (D : ℕ), HasSignedResolution Γ D (fun H => Finite H) → HomologicalDimensionLEOnAcyclic Γ D

theorem someBound_of_nodes (hF : FlatToFree) (hI : SignedInd) (hA : SignedAction) :
    SomeBound := by
  intro Γ _ _ Δ _ b h
  have hr := hF Δ b h
  exact hA Γ _ (hI Γ Δ (b + 1) hr)

theorem of_nodes' (hM : MackeyInd) (hOI : OfInjOfMackey) (hF : FlatToFree)
    (hSI : SignedInd) (hSA : SignedAction) (hN : NakayamaRim) (hU : ShiftUp) (hB : Bridge)
    (hL : Lattice) (hA : ActionFin) (hO : AwayOne) (hR : RatStep) (hE : ArithEmbed) :
    OfInjective ∧ OfFiniteIndex ∧ Rat ∧ Arith :=
  homologicalDimension_bounds_of_lemmas hM hOI (someBound_of_nodes hF hSI hSA) hN hU hB hL hA hO hR hE

end ArtinAllFieldsProofs.Dim
