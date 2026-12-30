import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Main
open CategoryTheory Limits NumberField IsDedekindDomain
namespace ArtinAllFields.Ch

def Vanishes {Γ A : Type} [Group Γ] [AddCommGroup A] (ρ : Representation ℤ Γ A) (b : ℕ) : Prop := ∀ i > b, IsZero (groupHomology (.of ρ) i)

def HasHomologicalDimensionLE (Γ : Type) [Group Γ] (b : ℕ) : Prop := ∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A),
  (∀ F : Subgroup Γ, Finite F → Vanishes (ρ.comp F.subtype) 0) → Vanishes ρ b

theorem HasHomologicalDimensionLE.of_injective {Γ Δ : Type} [Group Γ] [Group Δ] {b} (h : HasHomologicalDimensionLE Γ b) (ι : Δ →* Γ) (inj : Function.Injective ι) : HasHomologicalDimensionLE Δ b := ArtinAllFieldsProofs.Dim.ofInjective_closed Γ Δ b h ι inj

theorem hDim_of_finiteIndex {Γ : Type} [Group Γ] [Countable Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex] {b}
    (h : ∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Δ A), Vanishes ρ b) : HasHomologicalDimensionLE Γ b := ArtinAllFieldsProofs.Dim.ofFiniteIndex_closed Γ Δ b h

theorem hDim_rat (N r : ℕ) : ∃ b, ∀ n : ℕ, n ≠ 0 → n.primeFactors.card ≤ r → HasHomologicalDimensionLE (GL (Fin N) (Localization.Away (n : ℤ))) b := ArtinAllFieldsProofs.Dim.rat_closed N r

theorem hDim_arith (N n r : ℕ) : ∃ b, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ r → ∀ Γ : Subgroup (GL (Fin N) K),
      (∃ c : Kˣ, ∀ γ ∈ Γ, ∀ v ∉ S, ∀ i j, v.valuation K (c * γ.val i j) ≤ 1) → HasHomologicalDimensionLE Γ b := ArtinAllFieldsProofs.Dim.arith_closed N n r

end ArtinAllFields.Ch
