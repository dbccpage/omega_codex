import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Lemmas

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix NumberField IsDedekindDomain

def OfInjective : Prop :=
  ∀ (Γ Δ : Type) [Group Γ] [Group Δ] (b : ℕ), HomologicalDimensionLEOnAcyclic Γ b →
    ∀ ι : Δ →* Γ, Function.Injective ι → HomologicalDimensionLEOnAcyclic Δ b

def OfFiniteIndex : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex] (b : ℕ),
    (∀ (A : Type) [AddCommGroup A] (ρ : Representation ℤ Δ A), Vanishes ρ b) → HomologicalDimensionLEOnAcyclic Γ b

def Rat : Prop :=
  ∀ N r : ℕ, ∃ b, ∀ n : ℕ, n ≠ 0 → n.primeFactors.card ≤ r →
    HomologicalDimensionLEOnAcyclic (GL (Fin N) (Localization.Away (n : ℤ))) b

def Arith : Prop :=
  ∀ N n r : ℕ, ∃ b, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ r → ∀ Γ : Subgroup (GL (Fin N) K),
      (∃ c : Kˣ, ∀ γ ∈ Γ, ∀ v ∉ S, ∀ i j, v.valuation K (c * γ.val i j) ≤ 1) → HomologicalDimensionLEOnAcyclic Γ b

def MackeyInd : Prop :=
  ∀ (Γ : Type) [Group Γ] (S : Subgroup Γ) (A : Type) [AddCommGroup A] (ρ : Representation ℤ S A),
    (∀ F : Subgroup S, Finite F → Vanishes (ρ.comp F.subtype) 0) →
    ∀ F : Subgroup Γ, Finite F → Vanishes ((ρ.ind S.subtype).comp F.subtype) 0

def OfInjOfMackey : Prop :=
  MackeyInd → OfInjective

def SomeBound : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex] (b : ℕ),
    HomologicalDimensionLE Δ b → HomologicalDimensionLEOnAcyclic Γ ((b + 1) * Δ.index)

def NakayamaRim : Prop :=
  ∀ (F : Type) [Group F] [Fintype F] (A : Type) [AddCommGroup A] (ρ : Representation ℤ F A),
    (∀ H : Subgroup F, Vanishes (ρ.comp H.subtype) 0) →
    ∀ a : A, ∑ g : F, ρ g a = 0 → a ∈ Submodule.span ℤ {y | ∃ (g : F) (x : A), y = ρ g x - x}

def ShiftUp : Prop :=
  SomeBound → NakayamaRim → MackeyInd → OfFiniteIndex

def AwayOne : Prop :=
  ∀ N : ℕ, ∃ f : GL (Fin N) (Localization.Away ((1 : ℕ) : ℤ)) →* GL (Fin N) ℤ,
    Function.Injective f

def RatStep : Prop :=
  (∀ N : ℕ, ∃ b0, HomologicalDimensionLEOnAcyclic (GL (Fin N) ℤ) b0) → Lattice → ActionFin → OfInjective → AwayOne → Rat

def ArithEmbed : Prop :=
  ∀ (N : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Γ : Subgroup (GL (Fin N) K)),
    (∃ c : Kˣ, ∀ γ ∈ Γ, ∀ v ∉ S, ∀ i j, v.valuation K (c * γ.val i j) ≤ 1) →
    ∃ n : ℕ, n ≠ 0 ∧ n.primeFactors.card ≤ S.card ∧
      ∃ f : Γ →* GL (Fin (N * Module.finrank ℚ K)) (Localization.Away (n : ℤ)),
        Function.Injective f

end ArtinAllFieldsProofs.Dim
