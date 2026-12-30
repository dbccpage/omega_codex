import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule Finset NumberField
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup AlgebraicClosurePlace SO D InertiaSet₂ IsOrbitRepresentativeSet PS RealPlacesOf dg FixedFieldPrimesAndOrbits)

def kc (H : Subgroup (HE.GK ℚ)) (δ : HE.Cl ℚ) : H → Z2 := fun g => if g.1 δ = δ then 0 else 1

def KummerTheoryClosedSubgroup : Prop := ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → ∀ χ : H → Z2,
  χ ∈ ModTwoCharacters H ↔ ∃ δ : HE.Cl ℚ, δ ≠ 0 ∧ (∀ g ∈ H, g (δ ^ 2) = δ ^ 2) ∧ χ = kc H δ

def DensityAndHenselSquares : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (y : HE.Cl ℚ),
    (∀ g ∈ W, HE.act g u.1 = u.1 → g y = y) →
    (y ≠ 0 → ∃ z : RealQuadraticModularity.Fx W, u.1.valuation ((z : HE.Cl ℚ) - y) < u.1.valuation (4 * y)) ∧
    ∀ δ : HE.Cl ℚ, δ ^ 2 = y → u.1.valuation (y - 1) < u.1.valuation 4 →
      ∀ g ∈ W, HE.act g u.1 = u.1 → g δ = δ

def R2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ e : ℕ, (2 : 𝓞 F) ∈ 𝔭 ^ e → (2 : 𝓞 F) ∉ 𝔭 ^ (e + 1) →
    (powMonoidHom 2 : (𝓞 F ⧸ 𝔭 ^ (2 * e + 1))ˣ →* (𝓞 F ⧸ 𝔭 ^ (2 * e + 1))ˣ).range.index =
      2 * Ideal.absNorm 𝔭 ^ e

def RamificationPowerNormOverTwo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (e : ℕ), u.1.valuation 2 < 1 →
    (2 : 𝓞 (RealQuadraticModularity.Fx W)) ∈ RealQuadraticModularity.pu W u.1 ^ e → (2 : 𝓞 (RealQuadraticModularity.Fx W)) ∉ RealQuadraticModularity.pu W u.1 ^ (e + 1) →
    Ideal.absNorm (RealQuadraticModularity.pu W u.1) ^ e = 2 ^ dg W (Sum.inl u)

def LocalCharacterDimension : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤},
    finrank Z2 (ModTwoCharacters (D W (Sum.inl u))) =
      if u.1.valuation 2 = 1 then 2 else 2 + dg W (Sum.inl u)

def UnramifiedCharactersLine : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤},
    IsClosed (InertiaSet₂ W (Sum.inl u)) ∧
    finrank Z2 (span Z2 {α | α ∈ ModTwoCharacters (D W (Sum.inl u)) ∧ ∀ g ∈ InertiaSet₂ W (Sum.inl u), α g = 0}) = 1 ∧
    ∀ α ∈ ModTwoCharacters (D W (Sum.inl u)), ∀ φ : D W (Sum.inl u), RealQuadraticModularity.IsFrobeniusAtValuationSubring W φ.1.1 u.1 →
      (∀ g ∈ InertiaSet₂ W (Sum.inl u), α g = 0) → α φ = 0 → α = 0

def SqrtUnramifiedIffEvenOrder : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  ∀ (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}) (y : 𝓞 (RealQuadraticModularity.Fx W)) (δ : HE.Cl ℚ) (k : ℕ),
    TwoAdicTowerPoints.IsOddPlace u.1 → δ ^ 2 = ((y : RealQuadraticModularity.Fx W) : HE.Cl ℚ) → y ∈ RealQuadraticModularity.pu W u.1 ^ k → y ∉ RealQuadraticModularity.pu W u.1 ^ (k + 1) →
    ((∀ g ∈ W, HE.InertAt g u.1 → g δ = δ) ↔ Even k)

def SelmerCardLargePrimeSet : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ S₁ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)), ∀ S ⊇ S₁,
    Nat.card (IsDedekindDomain.selmerGroup (R := 𝓞 F) (K := F) (S := (S : Set _)) (n := 2)) =
      2 ^ (#S + Fintype.card (InfinitePlace F))

def DecompositionGroupProperties : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (RealQuadraticModularity.Fx W)], IsOpen (W : Set (HE.GK ℚ)) →
  (∀ v : AlgebraicClosurePlace, IsClosed (D W v : Set W) ∧
    (∀ c : {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}, v = Sum.inr c → Nat.card (D W v) = if c.1 ∈ W then 2 else 1) ∧
    ∀ L : Subgroup (D W v), IsOpen (L : Set (D W v)) → ∃ W' ≤ W, IsOpen (W' : Set (HE.GK ℚ)) ∧
      (D W' v).map W'.subtype = (L.map (D W v).subtype).map W.subtype) ∧
  (∀ v v' : AlgebraicClosurePlace, SO W v v' → ∃ g : W, (D W v).map (MulAut.conj g).toMonoidHom = D W v' ∧
    ∀ x : D W v, x ∈ InertiaSet₂ W v ↔ ∃ y ∈ InertiaSet₂ W v', y.1 = g * x.1 * g⁻¹) ∧
  Equivalence (SO W) ∧ (∃ S, IsOrbitRepresentativeSet W S) ∧
  ∀ S, IsOrbitRepresentativeSet W S → ∑ w ∈ PS S, dg W w = finrank ℚ (RealQuadraticModularity.Fx W) ∧
    #{v ∈ RealPlacesOf S | Nat.card (D W v) = 2} = InfinitePlace.nrRealPlaces (RealQuadraticModularity.Fx W)

def ComplexConjugationCentralizer : Prop := ∀ c g : HE.GK ℚ, TwoAdicTraceWeights.IsComplexConjugation₇ c → g * c = c * g → g = 1 ∨ g = c

def ModTwoKummerFirstImplication : Prop := FixedFieldPrimesAndOrbits → DensityAndHenselSquares

def ModTwoKummerSecondImplication : Prop := FixedFieldPrimesAndOrbits → UnramifiedTowerFamily.Q1 → RamificationPowerNormOverTwo

def LcOf : Prop := FixedFieldPrimesAndOrbits → KummerTheoryClosedSubgroup → DensityAndHenselSquares → R2 → RamificationPowerNormOverTwo → DecompositionGroupProperties → LocalCharacterDimension

def KummerCharacterFirstImplication : Prop := FixedFieldPrimesAndOrbits → UnramifiedCharactersLine

def KummerCharacterSecondImplication : Prop := FixedFieldPrimesAndOrbits → KummerTheoryClosedSubgroup → DensityAndHenselSquares → LocalCharacterDimension → UnramifiedCharactersLine → DecompositionGroupProperties → SqrtUnramifiedIffEvenOrder

def KummerCharacterThirdImplication : Prop := FixedFieldPrimesAndOrbits → UnramifiedTowerFamily.Q1 → DecompositionGroupProperties

end ModTwoCohomologyClasses
end G
end PadicSections
