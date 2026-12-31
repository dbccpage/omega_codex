import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module

section
variable {l : ℕ} {H : Type} [Group H]

def dd (ε f : H → ZMod l) : H → H → ZMod l := fun g h => f (g * h) - f g - ε g * f h

def cup (ε α β : H → ZMod l) : H → H → ZMod l := fun g h => α g * ε g * β h

variable [TopologicalSpace H]

def IsTwistedTwoCocycle (ε : H → ZMod l) (κ : H → H → ZMod l) : Prop :=
  IsLocallyConstant (Function.uncurry κ) ∧ ∀ g h k, κ g h + κ (g * h) k = ε g * κ h k + κ g (h * k)

def IsTwistedCoboundary (ε : H → ZMod l) (κ : H → H → ZMod l) : Prop := ∃ f : H → ZMod l, IsLocallyConstant f ∧ κ = dd ε f

def Z1 (ε : H → ZMod l) : Submodule (ZMod l) (H → ZMod l) :=
  Submodule.span (ZMod l) {f | IsLocallyConstant f ∧ dd ε f = 0}

def DetectsTwoCoboundaries (j : (H → H → ZMod l) →ₗ[ZMod l] ZMod l) : Prop := ∀ κ, IsTwistedTwoCocycle 1 κ → (j κ = 0 ↔ IsTwistedCoboundary 1 κ)
end

abbrev Pf : Type := {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}
abbrev D (W : Subgroup (HE.GK ℚ)) (u : Pf) : Subgroup W := CharactersAndValuations.D W (Sum.inl u)
abbrev InertiaInDecomposition (W : Subgroup (HE.GK ℚ)) (u : Pf) : Set (D W u) := CharactersAndValuations.InertiaSet₂ W (Sum.inl u)
abbrev SO (W : Subgroup (HE.GK ℚ)) (u v : Pf) : Prop := CharactersAndValuations.SO W (Sum.inl u) (Sum.inl v)
abbrev dg (W : Subgroup (HE.GK ℚ)) (u : Pf) : ℕ := CharactersAndValuations.dg W (Sum.inl u)
def IsOffPlaceOrbits (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) (u : Pf) : Prop := ∀ v ∈ S, ¬ SO W v u
def rs {A : Type} (W : Subgroup (HE.GK ℚ)) (u : Pf) (κ : W → W → A) : D W u → D W u → A := fun g h => κ g h
def rs1 {A : Type} (W : Subgroup (HE.GK ℚ)) (u : Pf) (f : W → A) : D W u → A := fun g => f g

variable (l : ℕ) [Fact l.Prime]

abbrev ContinuousModPrimeCharacters (H : Type) [Group H] [TopologicalSpace H] : Submodule (ZMod l) (H → ZMod l) := Z1 1

def om (g : HE.GK ℚ) : ZMod l := PadicInt.toZMod (cyc l g)
def ty (W : Subgroup (HE.GK ℚ)) (b : Bool) : W → ZMod l := fun g => if b then om l g.1 else 1
def CyclotomicCharacterKernel₂ (W : Subgroup (HE.GK ℚ)) : Subgroup W := Subgroup.closure {g : W | om l g.1 = 1}
def CyclotomicTrivialOnDecomposition (W : Subgroup (HE.GK ℚ)) (u : Pf) : Prop := ∀ g : D W u, om l g.1.1 = 1
def IsSplitPlaceRepresentativeSet (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : Prop :=
  (∀ v ∈ S, CyclotomicTrivialOnDecomposition l W v ∧ ∀ v' ∈ S, SO W v v' → v = v') ∧ ∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 → ¬ IsOffPlaceOrbits W S u
def MaximalPrimePowerQuotientKernel (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ U ≤ CyclotomicCharacterKernel₂ l W ∧ (∃ m : ℕ, U.relIndex (CyclotomicCharacterKernel₂ l W) = l ^ m) ∧
    ∀ u, IsOffPlaceOrbits W S u → ∀ g ∈ InertiaInDecomposition W u, (g : W) ∈ U), U
instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : (MaximalPrimePowerQuotientKernel l W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1
def FactorsThroughMaximalQuotient (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) (f : W → ZMod l) : Prop :=
  IsLocallyConstant f ∧ ∀ g n, n ∈ MaximalPrimePowerQuotientKernel l W S → f (g * n) = f g
def TwoCochainFactorsThroughQuotient (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) (κ : W → W → ZMod l) : Prop :=
  ∀ g h n n', n ∈ MaximalPrimePowerQuotientKernel l W S → n' ∈ MaximalPrimePowerQuotientKernel l W S → κ (g * n) (h * n') = κ g h
def H1 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (b : Bool) : Submodule (ZMod l) (W → ZMod l) :=
  Submodule.span (ZMod l) {f | f ∈ Z1 (ty l W b) ∧ FactorsThroughMaximalQuotient l W S f ∧ f c = 0}
def VanishingOnDecompositionGroups (W : Subgroup (HE.GK ℚ)) (T : Finset Pf) : Submodule (ZMod l) (W → ZMod l) :=
  ⨅ (w ∈ T) (g : D W w), LinearMap.ker (LinearMap.proj (g : W))
def Q2 (W : Subgroup (HE.GK ℚ)) (c : W) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ TwoAdicTraceWeights.IsComplexConjugation₇ c.1 ∧ ∀ g : W, om l g.1 ^ 2 = 1
def IsUnramifiedFrobeniusCharacter (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : Pf) (ξ : D W u → ZMod l) : Prop :=
  ξ ∈ ContinuousModPrimeCharacters l (D W u) ∧ (∀ g ∈ InertiaInDecomposition W u, ξ g = 0) ∧ ∀ g : D W u, IsFrobeniusAtValuationSubring W g.1.1 u.1 → ξ g = 1
def LocalCupProductDuality (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : Pf) : Prop :=
  (∀ α ∈ ContinuousModPrimeCharacters l (D W u), α ≠ 0 → ∃ β ∈ ContinuousModPrimeCharacters l (D W u), ¬ IsTwistedCoboundary 1 (cup 1 α β)) ∧
    finrank (ZMod l) (ContinuousModPrimeCharacters l (D W u)) = (if IsPlaceAwayFromPrime l u.1 then 2 else 2 + dg W u) ∧
    (∃ ξ, IsUnramifiedFrobeniusCharacter l W u ξ ∧ ∀ α ∈ ContinuousModPrimeCharacters l (D W u), (∀ g ∈ InertiaInDecomposition W u, α g = 0) → ∃ t : ZMod l, α = t • ξ) ∧
    ∀ κ : D W u → D W u → ZMod l, IsTwistedTwoCocycle 1 κ →
      (∀ g g' h h', g⁻¹ * g' ∈ InertiaInDecomposition W u → h⁻¹ * h' ∈ InertiaInDecomposition W u → κ g h = κ g' h') → IsTwistedCoboundary 1 κ
def HasNoLocallyTrivialClasses (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) : Prop := ∀ b, H1 l W c S b ⊓ VanishingOnDecompositionGroups l W S = ⊥
abbrev LocalInvariantFamily (W : Subgroup (HE.GK ℚ)) : Type := ∀ u : Pf, (D W u → D W u → ZMod l) →ₗ[ZMod l] ZMod l

def IsLocalInvariantSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (iv : LocalInvariantFamily l W) : Prop :=
  (∀ u, CyclotomicTrivialOnDecomposition l W u → DetectsTwoCoboundaries (iv u) ∧ LocalCupProductDuality l W u) ∧ ∀ S, IsSplitPlaceRepresentativeSet l W S →
    (∀ κ, IsTwistedTwoCocycle (ty l W true) κ → TwoCochainFactorsThroughQuotient l W S κ → ∑ v ∈ S, iv v (rs W v κ) = 0) ∧
    (HasNoLocallyTrivialClasses l W c S → ∀ b κ, IsTwistedTwoCocycle (ty l W b) κ → TwoCochainFactorsThroughQuotient l W S κ → (∀ v ∈ S, IsTwistedCoboundary 1 (rs W v κ)) →
      ∃ f, FactorsThroughMaximalQuotient l W S f ∧ κ = dd (ty l W b) f) ∧
    (∀ b, Finite (H1 l W c S b) ∧ ∀ α : (v : S) → (D W v.1 → ZMod l), (∀ v, α v ∈ ContinuousModPrimeCharacters l (D W v.1)) →
      (∃ χ ∈ Z1 (ty l W b), ∀ v : S, α v = rs1 W v.1 χ) ∧
      ((∀ χ ∈ H1 l W c S (!b), ∑ v : S, iv v.1 (cup 1 (α v) (rs1 W v.1 χ)) = 0) ↔
        ∃ χ ∈ H1 l W c S b, ∀ v : S, α v = rs1 W v.1 χ)) ∧
    finrank (ZMod l) (H1 l W c S true) + 1 =
      #S + finrank ℚ (Fx W) + finrank (ZMod l) (H1 l W c S false ⊓ VanishingOnDecompositionGroups l W S : Submodule (ZMod l) (W → ZMod l))

def N3 : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W), Q2 l W c → ∃ iv, IsLocalInvariantSystem l W c iv

end PrimeExponentGaloisCohomology
end G
end PadicSections
