import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.SubmatrixRank
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def rho (W : Subgroup (HE.GK ℚ)) : ℕ :=
  Module.finrank Z2 (Submodule.span Z2 {χ : W → Z2 | χ ∈ ModTwoCharacters W ∧ ∀ v : AlgebraicClosurePlace, v.Fn → ∀ g ∈ InertiaSet₂ W v, χ g = 0})

def PS (S : Finset AlgebraicClosurePlace) : Finset AlgebraicClosurePlace := S.filter fun v => v.Fn ∧ v.T2

def RealPlacesOf (S : Finset AlgebraicClosurePlace) : Finset AlgebraicClosurePlace := S.filter fun v => ¬ v.Fn

def OddFinitePlacesOf (S : Finset AlgebraicClosurePlace) : Finset AlgebraicClosurePlace := S.filter fun v => v.Fn ∧ ¬ v.T2

def BB (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : ℕ := 2 * #(S.filter fun v => v.Fn) + 2 * rho W + 2

def evL (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → (W → Z2) →ₗ[Z2] Z2
  | .inr c => if h : c.1 ∈ W then LinearMap.proj (⟨c.1, h⟩ : W) else 0
  | .inl _ => 0

def sg (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (W → Z2) →ₗ[Z2] (RealPlacesOf S → Z2) :=
  LinearMap.pi fun v => evL W v.1

def VanishingOnDecomposition (W : Subgroup (HE.GK ℚ)) (T : Finset AlgebraicClosurePlace) : Submodule Z2 (W → Z2) :=
  ⨅ (w ∈ T) (g : D W w), LinearMap.ker (LinearMap.proj (g : W))

def rsP (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (W → Z2) →ₗ[Z2] ((w : PS S) → (D W w.1 → Z2)) :=
  LinearMap.pi fun w => LinearMap.funLeft Z2 Z2 fun g : D W w.1 => (g : W)

def SupportedOnPlaces₂ (T : Finset AlgebraicClosurePlace) : Submodule Z2 (AlgebraicClosurePlace → Z2) := ⨅ (v : AlgebraicClosurePlace) (_ : v ∉ T), LinearMap.ker (LinearMap.proj v)

def VanishingClassPairs (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace) : Submodule Z2 ((W → Z2) × (AlgebraicClosurePlace → Z2)) :=
  (H1 W S ⊓ VanishingOnDecomposition W (PS S)).prod (SupportedOnPlaces₂ (PS S)) ⊓ LinearMap.ker ((LinearMap.proj w₀).comp (LinearMap.snd Z2 (W → Z2) (AlgebraicClosurePlace → Z2)))

def HHp (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace) : Submodule Z2 ((W → Z2) × (AlgebraicClosurePlace → Z2)) :=
  VanishingClassPairs W S w₀ ⊓ LinearMap.ker ((sg W S).comp (LinearMap.fst Z2 (W → Z2) (AlgebraicClosurePlace → Z2)))

def LocallyTrivialCharacterVanishes (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : Prop :=
  ∀ χ ∈ H1 W S, (∀ v ∈ S, ∀ g : D W v, χ g = 0) → χ = 0

def IsTwoCochainOn (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (κ : W → W → Z2) : Prop :=
  ∀ g h n n', n ∈ UnramifiedOffOrbitsKernel W S → n' ∈ UnramifiedOffOrbitsKernel W S → κ (g * n) (h * n') = κ g h

def K0 : Prop := ∀ W : Subgroup (HE.GK ℚ), TwoAdicTraceWeights.IsOpenContainingConjugations W → ∀ S : Finset AlgebraicClosurePlace, IsOrbitRepresentativeSet W S → ∀ w₀ ∈ PS S,
  Module.finrank Z2 (RealPlacesOf S → Z2) ≤
      Module.finrank Z2 (LinearMap.range ((sg W S).comp (H1 W S).subtype)) + BB W S ∧
    Module.finrank Z2 (LinearMap.ker ((sg W S).comp (H1 W S).subtype)) ≤ BB W S ∧
    Module.finrank Z2 (VanishingClassPairs W S w₀) ≤ BB W S ∧
    Module.finrank Z2 (Submodule.pi Set.univ fun w : PS S => ModTwoCharacters (D W w.1)) ≤
      Module.finrank Z2 ((H1 W S).map (rsP W S)) + BB W S ∧
    Module.finrank Z2 (VanishingClassPairs W S w₀) + 1 =
      Module.finrank Z2 (H1 W S ⊓ VanishingOnDecomposition W (S \ PS S) : Submodule Z2 (W → Z2)) + #(OddFinitePlacesOf S) ∧
    ∃ S' : Finset AlgebraicClosurePlace, S ⊆ S' ∧ IsOrbitRepresentativeSet W S' ∧ LocallyTrivialCharacterVanishes W S' ∧ #S' ≤ #S + BB W S

def Bd : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (κ : W → W → Z2), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S →
  LocallyTrivialCharacterVanishes W S → IsLocallyConstantTwoCocycle W κ → IsTwoCochainOn W S κ → (∀ v ∈ S, iv W v (rs W v κ) = 0) →
  ∃ θ : W → Z2, IsLocallyConstant θ ∧ FactorsThroughUnramifiedOff W S θ ∧ κ = dd θ

def CharacterRankReduction : Prop := N3 → UnramifiedTowerFamily.Q1 → HermiteFrobeniusOpenSubgroup → SymmetricFormModTwoProperty → K0

def BdOf : Prop := N3 → Bd

end CharactersAndValuations
end G
end PadicSections
