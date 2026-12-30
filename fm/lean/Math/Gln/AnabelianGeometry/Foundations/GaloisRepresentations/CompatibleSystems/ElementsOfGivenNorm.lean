import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.GoodPrimes
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.UnramifiedCharacters

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset IsDedekindDomain
open RealQuadraticModularity (Fx)

abbrev FinitePrime₆ (F : Type) [Field F] : Type := HeightOneSpectrum (𝓞 F)
abbrev IntegralParamQuaternionAlgebra {F : Type} [Field F] (a b : 𝓞 F) : Type := QuaternionAlgebra F (a : F) 0 (b : F)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def nr (γ : IntegralParamQuaternionAlgebra a b) : F := (γ * star γ).re
def co (γ : IntegralParamQuaternionAlgebra a b) : Fin 4 → F := ![γ.re, γ.imI, γ.imJ, γ.imK]
def od (𝔭 : FinitePrime₆ F) (x : F) : ℤ := - WithZero.log (𝔭.valuation F x)
def CoordinatesOrderAtLeast (𝔭 : FinitePrime₆ F) (m : ℤ) (γ : IntegralParamQuaternionAlgebra a b) : Prop := ∀ c, co γ c = 0 ∨ m ≤ od 𝔭 (co γ c)
def ct (𝔭 : FinitePrime₆ F) (𝔫 : Ideal (𝓞 F)) : ℕ := (UniqueFactorizationMonoid.normalizedFactors 𝔫).count 𝔭.asIdeal
def IsTotallyDefinite (a b : 𝓞 F) : Prop := IsTotallyReal F ∧ HilbertQuasimodularForms.Pos (-a) ∧ HilbertQuasimodularForms.Pos (-b)
def IsLocalSquareModFour (𝔭 : FinitePrime₆ F) (x : F) : Prop := ∃ z : F, 𝔭.valuation F (x * z ^ 2 - 1) < 𝔭.valuation F 4
def SplittingCriterionAt (a b : 𝓞 F) (𝔭 : FinitePrime₆ F) : Prop :=
  IsLocalSquareModFour 𝔭 (a : F) ∨ IsLocalSquareModFour 𝔭 (b : F) ∨ (2 : 𝓞 F) ∉ 𝔭.asIdeal ∧ Even (od 𝔭 (a : F)) ∧ Even (od 𝔭 (b : F))
def IsDivisionAt (a b : 𝓞 F) (𝔮 : FinitePrime₆ F) : Prop := ∀ γ γ' : IntegralParamQuaternionAlgebra a b,
  𝔮.valuation F (nr (γ + γ')) ≤ max (𝔮.valuation F (nr γ)) (𝔮.valuation F (nr γ'))
def IsDefiniteRamifiedExactlyAt₂ (a b : 𝓞 F) (St : Finset (Ideal (𝓞 F))) : Prop :=
  IsTotallyDefinite a b ∧ ∀ 𝔭 : FinitePrime₆ F, (𝔭.asIdeal ∈ St → IsDivisionAt a b 𝔭) ∧ (𝔭.asIdeal ∉ St → SplittingCriterionAt a b 𝔭)

def Tr {V : Type} (P : Set (FinitePrime₆ F)) (d : V → V → Ideal (𝓞 F)) : Prop := ∀ x y, d x y = d y x ∧ d x y ≠ ⊥ ∧ (d x y = ⊤ ↔ x = y) ∧
  ∀ 𝔭 : FinitePrime₆ F, (𝔭 ∉ P → ¬ 𝔭.asIdeal ∣ d x y) ∧ (𝔭 ∈ P → {x' | d x x' = 𝔭.asIdeal}.ncard = Ideal.absNorm 𝔭.asIdeal + 1 ∧
    (∀ x', d x x' = 𝔭.asIdeal → d x' y = 𝔭.asIdeal * d x y ∨ 𝔭.asIdeal * d x' y = d x y) ∧
    (𝔭.asIdeal ∣ d x y → ∃! x', d x x' = 𝔭.asIdeal ∧ 𝔭.asIdeal * d x' y = d x y))

def IsUnitActionWithContent {V : Type} [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (P : Set (FinitePrime₆ F)) (d : V → V → Ideal (𝓞 F)) (o : V)
    (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) : Prop := Tr P d ∧
  (∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (x y : V), d (γ • x) (γ • y) = d x y ∧ ((∃ c : F, γ.1 = algebraMap F _ c) → γ • x = x)) ∧
  (∀ 𝔭 ∈ P, ∀ (x y : V) (γ : (IntegralParamQuaternionAlgebra a b)ˣ), od 𝔭 (nr γ.1) = ct 𝔭 (d x (γ • y)) + 2 * w 𝔭 x y γ.1 + n 𝔭 x - n 𝔭 y ∧
    (∀ c : F, c ≠ 0 → w 𝔭 x y (c • γ.1) = od 𝔭 c + w 𝔭 x y γ.1) ∧
    (∀ γ' : (IntegralParamQuaternionAlgebra a b)ˣ, γ.1 + γ'.1 = 0 ∨ min (w 𝔭 x y γ.1) (w 𝔭 x y γ'.1) ≤ w 𝔭 x y (γ.1 + γ'.1)) ∧
    (γ.1.re = 0 ∨ w 𝔭 x x γ.1 ≤ od 𝔭 (2 * γ.1.re))) ∧
  (∀ x y : V, ∃ 𝔪 : Ideal (𝓞 F), 𝔪 ≠ ⊥ ∧ ∀ 𝔭 ∈ P, |n 𝔭 x| ≤ ct 𝔭 𝔪 ∧ ∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℤ),
    (m ≤ w 𝔭 x y γ.1 → CoordinatesOrderAtLeast 𝔭 (m - ct 𝔭 𝔪) γ.1) ∧ (CoordinatesOrderAtLeast 𝔭 m γ.1 → m - ct 𝔭 𝔪 ≤ w 𝔭 x y γ.1)) ∧
  ∀ 𝔭 ∈ P, ∀ x : V, n 𝔭 o = 0 ∧ n 𝔭 x = ct 𝔭 (d o x) ∧ ∀ A B : AddSubgroup (IntegralParamQuaternionAlgebra a b),
    (∀ γ, γ ∈ A ↔ γ = 0 ∨ 0 ≤ w 𝔭 x o γ) → (∀ γ, γ ∈ B ↔ γ = 0 ∨ 0 ≤ w 𝔭 o o γ) →
    A.relIndex B = Ideal.absNorm 𝔭.asIdeal ^ (2 * ct 𝔭 (d o x))
def ExistsUnitAction (a b : 𝓞 F) (P : Set (FinitePrime₆ F)) (X : Prop) : Prop := ∃ (V : Type) (_ : MulAction (IntegralParamQuaternionAlgebra a b)ˣ V) (d : V → V → Ideal (𝓞 F)) (o : V)
  (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ), IsUnitActionWithContent P d o w n ∧
    (X → ∀ 𝔭 ∈ P, ∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℤ), m ≤ w 𝔭 o o γ.1 ↔ CoordinatesOrderAtLeast 𝔭 m γ.1)
def IsScalarCongruentOne (l : ℕ) (γ : IntegralParamQuaternionAlgebra a b) : Prop := ∃ c : F, ∀ 𝔭 : FinitePrime₆ F, (l : 𝓞 F) ∈ 𝔭.asIdeal → CoordinatesOrderAtLeast 𝔭 (od 𝔭 (l : F)) (c • γ - 1)
def GoodPrimeSet (l : ℕ) (St : Finset (Ideal (𝓞 F))) : Set (FinitePrime₆ F) := {𝔭 | IsGoodPrimeAway l St 𝔭.asIdeal}
end

def QuaternionAlgebraExists₂ : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W → (∀ 𝔮 ∈ St, 𝔮.IsMaximal) →
  Even (Module.finrank ℚ (Fx W) + #St) → ∃ a b : 𝓞 (Fx W), IsDefiniteRamifiedExactlyAt₂ a b St
def DivisionOfNonzeroSymbol : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (α β : HE.Cl ℚ) (𝔮 : FinitePrime₆ (Fx W))
  (u : {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}), IsOpen (W : Set (HE.GK ℚ)) → α ^ 2 = ((a : Fx W) : HE.Cl ℚ) →
  β ^ 2 = ((b : Fx W) : HE.Cl ℚ) → RealQuadraticModularity.pu W u.1 = 𝔮.asIdeal →
  CharactersAndValuations.iv W (.inl u) (CharactersAndValuations.cup (CharactersAndValuations.rs1 W (.inl u) (ModTwoCohomologyClasses.kc W β)) (CharactersAndValuations.rs1 W (.inl u) (ModTwoCohomologyClasses.kc W α))) ≠ 0 → IsDivisionAt a b 𝔮
def SplitCompletionSolution : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ 𝔭 : FinitePrime₆ F, a ≠ 0 → b ≠ 0 → SplittingCriterionAt a b 𝔭 → ∃ u v : 𝔭.adicCompletion F,
  u ^ 2 - algebraMap F _ (a : F) * v ^ 2 = algebraMap F _ (b : F) ∧ (2 * a * b ∉ 𝔭.asIdeal → Valued.v u ≤ 1 ∧ Valued.v v ≤ 1)
def Lo : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ 𝔭 : FinitePrime₆ F, IsTotallyDefinite a b → SplittingCriterionAt a b 𝔭 → ExistsUnitAction a b {𝔭} (2 * a * b ∉ 𝔭.asIdeal)
def UnitActionAtSplitPrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ P : Set (FinitePrime₆ F), IsTotallyDefinite a b → (∀ 𝔭 ∈ P, SplittingCriterionAt a b 𝔭) → ExistsUnitAction a b P False
def DivisionPrimeBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ 𝔮 : FinitePrime₆ F, IsTotallyDefinite a b → IsDivisionAt a b 𝔮 → ∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℤ), 2 * m ≤ od 𝔮 (nr γ.1) →
  CoordinatesOrderAtLeast 𝔮 (m - od 𝔮 (2 * (a : F) * b)) γ.1 ∧ (γ.1.re = 0 ∨ od 𝔮 (nr γ.1) ≤ 2 * od 𝔮 (2 * γ.1.re))
def ForAllQuaternionActions (X : ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (l : ℕ) (St : Finset (Ideal (𝓞 F))) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V],
    (V → V → Ideal (𝓞 F)) → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ (l : ℕ) (St : Finset (Ideal (𝓞 F))) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V]
  (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ), l.Prime → IsDefiniteRamifiedExactlyAt₂ a b St →
  (∀ 𝔮 ∈ St, 𝔮.IsMaximal ∧ (l : 𝓞 F) ∉ 𝔮) → IsUnitActionWithContent (GoodPrimeSet l St) d o w n → X F a b l St V d
def FinitelyManyOrbits : Prop := ForAllQuaternionActions fun F _ _ a b l St V _ d => ∃ T : Finset V, ∀ x : V, ∃ t ∈ T, ∃ γ : (IntegralParamQuaternionAlgebra a b)ˣ, IsScalarCongruentOne l γ.1 ∧ x = γ • t
def Fr : Prop := ForAllQuaternionActions fun F _ _ a b l St V _ d => ∀ (x : V) (γ : (IntegralParamQuaternionAlgebra a b)ˣ), IsScalarCongruentOne l γ.1 → (∃ c : F, γ.1 = algebraMap F _ c) ∨
  (2 : ℚ) ^ Module.finrank ℚ F ≤ Algebra.norm ℚ (1 - γ.1.re ^ 2 / nr γ.1) * Ideal.absNorm (d x (γ • x))
def GivenNormCountBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), ∀ St, IsDefiniteRamifiedExactlyAt₂ a b St → ∃ C : ℕ, ∀ ν : 𝓞 F, ν ≠ 0 →
  {γ : IntegralParamQuaternionAlgebra a b | (∀ 𝔭 : FinitePrime₆ F, CoordinatesOrderAtLeast 𝔭 0 γ) ∧ nr γ = ν}.encard ≤ (C * ∑ᶠ 𝔢 ∈ {𝔢 : Ideal (𝓞 F) | ν ∈ 𝔢}, Ideal.absNorm 𝔢 : ℕ)

def LoOf : Prop := SplitCompletionSolution → Lo
def UnitActionAtSplitPrimesImplication : Prop := Lo → UnitActionAtSplitPrimes
def GivenNormElementsImplication : Prop := HermiteFrobeniusOpenSubgroup → CharactersAndValuations.FixedFieldPrimesAndOrbits → ModTwoCohomologyClasses.HasseGlobalDualityApproximation → ModTwoCohomologyClasses.LocalDualityAtEveryPlace → ModTwoCohomologyClasses.LocalCharacterDimension → ModTwoCohomologyClasses.CharactersUnramifiedOffOrbits → ModTwoCohomologyClasses.UnramifiedCharactersLine → ModTwoCohomologyClasses.KummerTheoryClosedSubgroup → ModTwoCohomologyClasses.DensityAndHenselSquares → ModTwoCohomologyClasses.SqrtUnramifiedIffEvenOrder → ModTwoCohomologyClasses.DecompositionGroupProperties → DivisionOfNonzeroSymbol → QuaternionAlgebraExists₂
def FrOf : Prop := DivisionPrimeBound → Fr

end CompatibleSystemConstruction
end G
end PadicSections
