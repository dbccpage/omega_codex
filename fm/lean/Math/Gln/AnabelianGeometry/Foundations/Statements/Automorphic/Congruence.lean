import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.EmbeddingHasseTheta
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClasses
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.OrderTwoCharacter
set_option linter.unusedVariables false
noncomputable section
namespace PadicSections.G.AutomorphicCongruenceStatements
open Classical NumberField Finset
open RealQuadraticModularity (Fx Qb)
open CompatibleSystemConstruction (FinitePrime₆ IntegralParamQuaternionAlgebra nr HarmonicPolynomials pk dm IsTotallyDefinite IsDefiniteRamifiedExactlyAt₂ IsUnitActionWithContent ExistsUnitAction Tr IsScalarCongruentOne GoodPrimeSet IsGoodPrimeAway SatisfiesHeckeRecursion ListsSphereCarriers B1 B3 IsEigenvalueFamily₂ HasIntegralCoordinates₂ CoordinatesOrderAtLeast ct)
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ up IntegralFiniteAdeles₇ ih FiniteAdelicQuaternionUnits QuaternionPrincipalCongruenceSubgroup HeckeSetAtPrime IsQuaternionFormSystem mp HasQuaternionCoordinatesIn)
section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def IsCongruentAtPrimesOfModulus (m : ℕ) (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (g : FiniteAdelicQuaternionUnits a b) : Prop := ∃ t : ℕ, t.Coprime m ∧
  HasQuaternionCoordinatesIn (ih (Ideal.span {(m : 𝓞 F)})) ((t : FiniteAdeles₁₀ F) • (mp (algebraMap F (FiniteAdeles₁₀ F)) (γ⁻¹).1 * g.1 - 1))
def cut (N : ℕ) (y : Ideal (𝓞 F) → Qb) : Ideal (𝓞 F) → Qb := fun 𝔫 => if IsCoprime 𝔫 (Ideal.span {(N : 𝓞 F)}) then y 𝔫 else 0
variable {V : Type} [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F))
def IsVertexEigenform (l : ℕ) (St : Finset (Ideal (𝓞 F))) (k : HilbertQuasimodularForms.T F → ℕ) (y : Ideal (𝓞 F) → Qb) (f : V → IntegralParamQuaternionAlgebra a b → ℂ) : Prop := f ≠ 0 ∧ ∀ x, f x ∈ HarmonicPolynomials a b k ∧
  (∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) ξ, IsScalarCongruentOne l γ.1 → f (γ • x) (γ.1 * ξ) = pk k (nr γ.1) * f x ξ) ∧
  ∀ 𝔭, IsGoodPrimeAway l St 𝔭 → ∑ᶠ x' ∈ {x' | d x x' = 𝔭}, f x' = ((y 𝔭 : Qb) : ℂ) • f x
def IsVertexTranslate (N : ℕ) (x : V) (v : FiniteAdelicQuaternionUnits a b → V) : Prop := v 1 = x ∧
  (∀ g (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℕ) (𝔭 : FinitePrime₆ F), N ∣ m → m ≠ 0 → IsCongruentAtPrimesOfModulus m γ g → (m : 𝓞 F) ∈ 𝔭.asIdeal → ¬ 𝔭.asIdeal ∣ d (v g) (γ • x)) ∧
  ∀ g g', (∀ γ : (IntegralParamQuaternionAlgebra a b)ˣ, g'.1 = mp (algebraMap F (FiniteAdeles₁₀ F)) γ.1 * g.1 → v g' = γ • v g) ∧ (g' ∈ QuaternionPrincipalCongruenceSubgroup a b N → v (g * g') = v g) ∧
    ∀ z : FiniteAdeles₁₀ F, g'.1 = z • g.1 → v g' = v g
def IsGoodVertexWeight (P : Set (FinitePrime₆ F)) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (N : ℕ) (x : V) : Prop := N ≠ 0 ∧ 2 * a * b ∣ (N : 𝓞 F) ∧ ∀ 𝔭 : FinitePrime₆ F,
  (𝔭 ∉ P → (N : 𝓞 F) ∈ 𝔭.asIdeal) ∧ (𝔭 ∈ P → ∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℤ), (m ≤ w 𝔭 x x γ.1 → CoordinatesOrderAtLeast 𝔭 (m - CompatibleSystemConstruction.od 𝔭 (N : F)) γ.1) ∧
    (CoordinatesOrderAtLeast 𝔭 m γ.1 → m - CompatibleSystemConstruction.od 𝔭 (N : F) ≤ w 𝔭 x x γ.1))
end
def Z1 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ (x : FiniteAdeles₁₀ F) (m : ℕ), m ≠ 0 → (∃ c : F, ∃ z ∈ IntegralFiniteAdeles₇ F, x = algebraMap F _ c + m * z) ∧
    ∃ t : ℕ, t ≠ 0 ∧ t * x ∈ IntegralFiniteAdeles₇ F) ∧ (∀ (𝔫 : Ideal (𝓞 F)) (c : F), algebraMap F (FiniteAdeles₁₀ F) c ∈ ih 𝔫 ↔ ∃ c' ∈ 𝔫, c = c') ∧
  (∀ x ∈ IntegralFiniteAdeles₇ F, (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → x ∉ ih 𝔭) → ∃ y ∈ IntegralFiniteAdeles₇ F, x * y = 1) ∧
  ∀ 𝔫 𝔪 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔪 → ∃ t : (FiniteAdeles₁₀ F)ˣ, t.1 - 1 ∈ ih 𝔪 ∧ ∀ z, z ∈ ih 𝔫 ↔ ∃ c ∈ IntegralFiniteAdeles₇ F, z = t.1 * c
def QuaternionApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (m : ℕ) (g : FiniteAdelicQuaternionUnits a b), IsTotallyDefinite a b → m ≠ 0 → (∃ γ, IsCongruentAtPrimesOfModulus m γ g) ∧ (∀ g', IsCongruentAtPrimesOfModulus m 1 g → IsCongruentAtPrimesOfModulus m 1 g' → IsCongruentAtPrimesOfModulus m 1 (g⁻¹ * g')) ∧
  (∀ γ γ', IsCongruentAtPrimesOfModulus m γ g → IsCongruentAtPrimesOfModulus m γ' g → ∀ 𝔭 : FinitePrime₆ F, (m : 𝓞 F) ∈ 𝔭.asIdeal → CoordinatesOrderAtLeast 𝔭 (CompatibleSystemConstruction.od 𝔭 (m : F)) ((γ⁻¹ * γ').1 - 1)) ∧
  ∀ z : FiniteAdeles₁₀ F, g.1 = z • 1 → ∃ γ, IsCongruentAtPrimesOfModulus m γ g ∧ CompatibleSystemConstruction.IsScalarQuaternion γ.1
def VertexParts : Prop := ∀ (F : Type) [Field F] [NumberField F] (V : Type) (P : Set (FinitePrime₆ F)) (d : V → V → Ideal (𝓞 F)) (x y : V), Tr P d →
  (∀ (z : V) (𝔭 : FinitePrime₆ F), ¬ 𝔭.asIdeal ∣ d x y → ct 𝔭 (d x z) = ct 𝔭 (d y z)) ∧
  ∀ T : Set (FinitePrime₆ F), ∃ z, ∀ 𝔭 : FinitePrime₆ F, (𝔭 ∈ T → ¬ 𝔭.asIdeal ∣ d z x) ∧ (𝔭 ∉ T → ¬ 𝔭.asIdeal ∣ d z y)
def QuaternionPrimeNormElement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (N : ℕ) (𝔭 : Ideal (𝓞 F)), N ≠ 0 → 2 * a * b ∣ (N : 𝓞 F) → 𝔭.IsMaximal → (N : 𝓞 F) ∉ 𝔭 →
  ((Ideal.absNorm 𝔭 + 1 : ℕ) : ℕ∞) ≤ {c : FiniteAdelicQuaternionUnits a b ⧸ QuaternionPrincipalCongruenceSubgroup a b N | c.out ∈ HeckeSetAtPrime a b N 𝔭}.encard
def V1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) (P : Set (FinitePrime₆ F)) (N : ℕ) (x : V), IsTotallyDefinite a b → IsUnitActionWithContent P d o w n → IsGoodVertexWeight P w N x → ∃ v : FiniteAdelicQuaternionUnits a b → V, IsVertexTranslate d N x v
def V2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) (P : Set (FinitePrime₆ F)) (N : ℕ) (x : V) (v : FiniteAdelicQuaternionUnits a b → V), IsTotallyDefinite a b → IsUnitActionWithContent P d o w n → IsGoodVertexWeight P w N x → IsVertexTranslate d N x v →
  (∀ g g', IsCongruentAtPrimesOfModulus N 1 (g⁻¹ * g') → v g = v g' → ∃ u ∈ QuaternionPrincipalCongruenceSubgroup a b N, ∃ z : FiniteAdeles₁₀ F, g'.1 = z • (g * u).1) ∧
  ∀ g (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal → (N : 𝓞 F) ∉ 𝔭 →
    Set.BijOn (fun c : FiniteAdelicQuaternionUnits a b ⧸ QuaternionPrincipalCongruenceSubgroup a b N => v (g * c.out)) {c | c.out ∈ HeckeSetAtPrime a b N 𝔭} {x' | d (v g) x' = 𝔭}
def QuaternionExistenceAtGoodPrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (P : Set (FinitePrime₆ F)), IsTotallyDefinite a b → (∀ 𝔭 ∈ P, 2 * a * b ∉ 𝔭.asIdeal) → ExistsUnitAction a b P True
def HarmonicPolynomialsFinite : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (k : HilbertQuasimodularForms.T F → ℕ), IsTotallyDefinite a b → Module.Finite ℂ (HarmonicPolynomials a b k) ∧ ∀ P ∈ HarmonicPolynomials a b k, (fun ξ => P (star ξ)) ∈ HarmonicPolynomials a b k ∧
  (∀ γ, (fun ξ => P (γ * ξ)) ∈ HarmonicPolynomials a b k) ∧ ∀ (c : F) ξ, P (c • ξ) = pk k (c ^ 2) * P ξ
def QuaternionDoubleCosetProperty : Prop := CompatibleSystemConstruction.ForAllQuaternionActions fun F _ _ a b l St V _ d => ∀ (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (x : Fin h → V) k y i, ListsSphereCarriers l St B d x → IsEigenvalueFamily₂ l St B k y →
  ∃ f : V → IntegralParamQuaternionAlgebra a b → ℂ, IsVertexEigenform d l St k (y i) f
def QuaternionActionAtLevel : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) (N : ℕ), IsTotallyDefinite a b → N ≠ 0 → 2 ∣ N → IsUnitActionWithContent (GoodPrimeSet N ∅) d o w n → ∃ (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (x : Fin h → V),
  ListsSphereCarriers N ∅ B d x ∧ B3 B ∧ ∀ k y (f : V → IntegralParamQuaternionAlgebra a b → ℂ), SatisfiesHeckeRecursion N ∅ y → IsVertexEigenform d N ∅ k y f → ∃ P : Fin h → Fin h → IntegralParamQuaternionAlgebra a b → ℂ, (∀ s t, P s t ∈ HarmonicPolynomials a b k) ∧
    ∀ 𝔫, ((y 𝔫 : Qb) : ℂ) = ∑ s, ∑ t, ∑ γ ∈ B 𝔫 s t, P s t γ.1 / pk k (nr γ.1)
def D1 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (l : ℕ) (St : Finset (Ideal (𝓞 (Fx W)))) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 (Fx W))) (o : V) (w : FinitePrime₆ (Fx W) → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ (Fx W) → V → ℤ),
  l.Prime → IsDefiniteRamifiedExactlyAt₂ a b St → (∀ 𝔮 ∈ St, 𝔮.IsMaximal ∧ (l : 𝓞 (Fx W)) ∉ 𝔮) → IsUnitActionWithContent (GoodPrimeSet l St) d o w n → ∃ N₀ : ℕ, N₀ ≠ 0 ∧ 2 * a * b ∣ (N₀ : 𝓞 (Fx W)) ∧
    ∀ N k y (f : V → IntegralParamQuaternionAlgebra a b → ℂ), N ≠ 0 → N₀ ∣ N → k ≠ 0 → SatisfiesHeckeRecursion l St y → (∀ 𝔫, ((y 𝔫 : Qb) : ℂ).im = 0) → IsVertexEigenform d l St k y f → IsQuaternionFormSystem W a b N k (cut N y)
variable (l : ℕ) [Fact l.Prime]
def IsProModularViaQuaternionForms (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (N : ℕ) (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) : Prop :=
  (∀ 𝔫, ‖x 𝔫‖ ≤ 1) ∧ ∃ (M : Ideal (𝓞 (Fx W)) → ℕ) (C : ℝ) (c : ℕ), (∀ 𝔞, M 𝔞 ≠ 0) ∧ ∀ k : ℕ, ∃ (d : ℕ) (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)),
    (d : ℝ) ≤ C * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) ^ c ∧ RealQuadraticModularity.EigensystemSetClause W N M d Y ∧ (∀ y ∈ Y, ∃ κ, (∀ τ, κ τ ≤ d) ∧ IsQuaternionFormSystem W a b N κ y) ∧
    ∀ P : Ideal (𝓞 (Fx W)) →₀ ℤ, (∀ y ∈ Y, (P.sum fun 𝔫 z => (z : Qb) * y 𝔫) = 0) →
      ‖P.sum fun 𝔫 z => (z : PadicAlgCl l) * x 𝔫‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k
def IsDefiniteQuaternionModular (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  2 ≤ Module.finrank ℚ (Fx W') ∧ ∃ (a b : 𝓞 (Fx W')) (N₀ : ℕ), IsTotallyDefinite a b ∧ N₀ ≠ 0 ∧ 2 * a * b ∣ (N₀ : 𝓞 (Fx W')) ∧ ∀ N : ℕ, N ≠ 0 → N₀ ∣ N →
    ∃ x : Ideal (𝓞 (Fx W')) → PadicAlgCl l, PadicProModularity.IsNormMultiplicativeIdealSystem W' N x ∧ PadicProModularity.IdealSystemTraceCondition l W W' r N x ∧ IsProModularViaQuaternionForms l W' a b N x
def QuaternionicProModularityTheorem : Prop := l ≠ 2 → CompatibleSystemConstruction.G2 l → ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)),
  PadicProModularity.IsEisensteinTraceRep l W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), PrimeExponentGaloisCohomology.RealCyclicPrimeChain W W' ∧ IsDefiniteQuaternionModular l W W' r
def ApOf : Prop := Z1 → QuaternionApproximation
def PrimeNormElementOfHasseNorm : Prop := CompatibleSystemConstruction.SplitCompletionSolution → Z1 → QuaternionPrimeNormElement
def FirstVertexImplication : Prop := Z1 → QuaternionApproximation → VertexParts → V1
def SecondVertexImplication : Prop := Z1 → QuaternionApproximation → VertexParts → QuaternionPrimeNormElement → V2
def AutomorphicCongruenceFirstImplication : Prop := CompatibleSystemConstruction.Lo → QuaternionExistenceAtGoodPrimes
def EvOf : Prop := CompatibleSystemConstruction.Fr → CompatibleSystemConstruction.X1 → HarmonicPolynomialsFinite → QuaternionDoubleCosetProperty
def AutomorphicCongruenceSecondImplication : Prop := CompatibleSystemConstruction.SphereStatement → HarmonicPolynomialsFinite → QuaternionActionAtLevel
def VertexFormImplication : Prop := CompatibleSystemConstruction.FinitelyManyOrbits → Z1 → QuaternionApproximation → V1 → V2 → HarmonicPolynomialsFinite → D1
def ThOf : Prop := CompatibleSystemConstruction.EntriesAreThetaSums → CompatibleSystemConstruction.ThetaSeriesModular → CompatibleSystemConstruction.ThetaSeriesBounded → Z1 → QuaternionApproximation → V1 → V2 → QuaternionExistenceAtGoodPrimes → HarmonicPolynomialsFinite → QuaternionActionAtLevel → QuaternionEmbeddingHasseTheta.QuaternionThetaSeries
end PadicSections.G.AutomorphicCongruenceStatements
