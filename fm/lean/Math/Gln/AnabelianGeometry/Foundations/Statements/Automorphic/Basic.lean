import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.RayCharacter
import Gln.AnabelianGeometry.Foundations.Statements.Automorphic.Congruence
import Gln.AnabelianGeometry.Foundations.Statements.TraceFunctions.Part02
noncomputable section
open Classical NumberField Matrix
namespace PadicSections.G.ParallelWeightSystems
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx)
section D
variable {l : ℕ} [Fact l.Prime]
def IsFixedFieldInclusion {W W' : Subgroup AbsoluteGaloisGroupRat₄} (i : Fx W →+* Fx W') : Prop := W' ≤ W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧ ∀ c, (i c : HE.Cl ℚ) = c
def UniformWeightData (j : Qc →+* PadicAlgCl l) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)] (r : W →* GL (Fin 2) (PadicAlgCl l))
    (V : HilbertQuasimodularForms.T (Fx W) → ℤ) : Prop := l ≠ 2 ∧ (∃ S, PadicProModularity.IsEisensteinTraceRep l W S r) ∧ (∀ g, (r g).1.det = PadicProModularity.cy l g.1) ∧ MultivariableSenOperator V ∧ (∃ τ₀, V τ₀ = 1 ∧ InducesRealEmbedding (jc j) ι W τ₀) ∧
  ∀ (W' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W')] (i : Fx W →+* Fx W'), IsFixedFieldInclusion i → (∃ τ, InducesRealEmbedding (jc j) ι W' τ) ∧ ∃ N₀ ≠ 0, ∀ N ≠ 0, N₀ ∣ N → ∀ y,
    PadicProModularity.IsNormMultiplicativeIdealSystem W' N y → PadicProModularity.IdealSystemTraceCondition l W W' r N y → (∀ 𝔫, y 𝔫 ∈ j.range) ∧ ∃ a, PadicProModularity.IsSupportedCoefficientFamily l j W' N y (fun τ => V (τ.comp i)) ⊤ 1 a
def IsRootSignExtension {F : Type} [Field F] [NumberField F] (j : Qc →+* PadicAlgCl l) (V : HilbertQuasimodularForms.T F → ℤ) (ε : Ideal (𝓞 F) → Qc) : Prop :=
  (∀ 𝔪 𝔫, ε (𝔪 * 𝔫) = ε 𝔪 * ε 𝔫) ∧ (∃ h > 0, ∀ 𝔫 ≠ ⊥, ε 𝔫 ^ h = 1) ∧ ∃ N ≠ 0, ∀ ν (b : Qc), PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν → (b : ℂ) = Cv.hp V 2 ν →
    ε (Ideal.span {ν}) ^ 2 = 1 ∧ ‖j (ε (Ideal.span {ν}) * b) - 1‖ < 1
def rm {W : Subgroup AbsoluteGaloisGroupRat₄} (r : W →* GL (Fin 2) (PadicAlgCl l)) : AbsoluteGaloisGroupRat₄ → M2 l := fun g => if h : g ∈ W then (r ⟨g, h⟩).1.map (↑) else 1
def HasHilbertSeriesPair (j : Qc →+* ℂ_[l]) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (r : AbsoluteGaloisGroupRat₄ → M2 l) : Prop := ∃ (_ : NumberField (Fx W)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ)
  (τ₀ : HilbertQuasimodularForms.T (Fx W)) (M : ℕ) (A a : 𝓞 (Fx W) → Qc) (k : FinitePadicSubfield l), l ≠ 2 ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ MultivariableSenOperator V ∧ V τ₀ = 1 ∧ InducesRealEmbedding j ι W τ₀ ∧ B0 j V M A a ∧
    Tq j W M 0 V a r ∧ ∀ g ∈ W, HasEntriesInSubfield k (r g)
end D
def RootSignExtensionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : SectionDatumSenTheory.PruferCharEmbedding l) (ι : HE.Cl ℚ →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), ProLSectionsOverRationals.IsOddPrimeMatrixDatum ι X U → ∀ S s x, ProLSectionsOverRationals.IsUnramifiedWithFrobeniusPoints S s → ¬ Wall x →
  sm x < 1 ∨ 2 < sm x → ∃ (W : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W)) (r : _) (j : _) (V : _), CyclicCoverCharacterSums.LiftsProjectiveActionAtNode U s x W r ∧ PadicProModularity.IsEisensteinTraceRep l W S r ∧ UniformWeightData j ι W r V
def E0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (F : Type) [Field F] [NumberField F] V, l ≠ 2 → IsTotallyReal F → (∃ ε, IsRootSignExtension (F := F) j V ε) ∧
  ∀ ε (F' : Type) [Field F'] [NumberField F'] [Algebra F F'], IsTotallyReal F' → IsRootSignExtension j V ε →
    IsRootSignExtension j (fun τ : HilbertQuasimodularForms.T F' => V (τ.comp (algebraMap F F'))) fun 𝔫 => ε (Ideal.relNorm (𝓞 F) 𝔫)
def DefiniteModularityAscends : Prop := ∀ (l : ℕ) [Fact l.Prime] (W W' W'' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W')] [NumberField (Fx W'')] S r, l ≠ 2 → PadicProModularity.IsEisensteinTraceRep l W S r → W' ≤ W →
  CuspFormModules.IsPrimeIndexNormalPair W' W'' → AutomorphicCongruenceStatements.IsDefiniteQuaternionModular l W W' r → AutomorphicCongruenceStatements.IsDefiniteQuaternionModular l W W'' r
def GaloisRepHilbertStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
  (r : W →* GL (Fin 2) (PadicAlgCl l)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ), UniformWeightData j ι W r V → PadicProModularity.FiniteSystemStatement l → ∀ (W' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W')] (i : Fx W →+* Fx W') ε (N₁ : ℕ),
  N₁ ≠ 0 → IsFixedFieldInclusion i → AutomorphicCongruenceStatements.IsDefiniteQuaternionModular l W W' r → IsRootSignExtension j (fun τ => V (τ.comp i)) ε → ∃ (N : ℕ) (x : _) (a : _) (Ω : IntermediateField ℚ Qc), CuspFormModules.IsRaySeriesForm (fun τ => V (τ.comp i)) N x ε a ∧
    PadicProModularity.IdealSystemTraceCondition l W W' r N (j ∘ x) ∧ (∀ 𝔫, ‖j (x 𝔫)‖ ≤ 1) ∧ FiniteDimensional ℚ Ω ∧ (∀ ν, a ν ∈ Ω) ∧ l * N₁ ∣ N ∧ Tq (jc j) W' N 0 (fun τ => V (τ.comp i)) a (rm r)
def BiquadraticStepsExist : Prop := ∀ (l : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₄), l.Prime → l ≠ 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W → ∃ (W₁ W₂ : Subgroup AbsoluteGaloisGroupRat₄) (_ : NumberField (Fx W₂)) (σ τ : Fx W₂ ≃+* Fx W₂)
  (ϖ : (Fx W₂)ˣ), CuspFormModules.IsPrimeIndexNormalPair W W₁ ∧ CuspFormModules.IsPrimeIndexNormalPair W₁ W₂ ∧ (∀ ρ ∈ [σ, τ], ∃ g ∈ W, ∀ y, (ρ y : HE.Cl ℚ) = g y) ∧ σ ϖ = -ϖ ∧ τ ϖ = ϖ ∧ (∀ y, τ (τ y) = y) ∧
  ∀ 𝔭 : CompatibleSystemConstruction.FinitePrime₆ (Fx W₂), (l : 𝓞 (Fx W₂)) ∈ 𝔭.asIdeal → CompatibleSystemConstruction.od 𝔭 ϖ = 1 ∧ (∀ y, CompatibleSystemConstruction.od 𝔭 (σ y) = CompatibleSystemConstruction.od 𝔭 y ∧ CompatibleSystemConstruction.od 𝔭 (τ y) = CompatibleSystemConstruction.od 𝔭 y) ∧
    (∀ y, 𝔭.valuation _ y ≤ 1 → 𝔭.valuation _ (σ y - y) < 1) ∧ ∃ y, 𝔭.valuation _ y ≤ 1 ∧ 𝔭.valuation _ (τ y - y) = 1
def TotallyRealRepresentationTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W)]
  (r : W →* GL (Fin 2) (PadicAlgCl l)) (V : HilbertQuasimodularForms.T (Fx W) → ℤ), UniformWeightData j ι W r V → PadicProModularity.FiniteSystemStatement l → ∀ (W' : Subgroup AbsoluteGaloisGroupRat₄) [NumberField (Fx W')],
  W' ≤ W → TwoAdicTraceWeights.IsOpenContainingConjugations W' → AutomorphicCongruenceStatements.IsDefiniteQuaternionModular l W W' r → ∃ W'' ≤ W', HasHilbertSeriesPair (jc j) ι W'' (rm r)
def OpenSubgroupOfHilbertSeriesPair : Prop := FrobeniusTraceCharacters.GR' → ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) ι W r, HasHilbertSeriesPair j ι W r → ∀ W₁ : Subgroup AbsoluteGaloisGroupRat₄, IsOpen (W₁ : Set AbsoluteGaloisGroupRat₄) →
  ∃ W₂ ≤ W₁, ∃ k m L η R Z, FrobeniusTraceCharacters.LocalCharacterCondition ι W₂ k η L ∧ IsLimitOfSystems (R := R) k W₂ m L r Z
def ProLSectionsOfCompatibleSystems : Prop := FrobeniusTraceCharacters.GR' → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → CompatibleSystemConstruction.G2 l ∧ PadicProModularity.FiniteSystemStatement l) → ProLSectionsOverRationals.H1
end PadicSections.G.ParallelWeightSystems
