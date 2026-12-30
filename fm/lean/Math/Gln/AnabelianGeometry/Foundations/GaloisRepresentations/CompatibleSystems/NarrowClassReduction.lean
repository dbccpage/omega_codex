import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClasses
set_option linter.unusedVariables false
noncomputable section
namespace PadicSections.G.NarrowClassReduction
open Classical NumberField Finset
open scoped commutatorElement
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring)
open CompatibleSystemConstruction (FinitePrime₆ IntegralParamQuaternionAlgebra dm IsTotallyDefinite IsDefiniteRamifiedExactlyAt₂ IsUnitActionWithContent GoodPrimeSet IsGoodPrimeAway SatisfiesHeckeRecursion HasBoundedForms ListsSphereCarriers IsEigenvalueFamily₂)
variable (l : ℕ) [Fact l.Prime]
section
variable (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 (Fx W))))
def NearEisensteinFamily (h : ℕ) (y : (k : HilbertQuasimodularForms.T (Fx W) → ℕ) → Fin (h * dm k) → Ideal (𝓞 (Fx W)) → Qb) : Prop := ∃ (C M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W)))), h ≠ 0 ∧ M ≠ 0 ∧ RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 ∧
  ∀ k, k ≠ 0 → (∀ i, SatisfiesHeckeRecursion l St (y k i) ∧ HasBoundedForms W M 𝒜 k (y k i) ∧ (∀ k' i', k' ≠ 0 → y k' i' = y k i → k' = k) ∧
      ∀ d : ℕ, (∀ τ, k τ ≤ d) → (∀ s : Qb ≃+* Qb, ∃ k' i', k' ≠ 0 ∧ (∀ τ, k' τ ≤ d) ∧ ⇑s ∘ y k i = y k' i') ∧
        ∀ 𝔫, IsIntegral ℤ ((Ideal.absNorm 𝔫 : Qb) ^ d * y k i 𝔫)) ∧
    (CompatibleSystemConstruction.EqOfAlmostAllPrimesEq (y k) → dm k ≤ C * #((univ.filter fun i => ∀ 𝔭, IsGoodPrimeAway l St 𝔭 →
      ‖j (y k i 𝔭 - 1 - (Ideal.absNorm 𝔭 : Qb))‖ ^ h ≤ ‖(l : PadicAlgCl l)‖).image (y k)))
def HasGaloisRepresentation₂ (y : Ideal (𝓞 (Fx W)) → Qb) : Prop := ∃ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] E) (r : W →* GL (Fin 2) E),
  Continuous r ∧ PrimeExponentGaloisCohomology.Lc l W ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom) St r ∧
    (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → IsGoodPrimeAway l St (pu W u) →
      (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) = j (y (pu W u))
end
def NearEisensteinOnVertices : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 (Fx W)))) (a b : 𝓞 (Fx W)) (V : Type)
  [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 (Fx W))) (o : V) (w : FinitePrime₆ (Fx W) → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ (Fx W) → V → ℤ), TwoAdicTraceWeights.IsOpenContainingConjugations W →
  2 ≤ Module.finrank ℚ (Fx W) → PrimeExponentGaloisCohomology.AreMaximalAwayFromPrime l W St → IsDefiniteRamifiedExactlyAt₂ a b St → IsUnitActionWithContent (GoodPrimeSet l St) d o w n →
  ∃ (h : ℕ) (B : Ideal (𝓞 (Fx W)) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (x : Fin h → V) (y : _), ListsSphereCarriers l St B d x ∧ (∀ k, IsEigenvalueFamily₂ l St B k (y k)) ∧ NearEisensteinFamily l W j St h y
def EigensystemConclusionWithClause (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ) (Z : ℕ → (Ideal (𝓞 (Fx W)) → Qb) → Prop) : Prop :=
  ∃ (b : ℕ) (c C : ℝ) (M : Ideal (𝓞 (Fx W)) → ℕ), 1 ≤ b ∧ 0 < c ∧ (∀ 𝔞, M 𝔞 ≠ 0) ∧ ∀ d : ℕ, 1 ≤ d → ∃ X Y : Finset (Ideal (𝓞 (Fx W)) → Qb), (∀ x ∈ Y, Z d x) ∧ X ⊆ Y ∧
    c * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ≤ #X ∧ (#Y : ℝ) ≤ C * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ∧ RealQuadraticModularity.EigensystemSetClause W N M d Y ∧
    ∀ x ∈ X, ∃ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] E) (r : W →* GL (Fin 2) E), Continuous r ∧
      PrimeExponentGaloisCohomology.Lc l W ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom) St r ∧ (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
      (∀ g : W, ‖(((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) - (1 + PadicProModularity.cy l g.1)‖ ^ b ≤ ‖(l : PadicAlgCl l)‖) ∧
      ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
        (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) = j (x (pu W u))
def P0 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St : Finset (Ideal (𝓞 (Fx W)))) (N h : ℕ) (y : _), TwoAdicTraceWeights.IsOpenContainingConjugations W →
  PrimeExponentGaloisCohomology.AreMaximalAwayFromPrime l W St → 2 ≤ Module.finrank ℚ (Fx W) → 4 * l ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) → NearEisensteinFamily l W j St h y →
  (∀ k i, k ≠ 0 → HasGaloisRepresentation₂ l W j St (y k i)) → EigensystemConclusionWithClause l W j St N fun d x => ∃ k i, k ≠ 0 ∧ (∀ τ, k τ ≤ d) ∧
    x = fun 𝔫 => if IsCoprime 𝔫 (Ideal.span {(N : 𝓞 (Fx W))}) then y k i 𝔫 else 0
def NarrowClassReductionImplication : Prop := HilbertQuasimodularForms.F0 → CompatibleSystemConstruction.X0 → CompatibleSystemConstruction.X1 → CompatibleSystemConstruction.X2 → CompatibleSystemConstruction.X3 → CompatibleSystemConstruction.CharacterHarmonicStatement → CompatibleSystemConstruction.E1 l → CompatibleSystemConstruction.E2 → CompatibleSystemConstruction.ThetaSeriesModular → CompatibleSystemConstruction.ThetaSeriesBounded → CompatibleSystemConstruction.EntriesAreThetaSums → CompatibleSystemConstruction.SystemDeterminesWeight → CompatibleSystemConstruction.PeterssonProductExists → CompatibleSystemConstruction.EigensystemOrthogonality → CompatibleSystemConstruction.L4 → CompatibleSystemConstruction.L5 →
  CompatibleSystemConstruction.L2 → CompatibleSystemConstruction.L7 → NearEisensteinOnVertices l
end PadicSections.G.NarrowClassReduction
