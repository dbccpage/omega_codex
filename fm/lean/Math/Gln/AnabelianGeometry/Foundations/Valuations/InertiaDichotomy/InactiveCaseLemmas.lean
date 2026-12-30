import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.ConstantsEmbeddingExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.EvaluationTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.OnePair
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Powers

noncomputable section

namespace PadicSections
namespace G
namespace TrivialPartnerConstants

open HE Polynomial

theorem inert_const {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP (Cl E) p] (g : GK E)
    (w : ValuationSubring (Cl E)) (h : InertAt g w) : ∀ c ∈ kSet (K := E) p, g c = c := by
  intro c hc
  have hcw := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p w hc
  have hgc := FrobeniusOnConstants.map_mem_kSet₂ p g hc
  exact GeomSumConstantValues.const_eq p w (g c) c hgc hc (h.2 c hcw)

theorem proL_pow {K : Type} [Field K] (l : ℕ) {g : GK K} (h : IsProLElement l g) (e : ℕ) :
    IsProLElement l (g ^ e) := by
  intro N hN
  obtain ⟨a, ha⟩ := h N hN
  exact ⟨a, by rw [← pow_mul, mul_comm, pow_mul]; exact N.pow_mem ha e⟩

theorem const_pow {K : Type} [Field K] (p : ℕ) {g : GK K} (h : ∀ c ∈ kSet (K := K) p, g c = c)
    (e : ℕ) : ∀ c ∈ kSet (K := K) p, (g ^ e) c = c := by
  intro c hc
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h c hc, ih]

theorem charCl {ka K : Type} [Field ka] (p : ℕ) [CharP ka p] [Field K] [Algebra ka K] :
    CharP (Cl K) p := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem one_kOm {K : Type} [Field K] (p : ℕ) (D : Datum K) : (1 : D.Om) ∈ algebraicConstants p D :=
  ⟨1, le_refl 1, by rw [one_pow]⟩

theorem zero_kOm {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) : (0 : D.Om) ∈ algebraicConstants p D :=
  ⟨1, le_refl 1, by rw [pow_one, zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem eval_ne {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p)
    (he1 : IsConstantFieldEmbedding p D e1) (P : Polynomial D.Om) (hP : P ≠ 0) (hc : ∀ n, P.coeff n ∈ algebraicConstants p D) :
    (cMapE1 p D e1 P).eval (cX p) ≠ 0 := by
  classical
  have he10 : e1 0 = 0 := constantsEmbedding_map_zero he1
  have hmem : ∀ n, e1 (P.coeff n) ∈ algebraicClosure (ZMod p) (RatFuncZModClosure p) := by
    intro n
    obtain ⟨k, hk, hx⟩ := he1.2.1 (hc n)
    exact mem_algebraicClosure_iff.2 (AlgebraicOfFrobeniusPower.isAlg_of_pow _ k hk hx)
  let g : Polynomial (algebraicClosure (ZMod p) (RatFuncZModClosure p)) :=
    ∑ n ∈ P.support, monomial n (⟨e1 (P.coeff n), hmem n⟩ : algebraicClosure (ZMod p) (RatFuncZModClosure p))
  have hmap : g.map (algebraMap (algebraicClosure (ZMod p) (RatFuncZModClosure p)) (RatFuncZModClosure p)) = cMapE1 p D e1 P := by
    simp [g, cMapE1, Polynomial.map_sum]
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : cMapE1 p D e1 P = 0 := by rw [← hmap, h0, Polynomial.map_zero]
    have h2 := congrArg (fun f => f.coeff P.natDegree) h1
    simp only [coeff_map_constantsEmbedding he10, coeff_zero] at h2
    have : P.coeff P.natDegree = 0 := he1.1 (hc _) (zero_kOm p D) (by rw [h2, he10])
    exact hP (leadingCoeff_eq_zero.1 this)
  have htr : Transcendental (ZMod p) (cX p) := by
    unfold cX
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective]
    exact RatFunc.transcendental_X
  have htrL : Transcendental (algebraicClosure (ZMod p) (RatFuncZModClosure p)) (cX p) :=
    (Algebra.IsAlgebraic.transcendental_iff (ZMod p) (algebraicClosure (ZMod p) (RatFuncZModClosure p))).1 htr
  intro hev
  apply htrL
  refine ⟨g, hg0, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hmap]
  exact hev

end TrivialPartnerConstants
end G
end PadicSections

end
