import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.SeparableReadings
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Resultants

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem exists_lift_over_constantsSubfield (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (t : D.Om) (P : Polynomial (Polynomial D.Om))
    (hco : ∀ n i, (P.coeff n).coeff i ∈ HE.algebraicConstants p D) :
    ∃ P₁ : ((algebraicConstantsSubfield p D)[X])[X], P = P₁.map (mapRingHom (algebraicConstantsSubfield p D).subtype) ∧
      specializeCoeffsAt t P = P₁.map (eval₂RingHom (algebraicConstantsSubfield p D).subtype t) ∧
      bivariateTransport e1 P = P₁.map (eval₂RingHom (constantsRingHom p D e1 he1) (HE.cX p)) := by
  classical
  have hcoef : ∀ n, ∃ h : (algebraicConstantsSubfield p D)[X], h.map (algebraicConstantsSubfield p D).subtype = P.coeff n := fun n =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hco n i⟩, rfl⟩)
  choose Pc hPc using hcoef
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ((algebraicConstantsSubfield p D)[X])[X], ∀ n, P₁.coeff n = Pc n := by
    refine ⟨∑ n ∈ P.support, monomial n (Pc n), fun n => ?_⟩
    rw [finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : P.coeff n = 0 := notMem_support_iff.1 h
      apply (Polynomial.map_injective _ (algebraicConstantsSubfield p D).subtype.injective)
      rw [hPc, h0, Polynomial.map_zero]
  refine ⟨P₁, ?_, ?_, ?_⟩
  · ext n : 1
    rw [coeff_map, hP₁, coe_mapRingHom, hPc]
  · ext n : 1
    rw [specializeCoeffsAt, coeff_map, coeff_map, hP₁, coe_evalRingHom, ← hPc, eval_map, coe_eval₂RingHom]
  · ext n : 1
    rw [bivariateTransport, coeff_sum_support_monomial P (fun h => (HE.cMapE1 p D e1 h).eval (HE.cX p))
      (by simp [HE.cMapE1]) n, coeff_map, hP₁, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
    simp only [HE.cMapE1, eval_finsetSum, eval_monomial]
    rw [← hPc, support_map_of_injective _ (algebraicConstantsSubfield p D).subtype.injective]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map]
    rfl

theorem isCoprime_specializeCoeffsAt_of_isCoprime (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (t : D.Om) (ht : t ∉ HE.algebraicConstants p D)
    (P Q : Polynomial (Polynomial D.Om)) (hP : P.Monic)
    (hcoP : ∀ n i, (P.coeff n).coeff i ∈ HE.algebraicConstants p D) (hcoQ : ∀ n i, (Q.coeff n).coeff i ∈ HE.algebraicConstants p D)
    (H : IsCoprime (bivariateTransport e1 P) (bivariateTransport e1 Q)) : IsCoprime (specializeCoeffsAt t P) (specializeCoeffsAt t Q) := by
  obtain ⟨P₁, hP0, hPt, hPX⟩ := exists_lift_over_constantsSubfield p D e1 he1 t P hcoP
  obtain ⟨Q₁, -, hQt, hQX⟩ := exists_lift_over_constantsSubfield p D e1 he1 t Q hcoQ
  have hP₁ : P₁.Monic := monic_of_injective
    (map_injective _ (algebraicConstantsSubfield p D).subtype.injective) (hP0 ▸ hP)
  rw [hPt, hQt]
  refine isCoprime_map_of_isCoprime_map _ (fun q hq => ?_) _ P₁ Q₁ hP₁ (hPX ▸ hQX ▸ H)
  exact (map_ne_zero_iff _ (eval2RingHom_constantsSubfield_injective p D t ht)).2 hq

theorem isCoprime_specializeCoeffsAt_of_no_common_root (p : ℕ) [Fact p.Prime] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (t : D.Om) (ht : t ∉ HE.algebraicConstants p D)
    (P Q : Polynomial (Polynomial D.Om)) (hP : P.Monic)
    (hcoP : ∀ n i, (P.coeff n).coeff i ∈ HE.algebraicConstants p D) (hcoQ : ∀ n i, (Q.coeff n).coeff i ∈ HE.algebraicConstants p D)
    (H : ∀ α, (bivariateTransport e1 P).eval α = 0 → (bivariateTransport e1 Q).eval α ≠ 0) :
    IsCoprime (specializeCoeffsAt t P) (specializeCoeffsAt t Q) := by
  refine isCoprime_specializeCoeffsAt_of_isCoprime p D e1 he1 t ht P Q hP hcoP hcoQ ?_
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := HE.RatFuncZModClosure p) (HE.RatFuncZModClosure p) _ _).2 fun a => ?_
  by_cases h : (bivariateTransport e1 P).eval a = 0
  · exact Or.inr (by simpa using H a h)
  · exact Or.inl (by simpa using h)

end G
end PadicSections
