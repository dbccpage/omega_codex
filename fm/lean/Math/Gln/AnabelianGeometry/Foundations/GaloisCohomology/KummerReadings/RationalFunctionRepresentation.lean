import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.StableField
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.TranscendentalOverConstants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConstantFieldChange

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

def constantsEmbeddingHom [CharP D.Om p] (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) :
    PartnerConstantSubfield.levelConstantsCharP (p := p) l D (CharP.cast_eq_zero D.Om p) m b →+* RatFuncZModClosure p where
  toFun z := e1 z
  map_one' := hE.2.2.1
  map_mul' a c := (hE.2.2.2 _ a.2.2 _ c.2.2).2
  map_zero' := by
    have h0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
    have h := (hE.2.2.2 0 h0 0 h0).1
    rw [add_zero] at h
    simpa using h
  map_add' a c := (hE.2.2.2 _ a.2.2 _ c.2.2).1

theorem exists_div_eq_of_mem_constantsRatFuncField [CharP D.Om p] (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (y : RatFuncZModClosure p)
    (hy : y ∈ constantsRatFuncField p l D e1 m b) :
    ∃ P Q : Polynomial (PartnerConstantSubfield.levelConstantsCharP (p := p) l D (CharP.cast_eq_zero D.Om p) m b),
      (Q.map (constantsEmbeddingHom p l D e1 hE m b)).eval (cX p) ≠ 0 ∧
      y = (P.map (constantsEmbeddingHom p l D e1 hE m b)).eval (cX p) /
        (Q.map (constantsEmbeddingHom p l D e1 hE m b)).eval (cX p) := by
  set F := PartnerConstantSubfield.levelConstantsCharP (p := p) l D (CharP.cast_eq_zero D.Om p) m b
  set E1 := constantsEmbeddingHom p l D e1 hE m b
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨Polynomial.C ⟨c, hc⟩, 1, by simp, by simp [E1, constantsEmbeddingHom]⟩
  | algebraMap k =>
    induction k using RatFunc.induction_on with
    | f f q hq =>
      have : CharP F p := RingHom.charP F.subtype Subtype.val_injective p
      let ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
      let h : Polynomial (ZMod p) →+* RatFuncZModClosure p :=
        (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
      have hh0 : h = Polynomial.eval₂RingHom (E1.comp ι) (cX p) :=
        Polynomial.ringHom_ext' (RingHom.ext_zmod _ _) (by
          simp only [h, RingHom.comp_apply, RatFunc.algebraMap_X, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_X]
          rfl)
      have hh : ∀ f, h f = ((f.map ι).map E1).eval (cX p) := by
        intro f
        rw [hh0, Polynomial.map_map, Polynomial.eval_map]
        rfl
      have hq0 : h q ≠ 0 := by
        simp only [h, RingHom.comp_apply]
        rw [map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective]
        exact fun h0 => hq (RatFunc.algebraMap_injective (ZMod p) (h0.trans (map_zero _).symm))
      refine ⟨f.map ι, q.map ι, by rw [← hh]; exact hq0, ?_⟩
      rw [← hh, ← hh, map_div₀]
      rfl
  | add x y _ _ hx hy =>
    obtain ⟨P1, Q1, h1, rfl⟩ := hx
    obtain ⟨P2, Q2, h2, rfl⟩ := hy
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul]
    field_simp
  | inv x _ hx =>
    obtain ⟨P, Q, h, rfl⟩ := hx
    by_cases hP : (P.map E1).eval (cX p) = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P1, Q1, h1, rfl⟩ := hx
    obtain ⟨P2, Q2, h2, rfl⟩ := hy
    refine ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], ?_⟩
    simp only [Polynomial.map_mul, Polynomial.eval_mul]
    rw [div_mul_div_comm]

theorem coeff_map_constantEmbedding (e1 : D.Om → RatFuncZModClosure p) (he0 : e1 0 = 0) (R : Polynomial D.Om) (n : ℕ) :
    (cMapE1 p D e1 R).coeff n = e1 (R.coeff n) := by
  classical
  unfold cMapE1
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, he0]

theorem exists_eval_div_eval_eq_of_levelConstants [CharP D.Om p] (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (t : D.Om)
    (ht : t ∉ algebraicConstants p D) (y : RatFuncZModClosure p) (hy : y ∈ constantsRatFuncField p l D e1 m b) (hy0 : y ≠ 0) :
    ∃ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m b ∧ Q.coeff n ∈ LevelConstants p l D m b) ∧
      P.eval t ≠ 0 ∧ Q.eval t ≠ 0 ∧
      (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) = y := by
  obtain ⟨P, Q, hQ, rfl⟩ := exists_div_eq_of_mem_constantsRatFuncField p l D e1 hE m b y hy
  have he0 : e1 0 = 0 := (constantsEmbeddingHom p l D e1 hE m b).map_zero
  let F := PartnerConstantSubfield.levelConstantsCharP (p := p) l D (CharP.cast_eq_zero D.Om p) m b
  let E1 := constantsEmbeddingHom p l D e1 hE m b
  have hm : ∀ R : Polynomial F, cMapE1 p D e1 (R.map F.subtype) = R.map E1 := by
    intro R; ext n
    rw [coeff_map_constantEmbedding p D e1 he0, Polynomial.coeff_map, Polynomial.coeff_map]
    rfl
  have hP : (P.map E1).eval (cX p) ≠ 0 := by
    intro h0; apply hy0; rw [h0, zero_div]
  have hne : ∀ R : Polynomial F, (R.map E1).eval (cX p) ≠ 0 → (R.map F.subtype).eval t ≠ 0 := by
    intro R hR
    apply eval_ne_zero_of_notMem_algebraicConstants₂ p D _ _ _ t ht
    · intro h0
      apply hR
      have : R = 0 := (Polynomial.map_eq_zero_iff F.subtype_injective).1 h0
      rw [this, Polynomial.map_zero, Polynomial.eval_zero]
    · intro i; rw [Polynomial.coeff_map]; exact (R.coeff i).2.2
  refine ⟨P.map F.subtype, Q.map F.subtype, fun n => ?_, hne P hP, hne Q hQ, ?_⟩
  · rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact ⟨(P.coeff n).2, (Q.coeff n).2⟩
  · rw [hm, hm]

end G
end PadicSections
