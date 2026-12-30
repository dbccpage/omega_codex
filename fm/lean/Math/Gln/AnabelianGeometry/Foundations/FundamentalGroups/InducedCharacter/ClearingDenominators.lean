import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.RationalFunctions

open Polynomial

noncomputable section

namespace PadicSections
namespace G
namespace ClearDenominatorEnc
open HE ConstantEmbeddingCoefficients LevelConstantRationalFunctions

variable {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {D : Datum K} [CharP D.Om p]

theorem encPoly_clear_denominator (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (m b : ℕ) (B : Polynomial (RatFuncZModClosure p))
    (hB : ∀ n, B.coeff n ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m b))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Bp : Polynomial (Polynomial D.Om)) (d : Polynomial (ZMod p)), d ≠ 0 ∧
      (∀ n i, (Bp.coeff n).coeff i ∈ LevelConstants p l D m b) ∧
      bivariateTransport e1 Bp = C ((algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) d) ^ k) * B := by
  classical
  choose f dd hdd hf hfe using fun n => enc e1 he1 m b (B.coeff n) (hB n)
  set T := B.support with hT
  set Dp := ∏ n ∈ T, dd n with hDp
  have hDp0 : Dp ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => hdd n
  set cst := ZMod.castHom (dvd_refl p) D.Om with hcst
  let g : ℕ → Polynomial D.Om := fun n =>
    f n * ((∏ j ∈ T.erase n, dd j) * Dp ^ (k - 1)).map cst
  set Bp : Polynomial (Polynomial D.Om) := ∑ n ∈ T, monomial n (g n) with hBp
  have hcoe : ∀ n, Bp.coeff n = if n ∈ T then g n else 0 := by
    intro n
    rw [hBp, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hgc : ∀ n i, (g n).coeff i ∈ LevelConstants p l D m b := fun n =>
    coeff_mul_mem _ _ (levelConstantsSubfield (p := p) (l := l) (D := D) m b) (hf n) (cast_coeff m b _)
  refine ⟨Bp, Dp, hDp0, fun n i => ?_, ?_⟩
  · rw [hcoe]; split_ifs
    · exact hgc n i
    · exact (levelConstantsSubfield (p := p) (l := l) (D := D) m b).zero_mem
  · ext n
    rw [coeff_bivariateTransport, hcoe, coeff_C_mul]
    split_ifs with hn
    · rw [cMapE1_mul_of_coeff_mem e1 he1 _ _ (coeff_mem_constants_of_level (hf n)) (coeff_mem_constants_of_level (cast_coeff (l := l) m b _)), eval_mul,
        eval_map_castHom_eq_algebraMap D e1 he1, ← hfe n]
      simp only [map_mul, map_pow]
      have hprod : dd n * ∏ j ∈ T.erase n, dd j = Dp := Finset.mul_prod_erase T dd hn
      have hk' : k = (k - 1) + 1 := by omega
      have hpow : (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) Dp) ^ k =
          algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) (dd n) *
            algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) (∏ j ∈ T.erase n, dd j) *
            (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) Dp) ^ (k - 1) := by
        rw [← map_mul, hprod, ← pow_succ', ← hk']
      rw [hpow]
      ring
    · have h0 : B.coeff n = 0 := notMem_support_iff.1 hn
      rw [h0, mul_zero]
      have : cMapE1 p D e1 0 = 0 := by unfold cMapE1; simp
      rw [this, eval_zero]

end ClearDenominatorEnc
end G
end PadicSections

end
