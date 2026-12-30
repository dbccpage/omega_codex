import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G
namespace PlaceOverAlgebraicPoint

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval ResidueMapToConstants

variable (p : ℕ) [Fact p.Prime]

theorem aeval_mem {α : RatFuncZModClosure p} (hαk : α ∈ kF p) (q : Polynomial (ZMod p)) : aeval α q ∈ kF p := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact algebraMap_mem p a
  | add f g hf hg => rw [map_add]; exact (kF p).add_mem hf hg
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact (kF p).mul_mem (algebraMap_mem p a) ((kF p).pow_mem hαk _)

theorem aX_eq_algebraMap (q : Polynomial (ZMod p)) :
    aX p q = algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) (algebraMap _ _ q) :=
  IsScalarTower.algebraMap_apply _ _ _ q

section
variable (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
  (hα : W.valuation (cX p - α) < 1)
include hαk hα

theorem valuation_aX_sub_aeval_lt_one (q : Polynomial (ZMod p)) : W.valuation (aX p q - aeval α q) < 1 := by
  have h := valuation_sub_rW_lt_one p W hαk hα (ιW p W hαk hα q)
  rw [r_ιW] at h
  exact h

theorem valuation_aX_eq_one_of_aeval_ne_zero (q : Polynomial (ZMod p)) (hq : aeval α q ≠ 0) : W.valuation (aX p q) = 1 := by
  have hmem := aX_mem_of_cX_mem p W (cX_mem_valuationSubring p W hαk hα) q
  refine le_antisymm ((W.valuation_le_one_iff _).mpr hmem) ?_
  by_contra hlt
  push Not at hlt
  exact hq (residue_unique p W (aeval_mem p hαk q) (kF p).zero_mem (valuation_aX_sub_aeval_lt_one p W hαk hα q)
    (by rw [sub_zero]; exact hlt))

theorem comap_iff (f : RatFunc (ZMod p)) :
    f ∈ W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ↔ aeval α f.denom ≠ 0 := by
  have hf : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f = aX p f.num / aX p f.denom := by
    rw [aX_eq_algebraMap, aX_eq_algebraMap, ← map_div₀, RatFunc.num_div_denom]
  show algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f ∈ W ↔ _
  constructor
  · intro hW h0
    obtain ⟨u, w, huw⟩ := RatFunc.isCoprime_num_denom f
    have hnum : aeval α f.num ≠ 0 := by
      intro hn
      have := congrArg (aeval α) huw
      simp only [map_add, map_mul, hn, h0, mul_zero, add_zero, map_one] at this
      exact zero_ne_one this
    have h1 := valuation_aX_eq_one_of_aeval_ne_zero p W hαk hα f.num hnum
    have h2 : W.valuation (aX p f.denom) < 1 := by
      have := valuation_aX_sub_aeval_lt_one p W hαk hα f.denom
      rwa [h0, sub_zero] at this
    have hden0 : aX p f.denom ≠ 0 := by
      rw [aX_eq_algebraMap]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero f))
    have h3 : aX p f.num = algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f * aX p f.denom := by
      rw [hf, div_mul_cancel₀ _ hden0]
    have h4 := (W.valuation_le_one_iff _).mpr hW
    rw [h3, map_mul] at h1
    have : W.valuation (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f) * W.valuation (aX p f.denom) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h4) h2
    rw [h1] at this
    exact lt_irrefl _ this
  · intro h0
    rw [hf]
    apply W.mem_of_valuation_le_one
    rw [map_div₀, valuation_aX_eq_one_of_aeval_ne_zero p W hαk hα _ h0, div_one]
    exact (W.valuation_le_one_iff _).mpr (aX_mem_of_cX_mem p W (cX_mem_valuationSubring p W hαk hα) _)

end

theorem exists_alpha (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∈ W)
    (hv : W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ≠ ⊤) :
    ∃ α ∈ kF p, W.valuation (cX p - α) < 1 := by
  classical
  by_contra h
  push Not at h
  apply hv
  have hq1 : ∀ q : Polynomial (ZMod p), q ≠ 0 → W.valuation (aX p q) = 1 := by
    intro q hq
    set Q := q.map (algebraMap (ZMod p) (RatFuncZModClosure p))
    have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero hq
    have hsp := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q)))
    have hval : aX p q = Q.eval (cX p) := by
      rw [aX_eq_aeval_cX, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hval, ← hsp, eval_mul, eval_C, Polynomial.eval_multiset_prod, map_mul,
      map_multiset_prod]
    simp only [Multiset.map_map]
    have hlead : Q.leadingCoeff ∈ kF p := by
      rw [Polynomial.leadingCoeff_map]; exact algebraMap_mem p _
    rw [valuation_eq_one_of_mem_kF p W hlead (Polynomial.leadingCoeff_ne_zero.mpr hQ0), one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    have hβk : β ∈ kF p := by
      have hr := (Polynomial.mem_roots hQ0).mp hβ
      exact FrobeniusPeriodicSubfield.mem_of_root p hQ0 (fun n => by
        rw [Polynomial.coeff_map]; exact algebraMap_mem p _) hr
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    exact le_antisymm ((W.valuation_le_one_iff _).mpr (W.sub_mem hX (mem_valuationSubring_of_mem_kF p W hβk))) (h β hβk)
  ext f
  simp only [ValuationSubring.mem_top, iff_true]
  show algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f ∈ W
  have hf : algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f = aX p f.num / aX p f.denom := by
    rw [aX_eq_algebraMap, aX_eq_algebraMap, ← map_div₀, RatFunc.num_div_denom]
  rw [hf]
  apply W.mem_of_valuation_le_one
  rw [map_div₀, hq1 _ (RatFunc.denom_ne_zero f), div_one]
  exact (W.valuation_le_one_iff _).mpr (aX_mem_of_cX_mem p W hX _)

end PlaceOverAlgebraicPoint
end G
end PadicSections
