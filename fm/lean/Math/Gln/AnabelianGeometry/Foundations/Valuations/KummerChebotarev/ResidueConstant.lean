import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.Statements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

private theorem valuation_eq_one_of_mem_of_inv_mem₁₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ A) (h2 : x⁻¹ ∈ A) : A.valuation x = 1 := by
  rw [← A.valuation_le_one_iff] at h1 h2
  rw [map_inv₀] at h2
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

private theorem valuation_root_le_one_of_leadingCoeff {K : Type} [Field K] (A : ValuationSubring K) (q : K[X])
    (hc : ∀ i, A.valuation (q.coeff i) ≤ 1) (hl : A.valuation q.leadingCoeff = 1) (y : K)
    (hy : q.eval y = 0) : A.valuation y ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hy0 : A.valuation y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlt)
  have hpos : 0 < A.valuation y ^ q.natDegree := pow_pos (zero_lt_iff.mpr hy0) _
  have hlead : A.valuation ((C q.leadingCoeff * X ^ q.natDegree).eval y) =
      A.valuation y ^ q.natDegree := by
    rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, hl, one_mul, map_pow]
  have hrest : A.valuation (q.eraseLead.eval y) < A.valuation y ^ q.natDegree := by
    rcases q.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · rw [eval_eq_sum_range' h]
      refine Valuation.map_sum_lt _ hpos.ne' fun i hi => ?_
      have hi' : i < q.natDegree := Finset.mem_range.mp hi
      rw [map_mul, map_pow, eraseLead_coeff_of_ne _ hi'.ne]
      calc A.valuation (q.coeff i) * A.valuation y ^ i ≤ 1 * A.valuation y ^ i :=
            by gcongr; exact hc i
        _ = A.valuation y ^ i := one_mul _
        _ < A.valuation y ^ q.natDegree := pow_lt_pow_right₀ hlt hi'
    · rw [h, eval_zero, map_zero]; exact hpos
  have hsum := q.eraseLead_add_C_mul_X_pow
  have : A.valuation (q.eval y) = A.valuation y ^ q.natDegree := by
    conv_lhs => rw [← hsum]
    rw [eval_add, Valuation.map_add_eq_of_lt_right _ (hlead ▸ hrest), hlead]
  rw [hy, map_zero] at this
  exact hpos.ne' this.symm

private theorem trdeg_closure_ratFunc_le_one (p : ℕ) [Fact p.Prime] :
    Algebra.trdeg (ZMod p) (HE.Cl (RatFunc (ZMod p))) ≤ 1 := by
  have : FaithfulSMul (ZMod p) (RatFunc (ZMod p)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (ZMod p) (RatFunc (ZMod p))).injective
  have : FaithfulSMul (ZMod p)[X] (RatFunc (ZMod p)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : FaithfulSMul (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective
  have : Algebra.IsAlgebraic (ZMod p)[X] (RatFunc (ZMod p)) :=
    IsLocalization.isAlgebraic (RatFunc (ZMod p)) (nonZeroDivisors (ZMod p)[X])
  have e1 := trdeg_add_eq (ZMod p) (ZMod p)[X] (A := RatFunc (ZMod p))
  have e2 := trdeg_add_eq (ZMod p) (RatFunc (ZMod p)) (A := HE.Cl (RatFunc (ZMod p)))
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at e1
  rw [trdeg_eq_zero (R := RatFunc (ZMod p)) (A := HE.Cl (RatFunc (ZMod p))), add_zero, ← e1] at e2
  rw [← e2]

private theorem algebraMap_zmod_mem_valuationSubring (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (a : ZMod p) : algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p))) a ∈ W := by
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact natCast_mem W.toSubring _

private theorem aeval_zmod_mem_valuationSubring (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    {x : HE.Cl (RatFunc (ZMod p))} (hx : x ∈ W) (f : (ZMod p)[X]) : aeval x f ∈ W := by
  rw [aeval_eq_sum_range]
  refine W.toSubring.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact W.toSubring.mul_mem (algebraMap_zmod_mem_valuationSubring p W _) (W.toSubring.pow_mem hx _)

private theorem mem_kSet_of_aeval_eq_zero (p : ℕ) [Fact p.Prime] (g : (ZMod p)[X]) (hg : g ≠ 0)
    (a : HE.Cl (RatFunc (ZMod p))) (ha : aeval a g = 0) : a ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have hint : IsIntegral (ZMod p) a := (show IsAlgebraic (ZMod p) a from ⟨g, hg, ha⟩).isIntegral
  have : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {a}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin (ZMod p) {a}) := Module.finite_of_finite (ZMod p)
  let : Fintype (IntermediateField.adjoin (ZMod p) {a}) := Fintype.ofFinite _
  have : CharP (IntermediateField.adjoin (ZMod p) {a}) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin (ZMod p) {a}) p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card
    (⟨a, IntermediateField.mem_adjoin_simple_self _ a⟩ : IntermediateField.adjoin (ZMod p) {a})
  rw [hn] at h
  exact congrArg Subtype.val h

theorem unit_residue_eq_constant_holds : UnitCongruentToConstant := by
  intro p _ W hW x hx
  have hxW : x ∈ W := (W.valuation_le_one_iff x).mp hx.le
  obtain ⟨g, hg0, hgv⟩ : ∃ g : (ZMod p)[X], g ≠ 0 ∧ W.valuation (aeval x g) < 1 := by
    by_contra H
    push Not at H
    have H1 : ∀ g : (ZMod p)[X], g ≠ 0 → W.valuation (aeval x g) = 1 := fun g hg =>
      le_antisymm ((W.valuation_le_one_iff _).mpr (aeval_zmod_mem_valuationSubring p W hxW g)) (H g hg)
    have htr : Transcendental (ZMod p) x := by
      rintro ⟨g, hg, hgx⟩
      have := H1 g hg
      rw [hgx, map_zero] at this
      exact zero_ne_one this
    have hE : ∀ e ∈ IntermediateField.adjoin (ZMod p) {x}, e ≠ 0 → W.valuation e = 1 := by
      intro e he he0
      obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (ZMod p) e).mp he
      have hs : s ≠ 0 := by rintro rfl; simp at he0
      have hr : r ≠ 0 := by rintro rfl; simp at he0
      rw [map_div₀, H1 r hr, H1 s hs, div_one]
    have hind : AlgebraicIndependent (ZMod p) ![x] := algebraicIndependent_iff_transcendental.mpr htr
    have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using trdeg_closure_ratFunc_le_one p)
    have halg := hb.isAlgebraic_field
    have hrange : Set.range ![x] = {x} := by simp
    apply hW
    refine eq_top_iff.mpr fun y _ => ?_
    rw [← W.valuation_le_one_iff]
    obtain ⟨q, hq0, hqy⟩ := halg.isAlgebraic y
    have hc : ∀ i, W.valuation ((q.map (algebraMap _ (HE.Cl (RatFunc (ZMod p))))).coeff i) ≤ 1 ∧
        (q.coeff i ≠ 0 → W.valuation ((q.map (algebraMap _ (HE.Cl (RatFunc (ZMod p))))).coeff i) = 1) := by
      intro i
      rw [coeff_map, IntermediateField.algebraMap_apply]
      have hm : ((q.coeff i : IntermediateField.adjoin (ZMod p) (Set.range ![x])) :
          HE.Cl (RatFunc (ZMod p))) ∈ IntermediateField.adjoin (ZMod p) {x} := by
        rw [← hrange]; exact (q.coeff i).2
      by_cases h0 : q.coeff i = 0
      · rw [h0]; simp
      · have h1 := hE _ hm (by exact_mod_cast h0)
        exact ⟨h1.le, fun _ => h1⟩
    refine valuation_root_le_one_of_leadingCoeff W _ (fun i => (hc i).1) ?_ y ?_
    · rw [leadingCoeff, natDegree_map]
      exact (hc _).2 (leadingCoeff_ne_zero.mpr hq0)
    · rw [eval_map_algebraMap]; exact hqy
  set G := g.map (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))) with hG
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective).mpr hg0
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G) IsAlgClosed.card_roots_eq_natDegree
  have hev : aeval x g = G.leadingCoeff * (G.roots.map fun a => x - a).prod := by
    rw [← eval_map_algebraMap, ← hG]
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp
  have hlc : W.valuation G.leadingCoeff = 1 := by
    rw [hG, leadingCoeff_map]
    have hl0 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    refine valuation_eq_one_of_mem_of_inv_mem₁₅ W ?_ (algebraMap_zmod_mem_valuationSubring p W _) ?_
    · exact (_root_.map_ne_zero _).mpr hl0
    · rw [← map_inv₀]; exact algebraMap_zmod_mem_valuationSubring p W _
  rw [hev, map_mul, hlc, one_mul, map_multiset_prod, Multiset.map_map] at hgv
  by_contra hno
  push Not at hno
  apply (not_le.mpr hgv)
  refine Multiset.one_le_prod_of_one_le fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  refine hno a ?_
  refine mem_kSet_of_aeval_eq_zero p g hg0 a ?_
  rw [mem_roots hG0, IsRoot.def, hG, eval_map_algebraMap] at ha
  exact ha

end G
end PadicSections
