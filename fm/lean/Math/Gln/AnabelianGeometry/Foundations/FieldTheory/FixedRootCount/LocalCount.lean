import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.LocalPowers

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rc1Local_of (hSE : EvalSeparableAlmostAllPlaces) (hT : RootCountTransferAtPlace) (hKR : ConstantsFormRing) :
    LocalFixedRootCount := by
  classical
  intro p l _ K _ _ D hR hOm e1 he1 t htk k0 hk0 P₀ hmon hco hsep hsep'
  have hEv := hR.2.2.1
  have hcommon : ∀ T : Finset D.Om, ∃ i0, ∀ z ∈ T, z ∈ D.R i0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨i1, h1⟩ := ih
      obtain ⟨i2, h2⟩ := hEv.2.1 z
      refine ⟨max i1 i2, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hEv.1 (le_max_right _ _) h2
      · exact hEv.1 (le_max_left _ _) (h1 y hy)
  obtain ⟨i0, hi0⟩ := hcommon (insert t (P₀.support.biUnion fun n =>
    (P₀.coeff n).support.image fun i => (P₀.coeff n).coeff i))
  have hti0 : t ∈ D.R i0 := hi0 _ (Finset.mem_insert_self _ _)
  have hc0 : ∀ n i, (P₀.coeff n).coeff i ∈ D.R i0 := by
    intro n i
    by_cases hi : i ∈ (P₀.coeff n).support
    · have hn : n ∈ P₀.support := by
        rw [mem_support_iff]; intro h; rw [h] at hi; simp at hi
      exact hi0 _ (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))
    · rw [notMem_support_iff.1 hi]; exact zero_mem _
  have hPt : ∀ n, (evalCoeffsAt P₀ t).coeff n =
      ∑ i ∈ (P₀.coeff n).support, (P₀.coeff n).coeff i * t ^ i := by
    intro n; rw [evalCoeffsAt, coeff_map, coe_evalRingHom, eval_eq_sum, Polynomial.sum_def]
  have hPtR : ∀ n, (evalCoeffsAt P₀ t).coeff n ∈ D.R i0 := fun n => by
    rw [hPt]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hc0 n i) (Subring.pow_mem _ hti0 _)
  refine ⟨i0, hPtR, ?_⟩
  choose S hSf hS using fun i => hEv.2.2.2.2 i
  obtain ⟨S0, hS0f, hS0⟩ := hSE p l K D hR _ hsep' i0 hPtR
  refine ⟨S0 ∪ ⋃ i ∈ Finset.range (i0 + 1), S i,
    hS0f.union (Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => hSf i), ?_⟩
  intro u hu hbu g x n hpart hx
  have hbu0 : HE.below u ∉ S0 := fun h => hbu (Or.inl h)
  have hgood : ∀ i ≤ i0, HE.below u ∉ S i := fun i hi h =>
    hbu (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h))
  obtain ⟨hev1, hevh, -, hevmono, -⟩ := hS i0 u hu (hgood i0 le_rfl)
  have hsepG := hS0 u hu hbu0
  obtain ⟨hFr, i, hti, hk0i, W, hW, c, hc, hvc, j, hj, hjr, hje, hjc⟩ := hpart
  have hagree : ∀ z ∈ D.R i, z ∈ D.R i0 → D.ev i u z = D.ev i0 u z := by
    intro z hz hz0
    rcases le_total i i0 with h | h
    · exact ((hS i u hu (hgood i h)).2.2.2.1 i0 h z hz).symm
    · exact hevmono i h z hz0
  have : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : CharP (HE.RatFuncZModClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have kc0 : (0 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by simp [hp0]⟩
  have kc1 : (1 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, one_pow _⟩
  have kcadd : ∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ b ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      a + b ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun a ha b hb => (hKR p _ a b ha hb).1
  have kcmul : ∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ b ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      a * b ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun a ha b hb => (hKR p _ a b ha hb).2.1
  have j1 : j 1 = 1 := by
    obtain ⟨a, ha, hja⟩ := hj.surjOn
      (show (1 : HE.Cl K) ∈ HE.kSet (K := K) p from ⟨1, le_rfl, one_pow _⟩)
    have := (hjr 1 kc1 a ha).2
    rw [one_mul, hja] at this
    simpa using this.symm
  have he1k : ∀ z ∈ k0, e1 z ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun z hz => he1.2.1 (hk0 hz)
  have hcM : ∀ (h : Polynomial D.Om) z,
      (HE.cMapE1 p D e1 h).eval z = ∑ i ∈ h.support, e1 (h.coeff i) * z ^ i := by
    intro h z; simp [HE.cMapE1, eval_finsetSum, eval_monomial]
  have hcM0 : ∀ z, (HE.cMapE1 p D e1 0).eval z = 0 := by intro z; simp [HE.cMapE1]
  let Q : Polynomial (HE.RatFuncZModClosure p) :=
    ∑ n ∈ P₀.support, monomial n ((HE.cMapE1 p D e1 (P₀.coeff n)).eval c)
  have hQc : ∀ k, Q.coeff k = (HE.cMapE1 p D e1 (P₀.coeff k)).eval c := fun k =>
    coeff_sum_support_monomial P₀ (fun h => (HE.cMapE1 p D e1 h).eval c) (hcM0 c) k
  have hFc : ∀ k, (bivariateTransport e1 P₀).coeff k = (HE.cMapE1 p D e1 (P₀.coeff k)).eval (HE.cX p) :=
    fun k => coeff_sum_support_monomial P₀ (fun h => (HE.cMapE1 p D e1 h).eval (HE.cX p)) (hcM0 _) k
  have ev0 : D.ev i0 u 0 = 0 := by
    have := (hevh 0 (zero_mem _) 0 (zero_mem _)).1
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have hGc : ∀ k, (HE.evPoly D i0 u (evalCoeffsAt P₀ t)).coeff k = D.ev i0 u ((evalCoeffsAt P₀ t).coeff k) :=
    fun k => coeff_sum_support_monomial _ (D.ev i0 u) ev0 k
  have hQ : ∀ k, Q.coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      j (Q.coeff k) = (HE.evPoly D i0 u (evalCoeffsAt P₀ t)).coeff k := by
    intro k
    rw [hQc, hcM, hGc, hPt]
    have hA := map_sum_mul_pow_of_add_mul_on_set _ j kc0 kc1 kcadd kcmul j1 hjr ((P₀.coeff k).support)
      (fun i => e1 ((P₀.coeff k).coeff i)) c (fun i => he1k _ (hco k i)) hc
    have hB := map_sum_mul_pow_of_add_mul_on_set (D.R i0 : Set D.Om) (D.ev i0 u) (zero_mem _) (one_mem _)
      (fun a ha b hb => add_mem ha hb) (fun a ha b hb => mul_mem ha hb) hev1 hevh
      ((P₀.coeff k).support) (fun i => (P₀.coeff k).coeff i) t (hc0 k) hti0
    refine ⟨hA.1, ?_⟩
    rw [hA.2, hB.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hje _ (hco k i), hjc, hagree _ (hk0i _ (hco k i)) (hc0 k i), hagree t hti hti0]
  have hP1 : P₀.coeff P₀.natDegree = 1 := hmon.coeff_natDegree
  have hPz : ∀ k, P₀.natDegree < k → P₀.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt hk
  have hFm := monic_and_natDegree_eq_of_coeff (bivariateTransport e1 P₀) P₀.natDegree (by rw [hFc, hP1, hcM, ← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero, he1.2.2.1, pow_zero, mul_one])
    (fun k hk => by rw [hFc, hPz k hk, hcM0])
  have hPtm : (evalCoeffsAt P₀ t).Monic := hmon.map _
  have hPtd : (evalCoeffsAt P₀ t).natDegree = P₀.natDegree := hmon.natDegree_map _
  have hGm := monic_and_natDegree_eq_of_coeff (HE.evPoly D i0 u (evalCoeffsAt P₀ t)) P₀.natDegree
    (by rw [hGc, ← hPtd, hPtm.coeff_natDegree, hev1])
    (fun k hk => by rw [hGc, coeff_eq_zero_of_natDegree_lt (by rw [hPtd]; exact hk), ev0])
  have hxe : ∀ z ∈ k0, x (e1 z) = e1 z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx _
      (IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩)
  have hxX : x (HE.cX p) = HE.cX p := x.commutes _
  have hxF : (bivariateTransport e1 P₀).map (x.toRingEquiv : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) = bivariateTransport e1 P₀ := by
    ext k
    rw [coeff_map, hFc, hcM, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    show x (e1 _) * x (HE.cX p) ^ i = _
    rw [hxe _ (hco k i), hxX]
  have hcW : c ∈ W := mem_valuationSubring_of_pow_char_pow_eq p W c hc
  have hXW : HE.cX p ∈ W := by
    have h1 : HE.cX p - c ∈ W := (W.valuation_le_one_iff _).1 hvc.le
    simpa using W.add_mem _ _ h1 hcW
  have hclose : ∀ k, W.valuation ((bivariateTransport e1 P₀).coeff k - Q.coeff k) < 1 := by
    intro k
    rw [hFc, hQc, hcM, hcM, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero ?_
    intro i _
    rw [← mul_sub, Valuation.map_mul]
    calc W.valuation (e1 ((P₀.coeff k).coeff i)) * W.valuation (HE.cX p ^ i - c ^ i)
          ≤ 1 * W.valuation (HE.cX p ^ i - c ^ i) := by
          gcongr; exact (W.valuation_le_one_iff _).2 (mem_valuationSubring_of_pow_char_pow_eq p W _ (he1k _ (hco k i)))
      _ < 1 := by rw [one_mul]; exact valuation_pow_sub_pow_lt_one₁₂ W _ c hXW hcW hvc i
  exact hT p (HE.RatFuncZModClosure p) (HE.Cl K) W j hj hjr (bivariateTransport e1 P₀) Q (HE.evPoly D i0 u (evalCoeffsAt P₀ t))
    hFm.1 hGm.1 hsepG (hFm.2.trans hGm.2.symm) (fun k => (hQ k).1) (fun k => (hQ k).2) hclose
    x.toRingEquiv n hW.2.1 hW.2.2 hxF
end G
end PadicSections

end
