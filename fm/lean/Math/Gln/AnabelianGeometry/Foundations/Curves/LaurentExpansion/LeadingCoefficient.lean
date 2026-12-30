import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.PolynomialValuation

namespace PadicSections.G.LaurentExpansionInduction

open Polynomial PadicSections.G.UniformizerValuationBounds

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : PadicSections.B.HPlace Ω F)

theorem low {y z : F} (hy : y ∈ V.1) (hz : V.1.valuation z ≤ 1) (hz0 : z ≠ 0) {n : ℕ}
    {p : ℕ → Polynomial Ω} (hex : ∃ i ≤ n, p i ≠ 0)
    (hsum : ∑ i ∈ Finset.range (n + 1), aeval y (p i) * z ^ i = 0) :
    ∃ q : Polynomial Ω, q ≠ 0 ∧ V.1.valuation (aeval y q) ≤ V.1.valuation z := by
  classical
  have hex' : ∃ i, p i ≠ 0 := let ⟨i, _, hi⟩ := hex; ⟨i, hi⟩
  have hi0 : p (Nat.find hex') ≠ 0 := Nat.find_spec hex'
  have hlt : ∀ j < Nat.find hex', p j = 0 := fun j hj => not_not.1 (Nat.find_min hex' hj)
  have hi0n : Nat.find hex' ≤ n := by
    obtain ⟨i, hin, hi⟩ := hex
    exact (Nat.find_min' hex' hi).trans hin
  set i0 := Nat.find hex'
  have hmem : i0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hrest : V.1.valuation (∑ j ∈ (Finset.range (n + 1)).erase i0, aeval y (p j) * z ^ j) ≤
      V.1.valuation z ^ (i0 + 1) := by
    refine Valuation.map_sum_le _ fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hj' | hj'
    · rw [hlt j hj', map_zero, zero_mul, map_zero]; exact zero_le
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * V.1.valuation z ^ (i0 + 1) :=
            mul_le_mul' (valuation_aeval_le_one₃ V hy _) (pow_le_pow_right_of_le_one' hz hj')
        _ = _ := one_mul _
  have heq : aeval y (p i0) * z ^ i0 = -∑ j ∈ (Finset.range (n + 1)).erase i0, aeval y (p j) * z ^ j :=
    eq_neg_of_add_eq_zero_left hsum
  refine ⟨p i0, hi0, ?_⟩
  have h2 : V.1.valuation (aeval y (p i0)) * V.1.valuation z ^ i0 ≤
      V.1.valuation z * V.1.valuation z ^ i0 := by
    rw [← map_pow, ← map_mul, heq, Valuation.map_neg, map_pow, ← pow_succ']
    exact hrest
  have hp : 0 < V.1.valuation z ^ i0 :=
    pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0)) _
  exact (mul_le_mul_iff_left₀ hp).1 h2

theorem arch (h : PadicSections.B.IsFunField Ω F) {t : F} (ht : PadicSections.B.IsUnif V t) {f : F} (hf : f ≠ 0) :
    ∃ n : ℕ, V.1.valuation t ^ n ≤ V.1.valuation f := by
  by_cases hf1 : V.1.valuation f ≤ 1
  swap
  · exact ⟨0, by rw [pow_zero]; exact (not_le.1 hf1).le⟩
  obtain ⟨n, p, hex, hsum⟩ := PadicSections.G.CurveTranscendenceDegree.dep h (PadicSections.G.CurveTranscendenceDegree.transc h (uniformizer_notMem_range_algebraMap V ht)) f
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 ht.1.le
  obtain ⟨q, hq, hv⟩ := low V htV hf1 hf hex hsum
  obtain ⟨m, hm⟩ := exists_valuation_aeval_eq_pow₂ V ht hq
  exact ⟨m, hm ▸ hv⟩

theorem root_small (hΩ : IsAlgClosed Ω) {u : F} (hu : u ∈ V.1) :
    ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree = n → p ≠ 0 → V.1.valuation (aeval u p) < 1 →
      ∃ a : Ω, V.1.valuation (u - algebraMap Ω F a) < 1 := by
  intro n
  induction n with
  | zero =>
    intro p hd hp hv
    rw [natDegree_eq_zero] at hd
    obtain ⟨c, rfl⟩ := hd
    have hc : c ≠ 0 := by rintro rfl; exact hp (map_zero C)
    rw [aeval_C, vc V hc] at hv
    exact absurd hv (lt_irrefl _)
  | succ n ih =>
    intro p hd hp hv
    have hdeg : p.degree ≠ 0 := by
      intro h0; have := natDegree_eq_zero_iff_degree_le_zero.2 h0.le; omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
    have hpq : (X - C a) * (p /ₘ (X - C a)) = p := mul_divByMonic_eq_iff_isRoot.2 ha
    have hqd : (p /ₘ (X - C a)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C, hd]; rfl
    have hq0 : p /ₘ (X - C a) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpq; exact hp hpq.symm
    have hv2 : V.1.valuation (u - algebraMap Ω F a) * V.1.valuation (aeval u (p /ₘ (X - C a))) < 1 := by
      rw [← map_mul]; rw [← hpq, map_mul, map_sub, aeval_X, aeval_C] at hv; exact hv
    by_cases h1 : V.1.valuation (u - algebraMap Ω F a) < 1
    · exact ⟨a, h1⟩
    · have hle : V.1.valuation (u - algebraMap Ω F a) ≤ 1 :=
        (V.1.valuation_le_one_iff _).2 (V.1.sub_mem hu (V.2.1 a))
      have h1' : V.1.valuation (u - algebraMap Ω F a) = 1 := le_antisymm hle (not_lt.1 h1)
      rw [h1', one_mul] at hv2
      exact ih _ hqd hq0 hv2

theorem resid (h : PadicSections.B.IsFunField Ω F) (hΩ : IsAlgClosed Ω) {t : F} (ht : PadicSections.B.IsUnif V t)
    {u : F} (hu : u ∈ V.1) : ∃ a : Ω, V.1.valuation (u - algebraMap Ω F a) < 1 := by
  by_cases hc : u ∈ Set.range (algebraMap Ω F)
  · obtain ⟨a, rfl⟩ := hc
    exact ⟨a, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  obtain ⟨n, p, hex, hsum⟩ := PadicSections.G.CurveTranscendenceDegree.dep h (PadicSections.G.CurveTranscendenceDegree.transc h hc) t
  obtain ⟨q, hq, hv⟩ := low V hu ht.1.le (unif_ne V ht) hex hsum
  exact root_small V hΩ hu _ q rfl hq (lt_of_le_of_lt hv ht.1)

theorem step {t : F} (ht : PadicSections.B.IsUnif V t)
    (hres : ∀ u ∈ V.1, ∃ a : Ω, V.1.valuation (u - algebraMap Ω F a) < 1)
    {g : F} {k : ℤ} (hg : V.1.valuation g ≤ V.1.valuation t ^ k) :
    ∃ c : Ω, V.1.valuation (g - algebraMap Ω F c * t ^ k) ≤ V.1.valuation t ^ (k + 1) := by
  have ht0 := unif_ne V ht
  have hvt0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  have hu : g * t ^ (-k) ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀, zpow_neg]
    calc _ ≤ V.1.valuation t ^ k * (V.1.valuation t ^ k)⁻¹ := mul_le_mul' hg le_rfl
      _ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ hvt0)
  obtain ⟨c, hc⟩ := hres _ hu
  refine ⟨c, ?_⟩
  have e : g - algebraMap Ω F c * t ^ k = (g * t ^ (-k) - algebraMap Ω F c) * t ^ k := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  rw [e, map_mul, map_zpow₀, zpow_add_one₀ hvt0, mul_comm (V.1.valuation t ^ k)]
  exact mul_le_mul' (ht.2 _ hc) le_rfl

end PadicSections.G.LaurentExpansionInduction
