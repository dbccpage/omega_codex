import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusDifferenceZeros.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem exists_effective_divisor_mem_riemannRochSpace (hF : IsFunField ka K) (x : K) : ∃ P : HDiv ka K, 0 ≤ P ∧ InL P x := by
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, fun V t _ => by rw [hx, map_zero]; exact zero_le⟩
  obtain ⟨D, hD⟩ := exists_principal_divisor hF hx
  refine ⟨Finsupp.mapRange (fun n => max (-n) 0) (by simp) D, ?_, fun V t ht => ?_⟩
  · rw [Finsupp.le_def]; intro V; rw [Finsupp.mapRange_apply]; simp
  · rw [hD V t ht, Finsupp.mapRange_apply,
      zpow_le_zpow_iff_right_of_lt_one₀ (lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm) ht.1]
    omega

theorem sub_pow_mem_riemannRochSpace {u v : K} {Pu Pv : HDiv ka K} (hPv : 0 ≤ Pv) (hPu : 0 ≤ Pu) (hu : InL Pu u)
    (hv : InL Pv v) (q : ℕ) : InL (Pu + q • Pv) (u - v ^ q) := by
  intro V t ht
  have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
  have hPuV : 0 ≤ Pu V := Finsupp.le_def.1 hPu V
  have hPvV : 0 ≤ Pv V := Finsupp.le_def.1 hPv V
  have hA : (Pu + q • Pv) V = Pu V + q * Pv V := by
    rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  rw [hA]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · refine le_trans (hu V t ht) ?_
    rw [zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1]
    have : (0 : ℤ) ≤ q * Pv V := mul_nonneg (Nat.cast_nonneg _) hPvV
    omega
  · rw [map_pow]
    refine le_trans (pow_le_pow_left₀ zero_le (hv V t ht) q) ?_
    rw [← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1]
    nlinarith

theorem deg_nonneg_of_effective₅ (D : HDiv ka K) (h : 0 ≤ D) : 0 ≤ D.deg :=
  Finsupp.sum_nonneg fun V _ => mul_nonneg (Finsupp.le_def.1 h V) (Nat.cast_nonneg _)

theorem exists_zeros_card_le_deg (hF : IsFunField ka K) {w : K} (hw : w ≠ 0) {A : HDiv ka K} (hA0 : 0 ≤ A)
    (hA : InL A w) : ∃ Z : Finset (HPlace ka K),
      (∀ V : HPlace ka K, V.1.valuation w < 1 → V ∈ Z) ∧ (Z.card : ℤ) ≤ A.deg := by
  classical
  obtain ⟨D, hD⟩ := exists_principal_divisor hF hw
  let Z := D.support.filter (fun V => 0 < D V)
  have hlow : ∀ V : HPlace ka K, -(A V) ≤ D V := by
    intro V
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
    have := hA V t ht
    rw [hD V t ht, zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1] at this
    exact this
  refine ⟨Z, fun V hV => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
    have hpos : 0 < D V := by
      rw [hD V t ht, ← zpow_zero (V.1.valuation t),
        zpow_lt_zpow_iff_right_of_lt_one₀ h0 ht.1] at hV
      exact hV
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩
  · let E : HDiv ka K := ∑ V ∈ Z, Finsupp.single V 1
    have hEV : ∀ V, E V = if V ∈ Z then 1 else 0 := by
      intro V
      simp only [E, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
    have hdegE : (Z.card : ℤ) ≤ E.deg := by
      have : E.deg = ∑ V ∈ Z, (V.deg : ℤ) := by
        show degHom ka K E = _
        simp only [E, map_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        show HDiv.deg (Finsupp.single V (1 : ℤ)) = _
        rw [divisor_deg_single₈, one_mul]
      rw [this, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun V _ => ?_
      exact_mod_cast (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2
    have hle : 0 ≤ D + A - E := by
      rw [Finsupp.le_def]; intro V
      rw [Finsupp.sub_apply, Finsupp.add_apply, hEV]
      have h1 := hlow V
      have h2 : 0 ≤ A V := Finsupp.le_def.1 hA0 V
      split_ifs with hV
      · have := (Finset.mem_filter.mp hV).2
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have h3 := deg_nonneg_of_effective₅ _ hle
    have h4 : (D + A - E).deg = D.deg + A.deg - E.deg := by
      have := divisor_deg_add₁₅ (D + A - E) E
      rw [sub_add_cancel, divisor_deg_add₁₅] at this
      omega
    have h5 := deg_nonpos_of_isDivOf hF hw hD
    omega

end OpenSubgroupUniqueness
end G
end PadicSections

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open B

theorem u3_zero_holds : FrobeniusDifferenceZeroBound := by
  intro p hp ka K' _ _ _ _ _ hK u v
  obtain ⟨Pu, hPu0, hPu⟩ := exists_effective_divisor_mem_riemannRochSpace hK u
  obtain ⟨Pv, hPv0, hPv⟩ := exists_effective_divisor_mem_riemannRochSpace hK v
  have hu0 := deg_nonneg_of_effective₅ Pu hPu0
  have hv0 := deg_nonneg_of_effective₅ Pv hPv0
  refine ⟨(Pu.deg + Pv.deg).toNat, fun e hw => ?_⟩
  obtain ⟨Z, hZ, hZc⟩ := exists_zeros_card_le_deg hK hw (add_nonneg hPu0 (nsmul_nonneg hPv0 _))
    (sub_pow_mem_riemannRochSpace hPv0 hPu0 hPu hPv (p ^ e))
  have hsub : {s : ValuationSubring K' | s ≠ ⊤ ∧ s.valuation (u - v ^ (p ^ e)) < 1} ⊆
      (fun V : HPlace ka K' => V.1) '' (Z : Set (HPlace ka K')) := by
    rintro s ⟨hs, hsv⟩
    exact ⟨⟨s, fun c => PolynomialEvaluationMembership.const_mem s c, hs⟩, hZ _ hsv, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  have hdeg : (Pu + (p ^ e) • Pv).deg = Pu.deg + (p ^ e : ℕ) * Pv.deg := by
    rw [divisor_deg_add₁₅, divisor_deg_nsmul₃]
  rw [hdeg] at hZc
  have hq : (0 : ℤ) ≤ ((p ^ e : ℕ) : ℤ) := Nat.cast_nonneg _
  have key : (Z.card : ℤ) ≤ (((Pu.deg + Pv.deg).toNat * (p ^ e + 1) : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast at hZc hq
    nlinarith
  exact_mod_cast key

end OpenSubgroupUniqueness
end G
end PadicSections
