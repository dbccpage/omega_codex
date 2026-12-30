import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevPoleDivisor
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem const_lt (V : HPlace k F) (c : k) (h : V.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h2 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le h h1
  rw [h2] at h3; exact lt_irrefl _ h3

theorem pole_eq (V : HPlace k F) {t : F} (ht : t ∉ V.1) (c : k) :
    V.1.valuation (t - algebraMap k F c) = V.1.valuation t := by
  have h1 : 1 < V.1.valuation t := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ht
  have h2 : V.1.valuation (algebraMap k F c) < V.1.valuation t :=
    lt_of_le_of_lt ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) h1
  rw [Valuation.map_sub_swap]
  exact Valuation.map_sub_eq_of_lt_right _ h2

theorem neg_part [IsAlgClosed k] (hF : IsFunField k F) {t : F} (c : k) {D0 D : HDiv k F}
    (h0 : IsDivOf k F t D0) (h : IsDivOf k F (t - algebraMap k F c) D) (V : HPlace k F) :
    max (-D V) 0 = max (-D0 V) 0 := by
  by_cases ht : t ∈ V.1
  · have a0 := (fontaineMazurCompatibleSystem₂_mem_iff hF h0 V).1 ht
    have a1 := (fontaineMazurCompatibleSystem₂_mem_iff hF h V).1 (V.1.sub_mem ht (V.2.1 c))
    rw [max_eq_right (by omega), max_eq_right (by omega)]
  · obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
    have e := pole_eq V ht c
    rw [h V u hu, h0 V u hu] at e
    have hu0 : 0 < V.1.valuation u := zero_lt_iff.2 (Voc_unif_ne_zero V hu)
    have hu1 : V.1.valuation u ≠ 1 := ne_of_lt hu.1
    have := zpow_right_injective₀ hu0 hu1 e
    rw [this]


theorem zero_le [IsAlgClosed k] (hF : IsFunField k F) {t : F} (ht : t ∉ Set.range (algebraMap k F)) :
    ∃ M : ℕ, ∀ c : k, {V : HPlace k F | V.1.valuation (t - algebraMap k F c) < 1}.ncard ≤ M := by
  classical
  have ht0 : t ≠ 0 := fun h => ht ⟨0, by simp [h]⟩
  obtain ⟨D0, h0, -⟩ := F0Help_div k F inferInstance hF t ht0
  refine ⟨(∑ V ∈ D0.support, max (-D0 V) 0).toNat, fun c => ?_⟩
  have hf : t - algebraMap k F c ≠ 0 := fun h => ht ⟨c, (sub_eq_zero.1 h).symm⟩
  obtain ⟨D, hD, hd1⟩ := F0Help_div k F inferInstance hF _ hf
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hdeg : HDiv.deg D = 0 := hDP k F hF D ⟨_, hf, hD⟩
  have hsum : ∑ V ∈ D.support, D V = 0 := by
    rw [← hdeg]; unfold HDiv.deg; rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [hd1 V hV]; simp
  have hZ : {V : HPlace k F | V.1.valuation (t - algebraMap k F c) < 1} ⊆
      ↑(D.support.filter (fun V => 1 ≤ D V)) := fun V hV => by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finsupp.mem_support_iff]
    have := (fontaineMazurCompatibleSystem₂_lt_iff hF hD V).1 hV
    exact ⟨by omega, this⟩
  have hc1 := Set.ncard_le_ncard hZ (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc1
  have s1 : ((D.support.filter (fun V => 1 ≤ D V)).card : ℤ) ≤
      ∑ V ∈ D.support.filter (fun V => 1 ≤ D V), D V := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun V hV => by rw [Finset.mem_filter] at hV; push_cast; exact hV.2
  have s2 : ∑ V ∈ D.support.filter (fun V => 1 ≤ D V), D V ≤ ∑ V ∈ D.support, max (D V) 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun V _ => by split_ifs <;> omega
  have s3 : ∑ V ∈ D.support, max (D V) 0 = ∑ V ∈ D.support, max (-D V) 0 := by
    have e : ∑ V ∈ D.support, (max (D V) 0 - max (-D V) 0) = 0 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun V _ => by omega
    rw [Finset.sum_sub_distrib] at e; linarith
  have s4 : ∑ V ∈ D.support, max (-D V) 0 = ∑ V ∈ D0.support, max (-D0 V) 0 := by
    rw [Finset.sum_congr rfl (fun V _ => neg_part hF c h0 hD V)]
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := D0.support)) (fun V _ hn => by
          rw [← neg_part hF c h0 hD V, Finsupp.notMem_support_iff.1 hn]; simp)]
    exact (Finset.sum_subset (Finset.subset_union_right (s₁ := D.support)) (fun V _ hn => by
          rw [Finsupp.notMem_support_iff.1 hn]; simp)).symm
  omega

end ChebotarevPoleDivisor
end G
end PadicSections
