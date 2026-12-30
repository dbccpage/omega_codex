import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMemberStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DifferentialNonzero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

namespace PadicSections
namespace G
namespace PencilLocalOrders

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem loc (V : HPlace k F) (t : F) (ht : IsUnif V t) {h f : F} {H R : HDiv k F} (c : k)
    (hf : f = h - algebraMap k F c) (hH : IsDivOf k F h H) (hR : IsDivOf k F f R) :
    (H V < 0 → R V = H V) ∧ (0 ≤ H V → 0 ≤ R V) ∧
      (0 ≤ H V → ¬ V.1.valuation f < 1 → R V = 0) := by
  have t0 := Voc_unif_ne_zero V ht
  have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn hnot => ?_⟩
  · have h1 : 1 < V.1.valuation h := by
      rw [hH V t ht]
      have := (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1 (a := H V) (b := 0)).not.2 (by omega)
      rw [zpow_zero, not_le] at this
      exact this
    have e : V.1.valuation f = V.1.valuation h := by
      rw [hf]; exact Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hc h1)
    rw [hR V t ht, hH V t ht] at e
    exact le_antisymm ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 e.ge) ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 e.le)
  · have h1 : V.1.valuation h ≤ 1 := by
      rw [hH V t ht, ← zpow_zero (V.1.valuation t)]
      exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).2 hn
    have h2 : V.1.valuation f ≤ 1 := by
      rw [hf]; exact (Valuation.map_sub _ _ _).trans (max_le h1 hc)
    rw [hR V t ht, ← zpow_zero (V.1.valuation t)] at h2
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h2
  · have h1 : V.1.valuation h ≤ 1 := by
      rw [hH V t ht, ← zpow_zero (V.1.valuation t)]
      exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).2 hn
    have h2 : V.1.valuation f ≤ 1 := by
      rw [hf]; exact (Valuation.map_sub _ _ _).trans (max_le h1 hc)
    have h3 : V.1.valuation f = 1 := le_antisymm h2 (not_lt.1 hnot)
    rw [hR V t ht, ← zpow_zero (V.1.valuation t)] at h3
    exact le_antisymm ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h3.ge) ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h3.le)

end PencilLocalOrders

open B V

theorem pencil_general_member_reduced_holds (p : ℕ) : PencilGeneralMemberReduced p := by
  intro k F _ _ _ hW G s₀ s₁ E₀ E₁ hs₀ hs₁ h0 h1 hE₀ hE₁ hcop hPex Z
  obtain ⟨P, hP⟩ := hPex
  obtain ⟨hac, -, -, -, hF⟩ := hW
  obtain ⟨-, hunif, hdiv, -⟩ := CBaseT_base k F hF
  classical
  have eff0 : ∀ V, 0 ≤ (E₀ + G) V := fun V => by
    have := (inL_iff_neg_le_divisor hunif hE₀).1 (K.inL_of_mem_LSp hs₀) V
    rw [Finsupp.add_apply]; omega
  have eff1 : ∀ V, 0 ≤ (E₁ + G) V := fun V => by
    have := (inL_iff_neg_le_divisor hunif hE₁).1 (K.inL_of_mem_LSp hs₁) V
    rw [Finsupp.add_apply]; omega
  have hH : IsDivOf k F (s₀ / s₁) (E₀ - E₁) := fun V t ht => by
    rw [map_div₀, hE₀ V t ht, hE₁ V t ht, Finsupp.sub_apply, zpow_sub₀ (Voc_unif_ne_zero V ht)]
  have hHV : ∀ V, (E₀ - E₁) V = (E₀ + G) V - (E₁ + G) V := fun V => by
    simp only [Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hHP : (E₀ - E₁) P = -1 := by
    rw [hHV, hP]; rcases hcop P with e | e
    · rw [e]; norm_num
    · omega
  have hdh := kaehlerDifferential_ne_zero_of_simple_pole hF hH hHP
  obtain ⟨T0, hT0⟩ := exists_finset_divisor_sub_const_le_one hF (s₀ / s₁) hdh
  let S : Finset (HPlace k F) := T0 ∪ Z
  let T : Finset k :=
    (S.biUnion fun V => (subsingleton_valuation_sub_const_lt_one V (s₀ / s₁)).finite.toFinset).image Neg.neg
  refine ⟨T, fun c hcT => ?_⟩
  have hgood : ∀ V ∈ S, ¬ V.1.valuation (s₀ / s₁ - algebraMap k F (-c)) < 1 := by
    intro V hV hlt
    apply hcT
    refine Finset.mem_image.2 ⟨-c, Finset.mem_biUnion.2 ⟨V, hV, ?_⟩, neg_neg c⟩
    rw [Set.Finite.mem_toFinset]; exact hlt
  have hf0 : s₀ / s₁ - algebraMap k F (-c) ≠ 0 := by
    intro e
    obtain ⟨t, ht⟩ := hunif P
    have e2 : s₀ / s₁ = algebraMap k F (-c) := sub_eq_zero.1 e
    have hc : P.1.valuation (s₀ / s₁) ≤ 1 := by
      rw [e2]; exact (P.1.valuation_le_one_iff _).2 (P.2.1 _)
    rw [hH P t ht, hHP, ← zpow_zero (P.1.valuation t)] at hc
    have := (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero P ht) ht.1).1 hc
    omega
  obtain ⟨R, hR⟩ := hdiv _ hf0
  have hprod : s₀ + c • s₁ = s₁ * (s₀ / s₁ - algebraMap k F (-c)) := by
    rw [map_neg, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ h1, Algebra.smul_def, mul_comm s₁]
  have hsum : ∀ V, (E₁ + R + G) V = (E₁ + G) V + R V := fun V => by
    simp only [Finsupp.add_apply]; ring
  have key : ∀ V, ((E₁ + G) V = 0 → 0 ≤ R V ∧ (V ∉ T0 → R V ≤ 1) ∧ (V ∈ S → R V = 0)) ∧
      (0 < (E₁ + G) V → R V = -(E₁ + G) V) := by
    intro V
    obtain ⟨t, ht⟩ := hunif V
    have L := PencilLocalOrders.loc V t ht (-c) rfl hH hR
    refine ⟨fun hz => ?_, fun hp => ?_⟩
    · have hn : 0 ≤ (E₀ - E₁) V := by rw [hHV, hz]; have := eff0 V; omega
      refine ⟨L.2.1 hn, fun hV => hT0 V hV (-c) R hR, fun hV => L.2.2 hn (hgood V hV)⟩
    · have hz0 : (E₀ + G) V = 0 := by
        rcases hcop V with e | e
        · exact e
        · omega
      have hn : (E₀ - E₁) V < 0 := by rw [hHV, hz0]; omega
      rw [L.1 hn, hHV, hz0]; ring
  refine ⟨E₁ + R, ?_, fun V => ?_, fun V hV => ?_⟩
  · intro V t ht
    rw [hprod, map_mul, hE₁ V t ht, hR V t ht, Finsupp.add_apply,
      zpow_add₀ (Voc_unif_ne_zero V ht)]
  · rw [hsum]
    rcases (eff1 V).lt_or_eq with hp | hz
    · left; rw [(key V).2 hp]; ring
    · obtain ⟨a, b, -⟩ := (key V).1 hz.symm
      by_cases hV : V ∈ T0
      · left; rw [← hz, (key V).1 hz.symm |>.2.2 (Finset.mem_union_left _ hV)]; ring
      · have := b hV
        rw [← hz]; omega
  · rw [hsum]
    rcases (eff1 V).lt_or_eq with hp | hz
    · rw [(key V).2 hp]; ring
    · rw [← hz, ((key V).1 hz.symm).2.2 (Finset.mem_union_right _ hV)]; ring
end G
end PadicSections
