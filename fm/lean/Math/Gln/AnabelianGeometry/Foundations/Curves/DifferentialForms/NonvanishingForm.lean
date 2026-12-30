import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
open Classical
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem MRankC_P2 (hF : IsFunField k F) (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k)
    (hr : ∀ V, IsResidueMapAt V (r V)) (h2 : (2 : k) ≠ 0) {ω : KaehlerDifferential k F}
    (hω : FormIn 0 ω) (hω0 : ω ≠ 0) (S : Finset (HPlace k F)) :
    ∃ (B' : HDiv k F) (u' : F), IsReducedEffectiveDivisor B' ∧ u' ∈ LSp B' ∧ Disjoint S B'.support ∧
      MOq r B' u' ω ω ≠ 0 := by
  obtain ⟨⟨g, hg⟩, -, -, -, hinf, -, -⟩ := CBaseT_base k F hF
  obtain ⟨Kω, hK⟩ := exists_form_divisor k F hF ω hω0
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (S ∪ Kω.support)
  have hbS : b ∉ S := fun h => hb (Finset.mem_union_left _ h)
  have hbK : Kω b = 0 := Finsupp.notMem_support_iff.1 (fun h => hb (Finset.mem_union_right _ h))
  have hn : ¬ FormIn (-Finsupp.single b 1) ω := by
    rw [hK]
    intro h
    have := h b
    simp [hbK] at this
  obtain ⟨A1, hA1d, hA1c⟩ := MRankB_fresh (insert b S) (2 * g)
  obtain ⟨A2, hA2d, hA2c⟩ := MRankB_fresh (insert b A1 ∪ S) (2 * g)
  have hc1 : 2 * g ≤ (insert b A1).card := hA1c.trans (Finset.card_le_card (Finset.subset_insert _ _))
  have hc2 : 2 * g ≤ (insert b A2).card := hA2c.trans (Finset.card_le_card (Finset.subset_insert _ _))
  obtain ⟨u1, hin1, hout1⟩ := exists_inL_not_inL_sub_single hF g hg (insert b A1) hc1
  obtain ⟨u2, hin2, hout2⟩ := exists_inL_not_inL_sub_single hF g hg (insert b A2) hc2
  have hu1 : u1 ∈ LSp (ReducedDivisorOfSupport (insert b A1)) := Submodule.subset_span hin1
  have hu2 : u2 ∈ LSp (ReducedDivisorOfSupport (insert b A2)) := Submodule.subset_span hin2
  have za : ∀ c ∉ insert b A1, r c (u1 • ω) = 0 := fun c hc =>
    MRankL_zero (hr c) (by rw [reducedDivisorOfSupport_apply, if_neg hc]) hu1 hω
  have za' : ∀ c ∉ insert b A2, r c (u2 • ω) = 0 := fun c hc =>
    MRankL_zero (hr c) (by rw [reducedDivisorOfSupport_apply, if_neg hc]) hu2 hω
  have hb1 : r b (u1 • ω) ≠ 0 := by
    obtain ⟨p1, p2⟩ := MRankB_pole (insert b A1) (Finset.mem_insert_self b A1) hin1
      (hout1 b (Finset.mem_insert_self _ _))
    exact MRankL_ne (hr b) hω hn p1 p2
  have hb2 : r b (u2 • ω) ≠ 0 := by
    obtain ⟨p1, p2⟩ := MRankB_pole (insert b A2) (Finset.mem_insert_self b A2) hin2
      (hout2 b (Finset.mem_insert_self _ _))
    exact MRankL_ne (hr b) hω hn p1 p2
  have hinter : ∀ c ∈ insert b A1, c ∈ insert b A2 → c = b := by
    intro c h1 h2
    rcases Finset.mem_insert.1 h2 with h | h
    · exact h
    · exact absurd (Finset.mem_union_left _ h1) (Finset.disjoint_left.1 hA2d h)
  set U := insert b A1 ∪ insert b A2 with hU
  have e1 : MOq r (ReducedDivisorOfSupport (insert b A1)) u1 ω ω = ∑ c ∈ U, r c (u1 • ω) * r c (u1 • ω) := by
    unfold MOq
    rw [MRankB_E_supp]
    exact Finset.sum_subset Finset.subset_union_left (fun c _ hc => by rw [za c hc, mul_zero])
  have e2 : MOq r (ReducedDivisorOfSupport (insert b A2)) u2 ω ω = ∑ c ∈ U, r c (u2 • ω) * r c (u2 • ω) := by
    unfold MOq
    rw [MRankB_E_supp]
    exact Finset.sum_subset Finset.subset_union_right (fun c _ hc => by rw [za' c hc, mul_zero])
  have e12 : ∑ c ∈ U, r c (u1 • ω) * r c (u2 • ω) = r b (u1 • ω) * r b (u2 • ω) := by
    refine Finset.sum_eq_single b (fun c _ hcb => ?_)
      (fun h => absurd (Finset.mem_union_left _ (Finset.mem_insert_self b A1)) h)
    by_cases h1 : c ∈ insert b A1
    · have h2 : c ∉ insert b A2 := fun h2 => hcb (hinter c h1 h2)
      rw [za' c h2, mul_zero]
    · rw [za c h1, zero_mul]
  have e3 : MOq r (ReducedDivisorOfSupport U) (u1 + u2) ω ω = MOq r (ReducedDivisorOfSupport (insert b A1)) u1 ω ω +
      MOq r (ReducedDivisorOfSupport (insert b A2)) u2 ω ω + 2 * (r b (u1 • ω) * r b (u2 • ω)) := by
    rw [e1, e2, ← e12]
    unfold MOq
    rw [MRankB_E_supp]
    simp only [add_smul, map_add]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hS1 : Disjoint S (insert b A1) := by
    rw [Finset.disjoint_left]
    intro c hc h
    rcases Finset.mem_insert.1 h with h | h
    · exact hbS (h ▸ hc)
    · exact Finset.disjoint_left.1 hA1d h (Finset.mem_insert_of_mem hc)
  have hS2 : Disjoint S (insert b A2) := by
    rw [Finset.disjoint_left]
    intro c hc h
    rcases Finset.mem_insert.1 h with h | h
    · exact hbS (h ▸ hc)
    · exact Finset.disjoint_left.1 hA2d h (Finset.mem_union_right _ hc)
  by_cases hq1 : MOq r (ReducedDivisorOfSupport (insert b A1)) u1 ω ω = 0
  · by_cases hq2 : MOq r (ReducedDivisorOfSupport (insert b A2)) u2 ω ω = 0
    · refine ⟨ReducedDivisorOfSupport U, u1 + u2, MRankB_E_red U, Submodule.add_mem _
        (riemannRochSpace_mono₄ (MRankB_E_mono _ _ Finset.subset_union_left) hu1)
        (riemannRochSpace_mono₄ (MRankB_E_mono _ _ Finset.subset_union_right) hu2), ?_, ?_⟩
      · rw [MRankB_E_supp]; exact Finset.disjoint_union_right.2 ⟨hS1, hS2⟩
      · rw [e3, hq1, hq2, zero_add, zero_add]
        exact mul_ne_zero h2 (mul_ne_zero hb1 hb2)
    · exact ⟨_, u2, MRankB_E_red _, hu2, by rw [MRankB_E_supp]; exact hS2, hq2⟩
  · exact ⟨_, u1, MRankB_E_red _, hu1, by rw [MRankB_E_supp]; exact hS1, hq1⟩

end

end G
end PadicSections
