import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.UnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem disc_gluing_of_lifts_on_single_discs (h1u : NonvanishingSeriesIsUnit) : DiscValuesGlue := by
  intro l f r _ k ρ R _ P S Ph _ π hπ hlift x0 x1 y2 y3 hy heq
  choose L2 hL2 using fun j => hlift j (y2 j)
  choose L3 hL3 using fun j => hlift j (y3 j)
  have off2 : ∀ j j', j' ≠ j → π j (L2 j') = 0 := fun j j' h =>
    (hπ j (L2 j')).2 ((hL2 j').2.2 j (Ne.symm h))
  have off3 : ∀ j j', j' ≠ j → π j (L3 j') = 0 := fun j j' h =>
    (hπ j (L3 j')).2 ((hL3 j').2.2 j (Ne.symm h))
  have p2 : ∀ j, π j (∑ j', L2 j') = π j (y2 j) := by
    intro j
    rw [map_sum, Finset.sum_eq_single j (fun j' _ h => off2 j j' h) (by simp)]
    exact (hL2 j).1
  have p3 : ∀ j, π j (∑ j', L3 j') = π j (y3 j) := by
    intro j
    rw [map_sum, Finset.sum_eq_single j (fun j' _ h => off3 j j' h) (by simp)]
    exact (hL3 j).1
  have b2 : (∑ j', L2 j').1 ∈ S.C.B := by
    rw [show (∑ j', L2 j').1 = ∑ j', (L2 j').1 from AddSubmonoidClass.coe_finsetSum _ _]
    exact Subring.sum_mem _ fun j _ => (hL2 j).2.1 (hy j).1
  have b3 : (∑ j', L3 j').1 ∈ S.C.B := by
    rw [show (∑ j', L3 j').1 = ∑ j', (L3 j').1 from AddSubmonoidClass.coe_finsetSum _ _]
    exact Subring.sum_mem _ fun j _ => (hL3 j).2.1 (hy j).2.1
  refine ⟨∑ j', L2 j', ∑ j', L3 j', b2, b3, ?_, ?_, fun j => ⟨p2 j, p3 j⟩⟩
  · obtain ⟨y, _, hxy⟩ := h1u l f r k ρ R P S (∑ j', L2 j').1 (∑ j', L2 j').2 (fun j => by
      by_contra hc
      push Not at hc
      have h0 := (hπ j (∑ j', L2 j')).2 hc
      rw [p2 j] at h0
      exact (hy j).2.2 h0)
    exact isUnit_iff_exists_inv.2 ⟨y, hxy⟩
  · set d : RationalSeriesSubring₂ S := x1 * (∑ j', L2 j') - x0 * (∑ j', L3 j') with hd
    have hz : ∀ j n, S.C.co d.1 j n = 0 := fun j => (hπ j d).1 (by
      rw [hd, map_sub, map_mul, map_mul, p2 j, p3 j, heq j, sub_self])
    have hn : ‖d.1‖ ≤ 0 := (S.C.nr d.1 0 le_rfl).2 fun j i => by rw [hz j i, norm_zero]
    have h0 : d.1 = 0 := norm_le_zero_iff.1 hn
    have : d.1 = x1.1 * (∑ j', L2 j').1 - x0.1 * (∑ j', L3 j').1 := rfl
    exact sub_eq_zero.1 (this ▸ h0)

theorem disc_gluing_holds : DiscValuesGlue := disc_gluing_of_lifts_on_single_discs unit_of_ne_zero_on_every_disc
end PadicSections.G.LocalCurveModels.Q
