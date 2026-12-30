import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace FiniteCoverTheory.LieCells
open GaussianFoundations MeasureTheory Set Metric

variable {Z : Flow} {V c : Set Z} {f : Set Z → ℝ} {F : Z → ℝ}

structure IsEntropy (V : Set Z) (f : Set Z → ℝ) : Prop where
  empty : f ∅ = 0
  mono {U' U} : IsOpen U' → IsOpen U → U' ⊆ U → U ⊆ V → f U' ≤ f U
  sub {U' U B} : IsOpen U' → IsOpen U → IsOpen B → U' ⊆ U → U ⊆ V → B ⊆ V → Disjoint U B → f (U ∪ B) + f U' ≤ f (U' ∪ B) + f U
  null {U} : IsOpen U → U ⊆ V → volume (V \ U) = 0 → f U = f V

theorem IsEntropy.shearer_compact (h : IsEntropy V f) (oV : IsOpen V) (b : Bornology.IsBounded V) (oc : IsOpen c) (i : Integrable F)
    (l : ∀ z, f (V ∩ (· * z⁻¹) ⁻¹' c) ≤ F z) {K : Set Z} (k : IsCompact K) (s : K ⊆ c) : volume.real K * f V ≤ ∫ z, F z := by
  obtain ⟨r, pr, thick⟩ := k.exists_thickening_subset_open oc s
  have o (z : Z) : IsOpen ((· * z⁻¹) ⁻¹' c) := oc.preimage (by fun_prop)
  let Good (S : Set Z) := IsClosed S ∧ ∃ U, IsOpen U ∧ U ⊆ V ∧ U ⊆ S ∧ volume ((V ∩ S) \ U) = 0 ∧
    ∃ g : Z → ℝ, Integrable g ∧ (∀ z, g z ≤ f (U ∩ (· * z⁻¹) ⁻¹' c)) ∧ volume.real K * f U ≤ ∫ z, g z
  suffices ∀ S, Good S → ∃ S', S ⊆ S' ∧ closure V ⊆ S' ∧ Good S' by
    obtain ⟨S, -, sub, -, U, oU, UV, -, null, g, ig, le, big⟩ := this ∅ ⟨by simp, ∅, by simp, by simp, by simp, by simp, 0, by simp [h.empty]⟩
    rw [inter_eq_left.2 (subset_closure.trans sub)] at null
    rw [← h.null oU UV null]
    exact big.trans (integral_mono ig i fun z => (le z).trans ((h.mono (oU.inter (o z)) (oV.inter (o z)) (by gcongr) inter_subset_left).trans (l z)))
  refine b.isCompact_closure.induction_on (p := fun T => ∀ S, Good S → ∃ S', S ⊆ S' ∧ T ⊆ S' ∧ Good S') (fun S g => ⟨S, le_rfl, by simp, g⟩)
    (fun _ _ s k S g => (k S g).imp fun _ k => ⟨k.1, s.trans k.2.1, k.2.2⟩) (fun _ _ u v S g => ?_) fun x _ => ?_
  · obtain ⟨S₁, a, b, g⟩ := u S g
    obtain ⟨S₂, c, d, g⟩ := v S₁ g
    exact ⟨S₂, a.trans c, union_subset (b.trans c) d, g⟩
  obtain ⟨ρ, ⟨pρ, lρ⟩, edge⟩ := exists_null_frontier_thickening volume {x} pr
  rw [thickening_singleton] at edge
  refine ⟨ball x ρ, nhdsWithin_le_nhds (ball_mem_nhds x pρ), fun S ⟨cS, U, oU, UV, US, null, g, ig, le, big⟩ => ?_⟩
  set B := (V ∩ ball x ρ) \ S
  have oB : IsOpen B := (oV.inter isOpen_ball).sdiff cS
  have BV : B ⊆ V := fun _ m => m.1.1
  have move : MeasurePreserving fun z : Z => x * z⁻¹ := (measurePreserving_mul_left volume x).comp (Measure.measurePreserving_inv volume)
  have mG := move.measurable k.measurableSet
  have vG := move.measure_preimage k.measurableSet.nullMeasurableSet
  have iG := (integrableOn_const (C := f (U ∪ B) - f U) (vG.trans_ne k.measure_ne_top)).integrable_indicator mG
  refine ⟨S ∪ closure (ball x ρ), subset_union_left, subset_closure.trans subset_union_right, cS.union isClosed_closure, U ∪ B, oU.union oB,
    union_subset UV BV, union_subset_union US fun _ m => subset_closure m.1.2, measure_mono_null ?_ (measure_union_null null edge), _, ig.add iG, fun z => ?_, ?_⟩
  · rw [isOpen_ball.frontier_eq]; intro y; simp only [B, Set.mem_sdiff, mem_inter_iff, mem_union]; tauto
  · by_cases m : z ∈ (fun z : Z => x * z⁻¹) ⁻¹' K
    · have : B ⊆ (· * z⁻¹) ⁻¹' c := fun y j => thick (mem_thickening_iff.2 ⟨_, m, (dist_mul_right ..).trans_lt (lt_trans j.1.2 lρ)⟩)
      rw [Pi.add_apply, indicator_of_mem m, union_inter_distrib_right, inter_eq_left.2 this]
      linarith [le z, h.sub (oU.inter (o z)) oU oB inter_subset_left UV BV (disjoint_sdiff_right.mono_left US)]
    · rw [Pi.add_apply, indicator_of_notMem m, add_zero]
      exact (le z).trans (h.mono (oU.inter (o z)) ((oU.union oB).inter (o z)) (by gcongr; simp) (inter_subset_left.trans (union_subset UV BV)))
  · rw [integral_add' ig iG, integral_indicator_const _ mG, smul_eq_mul, show volume.real (_ ⁻¹' K) = volume.real K from congrArg ENNReal.toReal vG]; linarith

theorem IsEntropy.shearer (h : IsEntropy V f) (oV : IsOpen V) (b : Bornology.IsBounded V) (oc : IsOpen c) (fin : volume c ≠ ⊤) (i : Integrable F)
    (l : ∀ z, f (V ∩ (· * z⁻¹) ⁻¹' c) ≤ F z) : volume.real c * f V ≤ ∫ z, F z := by
  have n : 0 ≤ f V := h.empty ▸ h.mono isOpen_empty oV (by simp) le_rfl
  refine mul_le_of_forall_lt_of_nonneg (by simp) (by simpa using h.shearer_compact oV b oc i l isCompact_empty) fun x px lx y py ly => ?_
  obtain ⟨K, s, k, big⟩ := oc.exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal px fin).2 lx)
  exact (mul_le_mul ((ENNReal.ofReal_le_iff_le_toReal k.measure_ne_top).1 big.le) ly.le py (by simp)).trans (h.shearer_compact oV b oc i l k s)

end FiniteCoverTheory.LieCells
