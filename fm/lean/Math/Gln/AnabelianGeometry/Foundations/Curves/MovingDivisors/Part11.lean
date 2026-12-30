import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimplePoleStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem class_mem_of_partial_degrees_eq_zero (G : AddSubgroup (Pic Ω F)) (D0 : HDiv Ω F) {K : Type} (key : HPlace Ω F → K)
    (hgen : ∀ R ∈ D0.support, ∀ R' ∈ D0.support, key R = key R' → df R R' ∈ G)
    (hsum : ∀ k, (D0.sum fun R n => if key R = k then n else 0) = 0) :
    (QuotientAddGroup.mk D0 : Pic Ω F) ∈ G := by
  set π := QuotientAddGroup.mk' (Prin Ω F) with hπ
  have hD : D0 = ∑ R ∈ D0.support, D0 R • Finsupp.single R (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single D0]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases D0.support.eq_empty_or_nonempty with h0 | ⟨R0, hR0⟩
  · have : D0 = 0 := Finsupp.support_eq_empty.1 h0
    rw [this]; exact G.zero_mem
  set s := D0.support with hs
  let bK : K → HPlace Ω F := fun k => if h : ∃ R' ∈ s, key R' = k then h.choose else R0
  have hbK : ∀ R ∈ s, bK (key R) ∈ s ∧ key (bK (key R)) = key R := by
    intro R hR
    have h : ∃ R' ∈ s, key R' = key R := ⟨R, hR, rfl⟩
    simp only [bK, dif_pos h]
    exact h.choose_spec
  have hmk : (QuotientAddGroup.mk D0 : Pic Ω F) = π D0 := rfl
  rw [hmk, hD, map_sum]
  have hsplit : ∀ R ∈ s, π (D0 R • Finsupp.single R (1 : ℤ)) =
      D0 R • df R (bK (key R)) + D0 R • π (Finsupp.single (bK (key R)) 1) := by
    intro R _
    rw [← smul_add, map_zsmul]
    congr 1
    show π _ = π (Finsupp.single R 1 - Finsupp.single (bK (key R)) 1) + π _
    rw [map_sub, sub_add_cancel]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  refine G.add_mem (G.sum_mem fun R hR => G.zsmul_mem (hgen R hR _ (hbK R hR).1 (hbK R hR).2.symm) _) ?_
  have exists_place_above₆ := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image key) (g := key)
    (fun R hR => Finset.mem_image_of_mem key hR) (fun R => D0 R • π (Finsupp.single (bK (key R)) (1 : ℤ)))
  rw [← exists_place_above₆]
  refine G.sum_mem fun k _ => ?_
  have hin : ∑ R ∈ s with key R = k, D0 R • π (Finsupp.single (bK (key R)) (1 : ℤ)) =
      (∑ R ∈ s with key R = k, D0 R) • π (Finsupp.single (bK k) (1 : ℤ)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [(Finset.mem_filter.1 hR).2]
  have hz : ∑ R ∈ s with key R = k, D0 R = 0 := by
    rw [Finset.sum_filter]; exact hsum k
  rw [hin, hz, zero_smul]
  exact G.zero_mem

end
end PadicSections.G.LocalCurveModels
