import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Subring
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)
include hι

def PolarFreePart : K →+ K := AddMonoidHom.id K - PolarProjection D L ι hι - GapPart D L ι hι

theorem polarFreePart_apply (x : K) : PolarFreePart D L ι hι x = x - PolarProjection D L ι hι x - GapPart D L ι hι x := by
  simp [PolarFreePart]

theorem co_gapPart_eq_ite (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (GapPart D L ι hι x) j n =
    if n < 0 ∧ (j, (-n - 1).toNat) ∈ D.Γ then L.co x j n - L.co (PolarProjection D L ι hι x) j n else 0 := by
  rw [co_gapPart]; unfold GapPartCoeff; rw [map_sub]; rfl

theorem coeff_h_eq_zero_of_nonneg (x : K) (j : Fin (r + 1)) (n : ℤ) (hn : 0 ≤ n) : L.co (GapPart D L ι hι x) j n = 0 := by
  rw [co_gapPart_eq_ite, if_neg (fun h => by omega)]

theorem polar_gapPart_of_mem_gaps (x : K) (p : PolarIndex r) (hp : p ∈ D.Γ) :
    po (L.co (GapPart D L ι hι x)) p = po (L.co x) p - po (L.co (PolarProjection D L ι hι x)) p := by
  unfold po
  have e : (-(-((p.2 : ℤ) + 1)) - 1).toNat = p.2 := by omega
  rw [co_gapPart_eq_ite, if_pos ⟨by omega, by rw [e]; exact hp⟩]

theorem polar_gapPart_of_not_mem_gaps (x : K) (p : PolarIndex r) (hp : p ∉ D.Γ) : po (L.co (GapPart D L ι hι x)) p = 0 := by
  unfold po
  have e : (-(-((p.2 : ℤ) + 1)) - 1).toNat = p.2 := by omega
  rw [co_gapPart_eq_ite, if_neg (fun h => hp (by rw [e] at h; exact h.2))]

theorem polarProjection_eq_zero_of_polar_eq_zero (z : K) (h0 : L.co z 0 0 = 0) (hp : ∀ p ∉ D.Γ, po (L.co z) p = 0) : PolarProjection D L ι hι z = 0 :=
  laurent_ext_coeff L fun j n => by
    rw [co_polarProjection, map_zero]
    unfold PolarProjectionCoeff
    rw [h0, ite_self, zero_add, Pi.zero_apply, Pi.zero_apply]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    by_cases hq : p ∈ D.Γ
    · rw [(D.ec p).1 hq]; simp
    · rw [hp p hq, zero_mul]

theorem polar_polarFreePart_eq_zero (x : K) : po (L.co (PolarFreePart D L ι hι x)) = 0 ∧ L.co (PolarFreePart D L ι hι x) 0 0 = 0 := by
  rw [polarFreePart_apply]
  constructor
  · funext p
    have e : po (L.co (x - PolarProjection D L ι hι x - GapPart D L ι hι x)) p =
        po (L.co x) p - po (L.co (PolarProjection D L ι hι x)) p - po (L.co (GapPart D L ι hι x)) p := by
      unfold po; simp only [map_sub, Pi.sub_apply]
    rw [e, Pi.zero_apply]
    by_cases hp : p ∈ D.Γ
    · rw [polar_gapPart_of_mem_gaps D L ι hι x p hp]; ring
    · rw [polar_gapPart_of_not_mem_gaps D L ι hι x p hp, po_coeff_projection_eq_of_not_mem D L ι hι x p hp]; ring
  · simp only [map_sub, Pi.sub_apply]
    rw [co_polarProjection_zero_zero, coeff_h_eq_zero_of_nonneg D L ι hι x 0 0 le_rfl]; ring

theorem gapPart_polarProjection (x : K) : GapPart D L ι hι (PolarProjection D L ι hι x) = 0 :=
  laurent_ext_coeff L fun j n => by
    rw [co_gapPart_eq_ite, polarProjection_idem, sub_self, ite_self, map_zero]; rfl

theorem polarProjection_gapPart (x : K) : PolarProjection D L ι hι (GapPart D L ι hι x) = 0 :=
  polarProjection_eq_zero_of_polar_eq_zero D L ι hι _ (coeff_h_eq_zero_of_nonneg D L ι hι x 0 0 le_rfl) fun p hp => polar_gapPart_of_not_mem_gaps D L ι hι x p hp

theorem polarProjection_and_gapPart_eq_zero (z : K) (hz : po (L.co z) = 0) (h0 : L.co z 0 0 = 0) :
    PolarProjection D L ι hι z = 0 ∧ GapPart D L ι hι z = 0 := by
  have ha := polarProjection_eq_zero_of_polar_eq_zero D L ι hι z h0 fun p _ => congrFun hz p
  refine ⟨ha, laurent_ext_coeff L fun j n => ?_⟩
  rw [co_gapPart_eq_ite, ha, map_zero]
  split_ifs with h
  · rw [co_eq_zero_of_polar_eq_zero_of_neg L hz j n h.1]; simp
  · rfl
end D

section F
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hL1 : L1)
include hι hL1

theorem polarProjection_polarFreePart_gapPart_splitting (x : K) :
    PolarProjection D L ι hι x + PolarFreePart D L ι hι x + GapPart D L ι hι x = x ∧ ‖PolarProjection D L ι hι x‖ ≤ ‖x‖ ∧
    ‖PolarFreePart D L ι hι x‖ ≤ ‖x‖ ∧ (x ∈ PolarProjectionFixedSubring D L ι hι ↔ PolarProjection D L ι hι x = x) ∧
    (x ∈ PolarFreeSubring L hL1 ↔ GapPart D L ι hι x = 0 ∧ PolarProjection D L ι hι x ∈ PolarFreeSubring L hL1) ∧
    PolarProjection D L ι hι (PolarProjection D L ι hι x) = PolarProjection D L ι hι x ∧ PolarProjection D L ι hι (PolarFreePart D L ι hι x) = 0 ∧
    PolarFreePart D L ι hι (PolarProjection D L ι hι x) = 0 ∧
    ∀ y ∈ PolarFreeSubring L hL1, PolarFreePart D L ι hι (y * PolarFreePart D L ι hι x) = y * PolarFreePart D L ι hι x := by
  have := L.ul.1
  refine ⟨by rw [polarFreePart_apply]; abel, norm_polarProjection_le D L ι hι x, ?_, polarExpansion_iff_polarProjection_eq D L ι hι x, ?_, polarProjection_idem D L ι hι x,
    ?_, ?_, ?_⟩
  · refine (L.nr _ _ (norm_nonneg x)).2 fun j n => ?_
    rw [polarFreePart_apply, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, co_gapPart_eq_ite]
    split_ifs
    · simp
    · rw [sub_zero]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_co_le_norm L x j n)
        (by rw [norm_neg]; exact (norm_co_le_norm L _ j n).trans (norm_polarProjection_le D L ι hι x)))
  · constructor
    · intro hx
      have hx' : po (L.co x) = 0 := hx
      set s := L.co x 0 0
      have hcs : po (L.co (L.c s)) = 0 := by funext p; unfold po; rw [L.cs]; exact if_neg (by omega)
      have h1 : PolarProjection D L ι hι (x - L.c s) = 0 := by
        refine polarProjection_eq_zero_of_polar_eq_zero D L ι hι _ ?_ fun p _ => ?_
        · rw [map_sub, Pi.sub_apply, Pi.sub_apply, L.cs, if_pos rfl, sub_self]
        · have a1 := congrFun hx' p; have a2 := congrFun hcs p
          unfold po at a1 a2 ⊢; simp only [Pi.zero_apply] at a1 a2
          rw [map_sub, Pi.sub_apply, Pi.sub_apply, a1, a2, sub_self]
      have h2 : PolarProjection D L ι hι x = L.c s := by
        rw [map_sub, sub_eq_zero, polarProjection_const D L ι hι] at h1; exact h1
      refine ⟨laurent_ext_coeff L fun j n => ?_, by rw [h2]; exact hcs⟩
      rw [co_gapPart_eq_ite, h2, map_zero]
      split_ifs with h
      · rw [co_eq_zero_of_polar_eq_zero_of_neg L hx' j n h.1, L.cs, if_neg (by omega), sub_zero]; rfl
      · rfl
    · rintro ⟨h1, h2⟩
      have h2' : po (L.co (PolarProjection D L ι hι x)) = 0 := h2
      show po (L.co x) = 0
      funext p
      by_cases hp : p ∈ D.Γ
      · have := polar_gapPart_of_mem_gaps D L ι hι x p hp
        rw [h1, congrFun h2' p] at this
        unfold po at this ⊢; simp only [map_zero, Pi.zero_apply, sub_zero] at this ⊢
        exact this.symm
      · rw [← po_coeff_projection_eq_of_not_mem D L ι hι x p hp, congrFun h2' p]
  · rw [polarFreePart_apply, map_sub, map_sub, polarProjection_idem, polarProjection_gapPart, sub_self, sub_zero]
  · rw [polarFreePart_apply, polarProjection_idem, gapPart_polarProjection, sub_self, sub_zero]
  · intro y hy
    have hy' : po (L.co y) = 0 := hy
    obtain ⟨hb1, hb2⟩ := polar_polarFreePart_eq_zero D L ι hι x
    have hz : po (L.co (y * PolarFreePart D L ι hι x)) = 0 := (PolarFreeSubring L hL1).mul_mem hy hb1
    have h0 : L.co (y * PolarFreePart D L ι hι x) 0 0 = 0 := by
      refine (L.mu y _ 0 0).unique ?_
      convert (hasSum_zero : HasSum (fun _ : ℤ => (0 : S)) 0) using 1
      funext i
      rcases lt_trichotomy i 0 with h | h | h
      · rw [co_eq_zero_of_polar_eq_zero_of_neg L hy' 0 i h, zero_mul]
      · rw [h, sub_zero, hb2, mul_zero]
      · rw [co_eq_zero_of_polar_eq_zero_of_neg L hb1 0 (0 - i) (by omega), mul_zero]
    obtain ⟨k1, k2⟩ := polarProjection_and_gapPart_eq_zero D L ι hι _ hz h0
    rw [polarFreePart_apply, k1, k2, sub_zero, sub_zero]

def LaurentSeriesSplitting : Ce K where
  A := PolarProjectionFixedSubring D L ι hι
  B := PolarFreeSubring L hL1
  a := PolarProjection D L ι hι
  b := PolarFreePart D L ι hι
  h := GapPart D L ι hι
  um := ⟨(hL1 r S K L).1.1, (hL1 r S K L).1.2.1, (hL1 r S K L).1.2.2, isClosed_polarFreeSubring L hL1⟩
  sp := polarProjection_polarFreePart_gapPart_splitting D L ι hι hL1

theorem splitting_fixed_points_iff (x : K) :
    (x ∈ PolarProjectionFixedSubring D L ι hι ↔ ∀ j n, HasSum (fun p => po (L.co x) p * ι (D.a p j n)) (L.co x j n - if n = 0 then L.co x 0 0 else 0)) ∧
    (x ∈ PolarFreeSubring L hL1 ↔ po (L.co x) = 0) ∧ (PolarFreePart D L ι hι x = x ↔ x ∈ PolarFreeSubring L hL1 ∧ L.co x 0 0 = 0) ∧
    (GapPart D L ι hι x = x ↔ (∀ j, ∀ i ≥ (0 : ℤ), L.co x j i = 0) ∧ ∀ p ∉ D.Γ, po (L.co x) p = 0) := by
  refine ⟨Iff.rfl, Iff.rfl, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rw [← h]; exact polar_polarFreePart_eq_zero D L ι hι x
  · obtain ⟨k1, k2⟩ := polarProjection_and_gapPart_eq_zero D L ι hι x h1 h2
    rw [polarFreePart_apply, k1, k2, sub_zero, sub_zero]
  · rw [← h]
    exact ⟨fun j i hi => coeff_h_eq_zero_of_nonneg D L ι hι x j i hi, fun p hp => polar_gapPart_of_not_mem_gaps D L ι hι x p hp⟩
  · have ha := polarProjection_eq_zero_of_polar_eq_zero D L ι hι x (h1 0 0 le_rfl) h2
    refine laurent_ext_coeff L fun j n => ?_
    rw [co_gapPart_eq_ite, ha, map_zero, Pi.zero_apply, Pi.zero_apply, sub_zero]
    split_ifs with h
    · rfl
    · by_cases hn : 0 ≤ n
      · exact (h1 j n hn).symm
      · have hk : (j, (-n - 1).toNat) ∉ D.Γ := fun hm => h ⟨by omega, hm⟩
        have := h2 _ hk
        unfold po at this
        have e : -((((-n - 1).toNat : ℕ) : ℤ) + 1) = n := by omega
        dsimp only at this
        rw [e] at this
        exact this.symm

def LaurentSeriesSplitting₂ : PolarGapLaurentChart D S K where
  toLr := L
  toCe := LaurentSeriesSplitting D L ι hι hL1
  ι := ι
  io := hι
  ft := splitting_fixed_points_iff D L ι hι hL1
end F

theorem L2_of (hL1 : L1) : L2 := fun _ _ _ _ _ _ _ D L ι hι => ⟨LaurentSeriesSplitting₂ D L ι hι hL1, rfl, rfl⟩

end PadicSections.G.LocalCurveModels
