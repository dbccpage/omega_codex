import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF

variable {R U F : Type} [CommRing R] [CommRing U] [FunLike F R U] [RingHomClass F R U]

theorem ribbon_of_eq (f : F) (w : R) {G : ℕ → Ideal U} {Y : Ideal U} (g : IsRibbon (f w) G Y) (C : ℕ → Ideal R)
    (hC : ∀ m, C m = (G m).comap f) (fl : FlatAt w C (Y.comap f)) : IsRibbon w C (Y.comap f) := by
  have pr : (Y.comap f).IsPrime := g.prime.comap f
  refine ⟨pr, ?_, ?_, ?_, ?_, ?_, fl⟩
  · rw [hC, g.zero, Ideal.comap_top]
  · rw [hC, g.one]
  · intro a c h
    show C c ≤ C a
    rw [hC, hC]
    exact Ideal.comap_mono (g.anti h)
  · intro m r
    rw [hC, hC, Ideal.mem_comap, Ideal.mem_comap, map_mul]
    exact g.mul m (f r)
  · intro m r u hu h
    rw [hC, Ideal.mem_comap] at h ⊢
    rw [map_mul] at h
    exact g.cancel m (f r) (f u) hu h

variable (f : F) (w : R) {G : ℕ → Ideal U} {Y : Ideal U} (g : IsRibbon (f w) G Y) (I : ℕ → Ideal R)
  (le : ∀ m, I m ≤ (G m).comap f) (wm : ∀ m, w ^ m ∈ I m)
  (hY : ∀ m, ∀ x ∈ Y.comap f, ∃ u ∉ Y.comap f, ∃ s, u * x - w * s ∈ I m)
include g le wm hY

theorem sat_eq_comap (m : ℕ) : sat (I m) (Y.comap f) = (G m).comap f := by
  have pr : (Y.comap f).IsPrime := g.prime.comap f
  refine le_antisymm (Ideal.span_le.2 fun r ⟨u, hu, k⟩ => ?_) fun r hr => ?_
  · have := le m k
    rw [Ideal.mem_comap, map_mul] at this
    exact g.cancel m (f r) (f u) hu this
  have key : ∀ k ≤ m, ∃ u ∉ Y.comap f, ∃ s, u * r - w ^ k * s ∈ I m := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨1, pr.one_notMem, r, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, s, e⟩ := ih (by omega)
      have ws : f (w ^ k * s) ∈ G (k + (m - k)) := by
        rw [show k + (m - k) = m by omega]
        have a : f (u * r) ∈ G m := by rw [map_mul]; exact Ideal.mul_mem_left _ _ hr
        have b := le m e
        rw [Ideal.mem_comap] at b
        have := sub_mem a b
        rwa [map_sub, sub_sub_cancel] at this
      rw [map_mul, map_pow] at ws
      have s1 : f s ∈ G (m - k) := (g.pow_mul k (m - k) (f s)).1 ws
      have s2 : s ∈ Y.comap f := by
        rw [Ideal.mem_comap, ← g.one]; exact g.anti (show 1 ≤ m - k by omega) s1
      obtain ⟨v, hv, t, e'⟩ := hY m s s2
      refine ⟨v * u, pr.mul_notMem hv hu, t, ?_⟩
      have := add_mem (Ideal.mul_mem_left _ v e) (Ideal.mul_mem_left _ (w ^ k) e')
      exact LocalRingUniversalProperty.of_eq this (by ring)
  obtain ⟨u, hu, s, e⟩ := key m le_rfl
  have : u * r ∈ I m := by
    have := add_mem e (Ideal.mul_mem_right s _ (wm m))
    rwa [sub_add_cancel] at this
  exact Ideal.subset_span ⟨u, hu, this⟩

theorem ribbon_of_length : IsRibbon w (fun m => sat (I m) (Y.comap f)) (Y.comap f) := by
  have pr : (Y.comap f).IsPrime := g.prime.comap f
  refine ribbon_of_eq f w g _ (sat_eq_comap f w g I le wm hY) fun m r hr => ?_
  change r ∈ sat (I 1) _ at hr
  rw [sat_eq_comap f w g I le wm hY, g.one] at hr
  obtain ⟨u, hu, s, e⟩ := hY m r hr
  exact ⟨u, hu, s, le_sat pr e⟩

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
