import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open Classical in
private theorem exists_mem_ne_of_le_encard {α : Type} (Z : Set α) (c : ℕ → α) (n : ℕ)
    (h : ((n + 2 : ℕ) : ℕ∞) ≤ Z.encard) : ∃ x ∈ Z, ∀ m < n + 1, x ≠ c m := by
  by_contra hc
  push Not at hc
  have hsub : Z ⊆ (((Finset.range (n + 1)).image c : Finset α) : Set α) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := hc x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨m, hm, rfl⟩
  have h1 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  have h2 : ((Finset.range (n + 1)).image c).card ≤ n + 1 :=
    (Finset.card_image_le).trans (by simp)
  have h3 : ((n + 2 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) :=
    h.trans (h1.trans (by exact_mod_cast h2))
  have := ENat.natCast_le_natCast.mp h3
  omega

open Classical in
theorem infiniteSetAvoidance_U8 (U : Ultrafilter ℕ) : U8 U := by
  intro hU X _ Z hZ c
  let P : ℕ → ℕ → Prop := fun i k => ∃ x ∈ Z i, ∀ m < k, x ≠ c m i
  let K : ℕ → ℕ := fun i => Nat.findGreatest (P i) i
  let z : ∀ i, X i := fun i =>
    if h : P i (K i) then h.choose else Classical.arbitrary (X i)
  have hP0 : ∀ i, (Z i).Nonempty → P i (K i) := by
    intro i hne
    obtain ⟨x, hx⟩ := hne
    exact Nat.findGreatest_spec (P := P i) (Nat.zero_le i) ⟨x, hx, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  have hz : ∀ i, P i (K i) → z i ∈ Z i ∧ ∀ m < K i, z i ≠ c m i := by
    intro i h
    simp only [z, dif_pos h]
    exact h.choose_spec
  have hne : ∀ᶠ i in (U : Filter ℕ), (Z i).Nonempty := by
    filter_upwards [hZ 1] with i hi
    rw [← Set.one_le_encard_iff_nonempty]
    exact_mod_cast hi
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hne] with i hi
    exact (hz i (hP0 i hi)).1
  · intro n hn
    have hgt : ∀ᶠ i in (U : Filter ℕ), n < i := by
      apply Filter.Eventually.filter_mono hU
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_gt_atTop n
    have hoff : ∀ᶠ i in (U : Filter ℕ), z i ≠ c n i := by
      filter_upwards [hZ (n + 2), hgt, hne] with i hi hi2 hi3
      have hPn : P i (n + 1) := exists_mem_ne_of_le_encard (Z i) (fun m => c m i) n hi
      have hle : n + 1 ≤ K i := Nat.le_findGreatest (by omega) hPn
      exact (hz i (hP0 i hi3)).2 n (by omega)
    obtain ⟨i, h1, h2⟩ := (hn.and hoff).exists
    exact h2 h1

end UltralimitFunctionField
end G
end PadicSections
