import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

section Count

variable {G : Type} [AddCommGroup G]

theorem le_card_of_incongruent_torsion (S : AddSubgroup G) (l j : ℕ) (PE K : Finset G)
    (h0 : (0 : G) ∈ PE) (hadd : ∀ x ∈ PE, ∀ y ∈ PE, x + y ∈ PE) (hsub : ∀ x ∈ PE, ∀ y ∈ PE, x - y ∈ PE)
    (hK : ∀ x ∈ PE, l ^ j • x = 0 → x ∈ K) {N : ℕ} (t : Fin N → G) (htP : ∀ i, t i ∈ PE)
    (htS : ∀ i, l ^ j • t i ∈ S) (hinc : ∀ i i', t i - t i' ∈ S → i = i') : N ≤ K.card := by
  have hnsm : ∀ x ∈ PE, ∀ m : ℕ, m • x ∈ PE := by
    intro x hx m
    induction m with
    | zero => rw [zero_smul]; exact h0
    | succ m ih => rw [succ_nsmul]; exact hadd _ ih _ hx
  set SE := PE.filter (fun x => x ∈ S) with hSE
  set X := ((Finset.univ : Finset (Fin N)) ×ˢ SE).image (fun p => t p.1 + p.2) with hX
  have hXP : ∀ x ∈ X, x ∈ PE := by
    intro x hx
    obtain ⟨⟨i, s⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    have hs := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).1
    exact hadd _ (htP i) _ hs
  have hXc : X.card = N * SE.card := by
    rw [hX, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rintro ⟨i, s⟩ hp ⟨i', s'⟩ hp' he
    have hs := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
    have hs' := (Finset.mem_filter.1 (Finset.mem_product.1 hp').2).2
    have he' : t i + s = t i' + s' := he
    have hd : t i - t i' = s' - s := (sub_eq_sub_iff_add_eq_add).2 (he'.trans (add_comm _ _))
    have hii : i = i' := hinc i i' (by rw [hd]; exact S.sub_mem hs' hs)
    subst hii
    have : s = s' := add_left_cancel he'
    rw [this]
  have hmaps : ∀ x ∈ X, l ^ j • x ∈ SE := by
    intro x hx
    obtain ⟨⟨i, s⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    have hs := Finset.mem_filter.1 (Finset.mem_product.1 hp).2
    refine Finset.mem_filter.2 ⟨hnsm _ (hadd _ (htP i) _ hs.1) _, ?_⟩
    rw [smul_add]
    exact S.add_mem (htS i) (S.nsmul_mem hs.2 _)
  have exists_place_above₆ : ∀ a ∈ SE, (X.filter (fun x => l ^ j • x = a)).card ≤ K.card := by
    intro a _
    by_cases hne : (X.filter (fun x => l ^ j • x = a)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx0 := Finset.mem_filter.1 hx₀
      apply Finset.card_le_card_of_injOn (fun x => x - x₀)
      · intro x hx
        have hx1 := Finset.mem_filter.1 hx
        apply hK _ (hsub _ (hXP _ hx1.1) _ (hXP _ hx0.1))
        rw [smul_sub, hx1.2, hx0.2, sub_self]
      · intro x _ y _ hxy
        exact sub_left_inj.1 hxy
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  have hle := Finset.card_le_mul_card_image_of_maps_to hmaps K.card exists_place_above₆
  rw [hXc] at hle
  have hpos : 0 < SE.card := Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨h0, S.zero_mem⟩⟩
  exact Nat.le_of_mul_le_mul_right hle hpos

end Count

end PadicSections.G.Mv
