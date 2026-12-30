import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.SchreierConjugates

namespace PadicSections
namespace G

open Multiplicative

theorem exists_schreier_generators_ker_card_le (l : ℕ) (hl : l.Prime) (G : Type) [Group G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (χ : G →* Multiplicative (ZMod l)) (hχ : χ ≠ 1) :
    ∃ T : Finset G, T.card ≤ l * (S.card - 1) + 1 ∧ Subgroup.closure (T : Set G) = χ.ker := by
  classical
  have := Fact.mk hl
  obtain ⟨s0, hs0S, hs0⟩ : ∃ s0 ∈ S, χ s0 ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MonoidHom.eq_of_eqOn_dense hS (fun x hx => by simpa using h x hx))
  set a : ZMod l := toAdd (χ s0) with ha
  have ha0 : a ≠ 0 := by
    intro h; apply hs0; rw [← ofAdd_toAdd (χ s0), ← ha, h]; rfl
  let k : G → ℕ := fun s => (toAdd (χ s) * a⁻¹).val
  let tp : G → G := fun s => s * (s0 ^ k s)⁻¹
  have htp : ∀ s, χ (tp s) = 1 := by
    intro s
    apply toAdd.injective
    simp only [tp, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, nsmul_eq_mul,
      k, ZMod.natCast_zmod_val, ← ha]
    field_simp
    ring
  let c : ℕ × G → G := fun p => s0 ^ p.1 * tp p.2 * (s0 ^ p.1)⁻¹
  let T : Finset G := insert (s0 ^ l) ((Finset.range l ×ˢ S.erase s0).image c)
  refine ⟨T, ?_, ?_⟩
  · calc T.card ≤ ((Finset.range l ×ˢ S.erase s0).image c).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range l ×ˢ S.erase s0).card + 1 := by gcongr; exact Finset.card_image_le
      _ = l * (S.card - 1) + 1 := by
        rw [Finset.card_product, Finset.card_range, Finset.card_erase_of_mem hs0S]
  · set N := Subgroup.closure (T : Set G) with hN
    have hsl : s0 ^ l ∈ N := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    have hle : N ≤ χ.ker := by
      rw [hN, Subgroup.closure_le]
      intro x hx
      simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_erase] at hx
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hx with rfl | ⟨p, _, rfl⟩
      · apply toAdd.injective
        simp [toAdd_pow, ← ha]
      · simp [c, htp]
    have hcj : ∀ s ∈ S.erase s0, ∀ m : ℤ, s0 ^ m * tp s * s0 ^ (-m) ∈ N := by
      intro s hs m
      refine zpow_conj_mem_of_pow_conj_mem N s0 (tp s) l hl.pos hsl (fun r hr => ?_) m
      exact Subgroup.subset_closure (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(r, s), Finset.mem_product.2 ⟨Finset.mem_range.2 hr, hs⟩, rfl⟩))
    have hdec : ∀ x : G, ∃ j : ℤ, ∃ n ∈ N, x = s0 ^ j * n := by
      intro x
      have hx : x ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top x
      induction hx using Subgroup.closure_induction_left with
      | one => exact ⟨0, 1, N.one_mem, by simp⟩
      | mul_left x hx y _ ih =>
        obtain ⟨j, n, hn, rfl⟩ := ih
        by_cases hx0 : x = s0
        · subst hx0; exact ⟨j + 1, n, hn, by group⟩
        · have hxe : x ∈ S.erase s0 := Finset.mem_erase.2 ⟨hx0, hx⟩
          refine ⟨(k x : ℤ) + j, s0 ^ (-((k x : ℤ) + j)) * tp x * s0 ^ (-(-((k x : ℤ) + j))) * n,
            N.mul_mem (hcj x hxe _) hn, ?_⟩
          simp only [tp]; group
      | inv_mul_cancel x hx y _ ih =>
        obtain ⟨j, n, hn, rfl⟩ := ih
        by_cases hx0 : x = s0
        · subst hx0; exact ⟨j - 1, n, hn, by group⟩
        · have hxe : x ∈ S.erase s0 := Finset.mem_erase.2 ⟨hx0, hx⟩
          refine ⟨j - (k x : ℤ), (s0 ^ (-j) * tp x * s0 ^ (-(-j)))⁻¹ * n,
            N.mul_mem (N.inv_mem (hcj x hxe _)) hn, ?_⟩
          simp only [tp]; group
    refine le_antisymm hle (fun x hx => ?_)
    obtain ⟨j, n, hn, rfl⟩ := hdec x
    rw [MonoidHom.mem_ker, map_mul, (MonoidHom.mem_ker).1 (hle hn), mul_one, map_zpow] at hx
    have h1 : (j : ZMod l) * a = 0 := by
      have := congrArg toAdd hx
      rwa [toAdd_zpow, toAdd_one, zsmul_eq_mul, ← ha] at this
    have h2 : (j : ZMod l) = 0 := (mul_eq_zero.1 h1).resolve_right ha0
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j l).1 h2
    rw [zpow_mul, zpow_natCast]
    exact N.mul_mem (N.zpow_mem hsl q) hn

end G
end PadicSections
