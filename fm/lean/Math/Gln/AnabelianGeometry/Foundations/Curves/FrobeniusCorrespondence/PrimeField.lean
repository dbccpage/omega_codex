import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_natCast_of_pow_char_eq {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] (y : F)
    (hy : y ^ p = y) : ∃ n : ℕ, y = n := by
  classical
  by_contra hne
  push Not at hne
  set P : Polynomial F := Polynomial.X ^ p - Polynomial.X with hPdef
  have hp2 := hp.out.two_le
  have hdeg : P.natDegree = p := by
    rw [hPdef, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      simp; omega
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hroot : ∀ z : F, z ^ p = z → z ∈ P.roots := by
    intro z hz
    rw [Polynomial.mem_roots hP0]
    simp [hPdef, hz]
  set T : Finset F := (Finset.univ : Finset (ZMod p)).image (ZMod.castHom (dvd_refl p) F) with hT
  have hTc : T.card = p := by
    rw [hT, Finset.card_image_of_injective _ (ZMod.castHom (dvd_refl p) F).injective, Finset.card_univ,
      ZMod.card]
  have hyT : y ∉ T := by
    intro h
    rw [hT, Finset.mem_image] at h
    obtain ⟨k, -, hk⟩ := h
    apply hne k.val
    rw [← hk, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hsub : insert y T ⊆ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hroot _ hy
    · rw [hT, Finset.mem_image] at hz
      obtain ⟨k, -, rfl⟩ := hz
      apply hroot
      rw [← map_pow, ZMod.pow_card]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyT, hTc] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  omega

end G
end PadicSections

end
