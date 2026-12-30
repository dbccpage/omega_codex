import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cartierIndexExistsUnconditional_holds (q : ℕ) : CartierIndexExistsUnconditional q := by
  intro hq l hl hlq
  have : Fact l.Prime := ⟨hl⟩
  refine ⟨fun j hj0 hjl => ?_, fun j₁ j₂ e₁ e₂ j' h₁ h₂ e1 e2 => ?_⟩
  · have hqz : (q : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hlq ((Nat.prime_dvd_prime_iff_eq hl hq).1 hd)
    have hcast : ((q * ((j : ZMod l) / q).val : ℕ) : ZMod l) = j := by
      push_cast
      rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hqz]
    have hmod : (q * ((j : ZMod l) / q).val) % l = j := by
      rw [(ZMod.natCast_eq_natCast_iff' _ _ l).1 hcast, Nat.mod_eq_of_lt hjl]
    have hlt : ((j : ZMod l) / q).val < l := ZMod.val_lt _
    generalize ((j : ZMod l) / q).val = j' at hmod hlt ⊢
    refine ⟨j', (q * j') / l, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j' with h0 | h0
      · rw [h0, mul_zero, Nat.zero_mod] at hmod
        omega
      · exact h0
    · exact hlt
    · have h3 := Nat.div_add_mod (q * j') l
      rw [hmod] at h3
      linarith [mul_comm l ((q * j') / l)]
  · have a1 : (q * j') % l = j₁ := by rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁]
    have a2 : (q * j') % l = j₂ := by rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]
    rw [← a1, ← a2]

theorem frobeniusFixedPrimeFieldUnconditional_holds (q : ℕ) : FrobeniusFixedPrimeFieldUnconditional.{u} q := by
  intro k _ _ hq c hc
  classical
  have : Fact q.Prime := ⟨hq⟩
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hroot : ∀ x : k, x ^ q = x → x ∈ (Polynomial.X ^ q - Polynomial.X : Polynomial k).roots := by
    intro x hx
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k hq.one_lt)]
    simp [hx]
  have hnat : ∀ n : ℕ, (n : k) ^ q = n := by
    intro n
    have h1 : ((n : ZMod q) ^ q : ZMod q) = n := ZMod.pow_card _
    have h2 := congrArg (ZMod.castHom (dvd_refl q) k) h1
    rwa [map_pow, map_natCast] at h2
  have hsub : (insert c ((Finset.range q).image (fun n : ℕ => (n : k)))).val ⊆
      (Polynomial.X ^ q - Polynomial.X : Polynomial k).roots := by
    intro x hx
    have hx' : x ∈ insert c ((Finset.range q).image (fun n : ℕ => (n : k))) := hx
    rcases Finset.mem_insert.1 hx' with rfl | hx''
    · exact hroot _ hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx''
      exact hroot _ (hnat n)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hq.one_lt] at hcard
  have hinj : Set.InjOn (fun n : ℕ => (n : k)) (Finset.range q) := by
    intro a ha b hb hab
    have h2 := (CharP.natCast_eq_natCast k q).1 hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have hcZ : c ∉ (Finset.range q).image (fun n : ℕ => (n : k)) := by
    intro hm
    obtain ⟨n, hn, h⟩ := Finset.mem_image.1 hm
    exact hne n (Finset.mem_range.1 hn) h.symm
  rw [Finset.card_insert_of_notMem hcZ, Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

end Z
end PadicSections
