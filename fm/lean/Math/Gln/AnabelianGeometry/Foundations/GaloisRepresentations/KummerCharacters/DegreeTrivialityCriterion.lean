import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.DegreePowerLevels

namespace PadicSections
namespace G

theorem forall_pow_div_padicValNat_eq_one_iff {M : Type} [Monoid M] {l : ℕ} (hl : l.Prime) (ch : ℕ → M) (A : ℕ → ℕ)
    (hdvd : ∀ b b', b ≤ b' → A b ∣ A b') (hlA : ∀ b, l ^ b ∣ A b)
    (hlev : ∀ b b', 1 ≤ b → b ≤ b' → ch b' ^ (A b' / A b) = ch b) :
    (∀ b, 1 ≤ b → ch b ^ (A b / l ^ padicValNat l (A b)) = 1) ↔
      (∀ c, 1 ≤ c → ch c ^ (A c / l ^ c) = 1) := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hl0 : 0 < l := hl.pos
  constructor
  · intro h c hc
    rcases Nat.eq_zero_or_pos (A c) with h0 | h0
    · rw [h0, Nat.zero_div, pow_zero]
    · have hv : c ≤ padicValNat l (A c) := (padicValNat_dvd_iff_le h0.ne').1 (hlA c)
      refine pow_eq_one_of_pow_eq_one_of_dvd (h c hc) ?_
      obtain ⟨r, hr⟩ := pow_padicValNat_dvd (p := l) (n := A c)
      set v := padicValNat l (A c)
      have hlv : 0 < l ^ v := pow_pos hl0 v
      have hlc : 0 < l ^ c := pow_pos hl0 c
      have e1 : A c / l ^ v = r := by rw [hr]; exact Nat.mul_div_cancel_left r hlv
      have e2 : A c / l ^ c = l ^ (v - c) * r := by
        rw [hr, show l ^ v = l ^ c * l ^ (v - c) by rw [← pow_add, Nat.add_sub_cancel' hv], mul_assoc]
        exact Nat.mul_div_cancel_left _ hlc
      rw [e1, e2]
      exact Dvd.intro_left _ rfl
  · intro h b hb
    rcases Nat.eq_zero_or_pos (A b) with h0 | h0
    · rw [h0, Nat.zero_div, pow_zero]
    · set v := padicValNat l (A b) with hvdef
      have hb' : 1 ≤ b + v := le_trans hb (Nat.le_add_right b v)
      have key := h (b + v) hb'
      rw [← hlev b (b + v) hb (Nat.le_add_right b v), ← pow_mul]
      obtain ⟨e, he⟩ := hdvd b (b + v) (Nat.le_add_right b v)
      obtain ⟨r, hr⟩ := pow_padicValNat_dvd (p := l) (n := A b)
      obtain ⟨s, hs⟩ := hlA (b + v)
      rw [← hvdef] at hr
      have hlv : 0 < l ^ v := pow_pos hl0 v
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h1 | h1
        · rw [h1, mul_zero] at hr; omega
        · exact h1
      have e1 : A (b + v) / A b = e := by rw [he]; exact Nat.mul_div_cancel_left e h0
      have e2 : A b / l ^ v = r := by rw [hr]; exact Nat.mul_div_cancel_left r hlv
      have e3 : A (b + v) / l ^ (b + v) = s := by
        rw [hs]; exact Nat.mul_div_cancel_left s (pow_pos hl0 _)
      rw [e3] at key
      have e4 : e * r = s * l ^ b := by
        apply Nat.eq_of_mul_eq_mul_left hlv
        calc l ^ v * (e * r) = l ^ v * r * e := by ring
          _ = A (b + v) := by rw [← hr, he]
          _ = l ^ (b + v) * s := hs
          _ = l ^ v * (s * l ^ b) := by rw [pow_add]; ring
      rw [e1, e2, e4, pow_mul, key, one_pow]

end G
end PadicSections
