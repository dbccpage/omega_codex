import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes

noncomputable section

namespace PadicSections
namespace G

theorem primeToPart_pow_eq_one_of_pow_compatible {M : Type} [CommMonoid M] (l : ℕ) (hl : l.Prime) (Q : ℕ → ℕ) (z : ℕ → M)
    (hQ : ∀ b, 1 ≤ b → 0 < Q b - 1 ∧ l ^ b ∣ Q b - 1)
    (hQm : ∀ b b', 1 ≤ b → b ≤ b' → Q b - 1 ∣ Q b' - 1)
    (hz : ∀ b, 1 ≤ b → z b ^ (Q b - 1) = 1)
    (hlev : ∀ b b', 1 ≤ b → b ≤ b' → z b' ^ ((Q b' - 1) / (Q b - 1)) = z b)
    (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ b, 1 ≤ b → (z b ^ N) ^ ((Q b - 1) / l ^ padicValNat l (Q b - 1)) = 1) :
    ∀ b, 1 ≤ b → z b ^ ((Q b - 1) / l ^ padicValNat l (Q b - 1)) = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  intro b hb
  obtain ⟨e, N', hN', hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show N ≠ 0 by omega) l
    hl.one_lt.ne'
  set v := padicValNat l (Q b - 1)
  set b' := max b (v + e)
  have hb' : 1 ≤ b' := le_trans hb (le_max_left _ _)
  obtain ⟨hQb, hdb⟩ := hQ b hb
  obtain ⟨hQb', hdb'⟩ := hQ b' hb'
  set V := padicValNat l (Q b' - 1)
  have hbV : b' ≤ V := (padicValNat_dvd_iff_le hQb'.ne').1 hdb'
  have hveV : v + e ≤ V := le_trans (le_max_right _ _) hbV
  set t' := (Q b' - 1) / l ^ V
  have hQ' : l ^ V * t' = Q b' - 1 := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hy1 : (z b' ^ (t' * l ^ e)) ^ N' = 1 := by
    rw [← pow_mul, mul_assoc, ← hNe, mul_comm, pow_mul]
    exact h b' hb'
  have hy2 : (z b' ^ (t' * l ^ e)) ^ (l ^ (V - e)) = 1 := by
    rw [← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), mul_comm, hQ']
    exact hz b' hb'
  have hcop : Nat.Coprime N' (l ^ (V - e)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hN').symm
  have hy : z b' ^ (t' * l ^ e) = 1 := by
    have := (pow_gcd_eq_one).2 ⟨hy1, hy2⟩
    rwa [hcop, pow_one] at this
  rw [← hlev b b' hb (le_max_left _ _), ← pow_mul,
    arith_a _ _ l v pow_padicValNat_dvd (hQm b b' hb (le_max_left _ _)) hQb hl.pos]
  have hd : V = v + (e + (V - v - e)) := by omega
  have hQ'' : l ^ v * (t' * l ^ e * l ^ (V - v - e)) = Q b' - 1 := by
    rw [← hQ']
    conv_rhs => rw [hd]
    ring
  have e1 : (Q b' - 1) / l ^ v = t' * l ^ e * l ^ (V - v - e) := by
    rw [← hQ'', Nat.mul_div_cancel_left _ (pow_pos hl.pos _)]
  rw [e1, pow_mul, hy, one_pow]

end G
end PadicSections
