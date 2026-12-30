import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.CeilingMapStatements

namespace PadicSections
namespace G
namespace Hzk

private def ceilSubDivNat (R : ℕ) (o : ℤ) (be : ℤ) : ℤ := ⌈((be - o : ℤ) : ℚ) / R⌉

private lemma ceilSubDiv_le_iff (R : ℕ) (o b c : ℤ) (hR : 0 < R) :
    ceilSubDivNat R o b ≤ c ↔ b - o ≤ c * R := by
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR
  unfold ceilSubDivNat
  rw [Int.ceil_le, div_le_iff₀ hRq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

private lemma lt_ceilSubDiv_iff (R : ℕ) (o b c : ℤ) (hR : 0 < R) :
    c < ceilSubDivNat R o b ↔ c * R < b - o := by
  have hRq : (0 : ℚ) < R := by exact_mod_cast hR
  unfold ceilSubDivNat
  rw [Int.lt_ceil, lt_div_iff₀ hRq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

private lemma ceilSubDiv_eq_self_iff (R : ℕ) (o b : ℤ) (hR : 0 < R) :
    ceilSubDivNat R o b = b ↔ (-o ≤ ((R : ℤ) - 1) * b ∧ ((R : ℤ) - 1) * b < R - o) := by
  have e : ceilSubDivNat R o b = b ↔ (ceilSubDivNat R o b ≤ b ∧ b - 1 < ceilSubDivNat R o b) := by
    constructor
    · intro h; omega
    · intro h; omega
  rw [e, ceilSubDiv_le_iff R o b b hR, lt_ceilSubDiv_iff R o b (b - 1) hR]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem D3_holds : D3 := by
  intro R o hR hdiv
  have hR0 : 0 < R := by omega
  have hR1 : (1 : ℤ) ≤ (R : ℤ) - 1 := by
    have : (2 : ℤ) ≤ R := by exact_mod_cast hR
    linarith
  show ∃ b₀ : ℤ, ceilSubDivNat R o b₀ = b₀ ∧ (∀ b, ceilSubDivNat R o b = b → b = b₀) ∧
      ∀ be : ℤ, ∃ N : ℕ, (ceilSubDivNat R o)^[N] be = b₀
  set m : ℤ := (R : ℤ) - 1 with hm
  set b₀ : ℤ := -(o / m) with hb₀
  have hmpos : 0 < m := by linarith
  have hq : m * (o / m) + o % m = o := Int.mul_ediv_add_emod o m
  have hr0 := Int.emod_nonneg o (ne_of_gt hmpos)
  have hr1 := Int.emod_lt_of_pos o hmpos
  have hfix0 : ceilSubDivNat R o b₀ = b₀ := by
    rw [ceilSubDiv_eq_self_iff R o b₀ hR0]
    constructor <;> nlinarith
  obtain ⟨hw1, hw2⟩ := (ceilSubDiv_eq_self_iff R o b₀ hR0).1 hfix0
  have key_up : ∀ b, b₀ < b → R - o ≤ m * b := by
    intro b hb
    have h1 : m * 1 ≤ m * (b - b₀) := mul_le_mul_of_nonneg_left (by omega) hmpos.le
    rcases lt_or_eq_of_le (show R - 1 - o ≤ m * b by nlinarith) with h | h
    · linarith
    · exact absurd ⟨1 - b, by linear_combination -h⟩ hdiv
  have key_dn : ∀ b, b < b₀ → m * b < -o := by
    intro b hb
    have h1 : m * 1 ≤ m * (b₀ - b) := mul_le_mul_of_nonneg_left (by omega) hmpos.le
    rcases lt_or_eq_of_le (show m * b ≤ -o by nlinarith) with h | h
    · exact h
    · exact absurd ⟨-b, by linear_combination h⟩ hdiv
  refine ⟨b₀, hfix0, ?_, ?_⟩
  · intro b hb
    obtain ⟨h1, h2⟩ := (ceilSubDiv_eq_self_iff R o b hR0).1 hb
    rcases lt_trichotomy b b₀ with h | h | h
    · have := key_dn b h; linarith
    · exact h
    · have := key_up b h; linarith
  ·
    have step : ∀ b, b ≠ b₀ → (ceilSubDivNat R o b - b₀).natAbs < (b - b₀).natAbs := by
      intro b hb
      rcases lt_or_gt_of_ne hb with h | h
      · have hk := key_dn b h
        have a1 : b < ceilSubDivNat R o b := (lt_ceilSubDiv_iff R o b b hR0).2 (by nlinarith)
        have a2 : ceilSubDivNat R o b ≤ b₀ := (ceilSubDiv_le_iff R o b b₀ hR0).2 (by nlinarith)
        omega
      · have hk := key_up b h
        have a1 : ceilSubDivNat R o b ≤ b - 1 := (ceilSubDiv_le_iff R o b (b - 1) hR0).2 (by nlinarith)
        have a2 : b₀ - 1 < ceilSubDivNat R o b := (lt_ceilSubDiv_iff R o b (b₀ - 1) hR0).2 (by nlinarith)
        omega
    have main : ∀ n : ℕ, ∀ b, (b - b₀).natAbs = n → ∃ N : ℕ, (ceilSubDivNat R o)^[N] b = b₀ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro b hn
        by_cases hb : b = b₀
        · exact ⟨0, hb⟩
        · obtain ⟨N, hN⟩ := ih _ (hn ▸ step b hb) (ceilSubDivNat R o b) rfl
          exact ⟨N + 1, by rw [Function.iterate_succ_apply]; exact hN⟩
    intro be
    exact main _ be rfl

end Hzk
end G
end PadicSections
