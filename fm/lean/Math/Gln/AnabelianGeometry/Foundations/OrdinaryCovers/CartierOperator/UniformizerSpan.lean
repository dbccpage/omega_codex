import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cartierSpanImplication_holds (q : ℕ) : CartierSpanImplication.{u} q := by
  intro hDef hEx hFZ k F _ _ _ _ _ hq hFF VV hVV V t ht N ω hω a ha hz
  obtain ⟨C, hC⟩ := hDef k F hq hFF V t ht
  obtain ⟨hstab, hinj⟩ := hVV C hC
  have hit : ∀ n : ℕ, ∃ a' : ℕ → k, IsFormSer V t ((⇑C)^[n] ω) a' ∧
      ∀ i, a' i ^ (q ^ n) = a (q ^ n * (i + 1) - 1) := by
    intro n
    induction n with
    | zero => exact ⟨a, ha, fun i => by simp⟩
    | succ n ih =>
      obtain ⟨a', h1, h2⟩ := ih
      obtain ⟨b, hb1, hb2⟩ := hEx k F hq hFF C hC V t ht _ a' h1
      refine ⟨b, by rw [Function.iterate_succ_apply']; exact hb1, fun i => ?_⟩
      have hpos : 1 ≤ q * (i + 1) :=
        Nat.one_le_iff_ne_zero.2 (mul_ne_zero hq.ne_zero (Nat.succ_ne_zero i))
      rw [pow_succ', pow_mul, hb2, h2, Nat.sub_add_cancel hpos,
        show q ^ n * (q * (i + 1)) = q * q ^ n * (i + 1) by ring]
  obtain ⟨a', h1, h2⟩ := hit N
  have hzero : (⇑C)^[N] ω = 0 := by
    refine hFZ k F hq hFF V t ht _ a' h1 fun i => ?_
    have hpos : 1 ≤ q ^ N * (i + 1) :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (Nat.succ_ne_zero i))
    have e := h2 i
    rw [hz _ (by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right _ _)] at e
    exact pow_eq_zero_iff (pow_ne_zero _ hq.ne_zero) |>.1 e
  have down : ∀ (n : ℕ) (x : KaehlerDifferential k F), x ∈ VV → (⇑C)^[n] x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x _ h; simpa using h
    | succ n ih =>
      intro x hx h
      rw [Function.iterate_succ_apply] at h
      exact hinj x hx (ih _ (hstab x hx) h)
  exact down N ω hω hzero

end Z
end PadicSections
