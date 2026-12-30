import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Defs

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter

theorem Comb.Bounded.six_le {c : Comb} {Q : ℝ} (h : c.Bounded Q) : 6 ≤ Q := by
  have : (2 : ℝ) ≤ c.b := mod_cast c.two_le
  linarith [h.b]

theorem Comb.Bounded.weaken {c : Comb} {Q Q' : ℝ} (h : c.Bounded Q) (l : Q ≤ Q') : c.Bounded Q' :=
  have i : Q'⁻¹ ≤ Q⁻¹ := inv_anti₀ (by linarith [h.six_le]) l
  ⟨h.b.trans l, h.J.trans l, i.trans h.ℓ, fun j => ⟨i.trans (h.h j).1, (h.h j).2.trans l⟩, fun j => (h.ξ j).trans l⟩

theorem Comb.regular_bounded_pow {b : ℕ} (hb : 2 ≤ b) {s Q : ℝ} (hs : 0 < s) (bQ : b ≤ Q) (sQ : s⁻¹ ≤ Q) (eQ : exp (b ^ 8 * s) ≤ Q) :
    (regular hb hs).Bounded (Q ^ 9) := by
  have b2 : (2 : ℝ) ≤ b := mod_cast hb
  have Q2 : 2 ≤ Q := b2.trans bQ
  have Q0 : 0 < Q := by linarith
  have up {i : ℕ} (h : i ≤ 9) : Q ^ i ≤ Q ^ 9 := pow_le_pow_right₀ (by linarith) h
  have m : Q⁻¹ ≤ min s 1 := le_min (inv_le_of_inv_le₀ hs sQ) (inv_le_one_of_one_le₀ (by linarith))
  have m0 := lt_min hs one_pos
  refine ⟨le_trans ?_ (up (i := 3) (by norm_num)), le_trans ?_ (up (i := 8) (by norm_num)), ?_, fun i => ⟨?_, ?_⟩, fun i => ?_⟩ <;> dsimp only [regular]
  · nlinarith [mul_nonneg (sub_nonneg.2 Q2) Q0.le, mul_nonneg (sub_nonneg.2 Q2) (sq_nonneg Q)]
  · push_cast; gcongr
  · rw [pow_succ, mul_inv, toleranceBound]; gcongr
  · refine (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))).trans ((one_le_div m0).2 ?_)
    linarith [min_le_right s 1]
  · refine le_trans ?_ (up (i := 3) (by norm_num))
    calc _ ≤ Q * Q / Q⁻¹ := by gcongr
      _ = _ := by field_simp
  · refine le_trans (le_trans ?_ eQ) (by simpa using up (i := 1))
    rw [abs_of_nonneg (by positivity)]; gcongr
    exact_mod_cast i.2.le

namespace ReadingData
variable {k : ReadingData} {η η' g : ℝ} {A A' : Set ℝ} {n n' : ℕ}

theorem zero_le_cap (k : ReadingData) : 0 ≤ k.cap := mul_nonneg (by positivity) (log_natCast_nonneg _)

theorem Sharp.weaken (h : k.Sharp η A g) (l : η ≤ η') (s : A' ⊆ A) : k.Sharp η' A' g :=
  let ⟨ε, p, a, b⟩ := h
  ⟨ε, p, a.trans l, fun u m => b u (s m)⟩

theorem Silent.weaken (h : k.Silent η A g) (l : η ≤ η') (s : A' ⊆ A) : k.Silent η' A' g :=
  ⟨h.sharp.weaken l s, le_trans (Nat.cast_le.2 (ncard_le_ncard (image_mono s) (toFinite _))) (h.few.trans (exp_le_exp.2 l))⟩

theorem Audible.weaken {u} (h : k.Audible η u g) (l : η ≤ η') : k.Audible η' u g := ⟨h.sharp.weaken l subset_rfl, h.injective⟩

theorem Full.weaken (h : k.Full n η) (l : η ≤ η') : k.Full n η' := fun x c m y => (h x c m y).trans (by gcongr)

def none : ReadingData := { ι := Empty, B := 1, pos := one_pos, β := Empty.elim }

@[simp] theorem cap_none : none.cap = 0 := by simp [cap, none]

theorem silent_none (h : 0 ≤ η) : none.Silent η A g := by
  have : IsEmpty none.ι := inferInstanceAs (IsEmpty Empty)
  exact ⟨⟨0, le_rfl, by simpa, by simp⟩, le_trans (mod_cast ncard_le_one_of_subsingleton _) (one_le_exp h)⟩

end ReadingData

theorem Setting.isolated_one {Z : Flow} (S : Setting Z) {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 < s) {k : ReadingData} {n : ℕ} {Q : ℝ}
    (cap : k.cap ∈ Ioc 0 (n : ℝ)) (tame : k.Tame n) (strong : S.C / b ≤ S.strength (.regular hb hs) k n) (Cb : S.C ≤ b) (bn : b ^ S.C ≤ 2 ^ n)
    (bQ : b ≤ Q) (sQ : s⁻¹ ≤ Q) (eQ : exp (b ^ 8 * s) ≤ Q) (Qn : S.C * S.a * log Q ≤ n) (long : S.a = 0 ∨ n ≤ Q ∨ k.IsLong n (Q ^ S.C))
    (T : Finset Nat.Primes)
    (h : ∀ p ∈ T, p ∈ S.Λ.good ∧ ∃ z, S.Λ.IsPower p z ∧ S.C * S.a * Z.pos z ≤ n ∧ ∃ u : Push, u.entropy = k.cap ∧ (∀ x, |u.u x| ≤ 2 ^ (n / 2 : ℝ)) ∧
      (S.a = 0 ∨ n ≤ Q ∨ u.IsLong n (Q ^ S.C)) ∧ k.Audible (toleranceBound b * k.cap) u (S.f z) ∧
      ∃ E : Finset Nat.Primes, (∑ q ∈ E, log q / q ≤ toleranceBound b * min s 1 ∨ E.card ≤ 2 * exp (Z.pos z / 2)) ∧
        ∀ q ∉ E, Z.pos z - log q ∈ Icc (s / 2) (b ^ 8 * s) → ∀ g ∈ S.values q, k.Silent (toleranceBound b * k.cap) (range u.u) g) :
    ∑ p ∈ T, log p ≤ Q ^ S.C := by
  have z : 0 ≤ toleranceBound b * k.cap := mul_nonneg (tolerance_pos₂ (by omega)).le cap.1.le
  refine S.rules.proposition74 hb hs (k := fun j => if j = 0 then k else .none) (L := 1) ⟨cap.1, cap.2, by simp, fun j _ => ?_, ?_, ?_⟩
    (by simpa using strong) Cb bn bQ sQ eQ Qn (by simpa using long) T fun p m => ?_
  · split
    exacts [tame, fun l => l.elim]
  · rintro j ⟨_, _⟩; omega
  · intro j _ x y _; rw [ite_eq_right (by omega)]; exact funext fun l => l.elim
  obtain ⟨good, y, w, l, u, e, small, lo, au, E, few, si⟩ := h p m
  refine ⟨good, y, w, l, fun j hj => ⟨u, ?_, lo⟩⟩
  obtain rfl : j = 0 := by omega
  show Isolates _ _ _ _ _ (toleranceBound b * k.cap) k .none _ _
  refine ⟨by simpa, small, au, ReadingData.silent_none z, E, few, fun q m r => ?_, fun q m _ => ?_⟩ <;> obtain ⟨g, v, no⟩ := S.mem_loud_iff_exists_not_silent.1 m
  · by_contra c; exact no (si q c r g v)
  · exact (no (ReadingData.silent_none z)).elim

end FiniteCoverTheory.Isolation
