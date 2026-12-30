import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Integrality.Lemmas

noncomputable section
namespace FiniteCoverTheory.Isolation.Integers
open Set Real
variable {P L j n : ℕ} [NeZero P] {s g ε η : ℝ}

abbrev digits (P : ℕ) [NeZero P] (L j : ℕ) : ReadingData := .word (P ^ (L - j)) (P ^ L : ℕ)

theorem cap_digits (h : j ≤ L) : (digits P L j).cap = (L - j) * log P := by simp [h]

theorem isChain_digits {δ : ℝ} (pos : 0 < L * log P) (le : 8 * (L * log P) ≤ n) (l : 4 * 2 ^ (-(n / 2 : ℝ)) ≤ δ * (digits P L 0).cap) :
    IsChain (digits P L) L n δ := by
  have p := NeZero.pos P
  have top : ((P ^ L : ℕ) : ℝ) ≤ 2 ^ (n / 4 : ℝ) := by
    rw [le_rpow_iff_log_le (by positivity) two_pos, Nat.cast_pow, log_pow]
    nlinarith [one_sub_inv_le_log_of_pos (two_pos (α := ℝ))]
  refine ⟨by simpa using pos, by simp; linarith, by simp, fun j _ => ReadingData.tame_word ⟨mod_cast Nat.one_le_pow _ _ p, top⟩,
    fun j _ => ReadingData.full_word ⟨mod_cast Nat.pow_le_pow_right p (by omega), top⟩ l, fun j _ x y e => funext fun i => ?_⟩
  exact (ZMod.intCast_eq_intCast_iff ..).2 (((ZMod.intCast_eq_intCast_iff ..).1 (congrFun e i)).of_dvd
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow P (by omega))))

theorem sharp_digits {m : ℤ} (h : |s * g - m / P ^ L| ≤ ε) (pos : 0 ≤ η) (small : P ^ (L + 1) * ε ≤ min (1 / 4) (η ^ 2)) :
    (digits P L j).Sharp η (range (Push.times P s).u) g ∧
    ∀ x : Unit → Fin P, (digits P L j).shift ((Push.times P s).u x * g) = fun _ => (((x () : ℕ) * m : ℤ) : ZMod (P ^ (L - j))) := by
  have p := NeZero.pos P
  have e := (abs_nonneg _).trans h
  have near (x : Fin P) : |(P ^ L : ℕ) * ((x : ℕ) * s * g) - ((x : ℕ) * m : ℤ)| ≤ P ^ (L + 1) * ε := calc
    _ = |P ^ L * (x : ℕ) * (s * g - m / P ^ L)| := by push_cast; congr 1; field_simp
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by positivity), pow_succ]; gcongr; exact x.2.le
  have eq (x : Fin P) : round ((P ^ L : ℕ) * ((x : ℕ) * s * g)) = (x : ℕ) * m := by
    have := abs_le.1 ((near x).trans (small.trans (min_le_left ..)))
    rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith
  refine ⟨⟨P ^ (L + 1) * ε, by positivity, ?_, ?_⟩, fun x => funext fun _ => congrArg Int.cast (eq (x ()))⟩
  · change ((1 : ℕ) : ℝ) * _ ≤ _
    rw [Nat.cast_one, one_mul]; exact sqrt_le_iff.2 ⟨pos, small.trans (min_le_right ..)⟩
  · rintro _ ⟨x, rfl⟩ _
    have := near (x ()); rwa [← eq] at this

theorem silent_digits (le : j ≤ L) (h : ∃ m : ℤ, |s * g - m / P ^ j| ≤ ε) (pos : 0 ≤ η) (small : P ^ (L + 1) * ε ≤ min (1 / 4) (η ^ 2)) :
    (digits P L j).Silent η (range (Push.times P s).u) g := by
  have p := NeZero.pos P
  obtain ⟨m, h⟩ := h
  obtain ⟨sharp, eq⟩ := sharp_digits (j := j) (s := s) (g := g) (m := m * (P ^ (L - j) : ℕ))
    (by convert h using 3; push_cast; rw [← pow_sub_mul_pow (P : ℝ) le]; field_simp) pos small
  refine ⟨sharp, le_trans ?_ (one_le_exp pos)⟩
  rw [Nat.cast_le_one, ncard_le_one_iff]
  rintro _ _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine (eq x).trans (.trans ?_ (eq y).symm)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]; rfl

theorem audible_digits (lt : j < L) (h : NearInt ε (s * g - ((P : ℝ) ^ (j + 1))⁻¹)) (pos : 0 ≤ η) (small : P ^ (L + 1) * ε ≤ min (1 / 4) (η ^ 2)) :
    (digits P L j).Audible η (.times P s) g := by
  have p := NeZero.pos P
  obtain ⟨m, h⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, L = j + (i + 1) := ⟨L - j - 1, by omega⟩
  obtain ⟨sharp, eq⟩ := sharp_digits (j := j) (s := s) (g := g) (m := m * P ^ (j + (i + 1)) + P ^ i)
    (by convert h using 2; push_cast; field_simp; ring) pos small
  refine ⟨sharp, fun (x y : Unit → Fin P) e => funext fun _ => Fin.ext (Nat.ModEq.eq_of_lt_of_lt ?_ (x ()).2 (y ()).2)⟩
  obtain ⟨c, d⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun ((eq x).symm.trans (e.trans (eq y))) ())
  refine Nat.modEq_iff_dvd.2 ⟨c - ((y () : ℕ) - (x () : ℕ)) * m * P ^ j, mul_left_cancel₀ (a := (P : ℤ) ^ i) (by positivity) ?_⟩
  rw [Nat.add_sub_cancel_left] at d; push_cast at d
  linear_combination d

end FiniteCoverTheory.Isolation.Integers
