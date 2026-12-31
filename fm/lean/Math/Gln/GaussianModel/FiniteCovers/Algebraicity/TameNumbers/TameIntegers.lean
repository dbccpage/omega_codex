import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameSums

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index

variable {I : Index} {X : Type*} [Plots I X]

namespace Index
variable {u v : I → ℤ}

theorem log_div_le {i : I} {a : ℤ} {r : ℝ} (h : |(a : ℝ)| ≤ Real.exp (r * I.U i)) : Real.log a / I.U i ≤ max r 0 := by
  rcases eq_or_ne a 0 with rfl | n
  · simp
  · exact le_max_of_le_left (by rwa [div_le_iff₀ (I.U_pos i), ← Real.log_abs, Real.log_le_iff_le_exp (by positivity)])

theorem short_iff : I.Short u ↔ ∃ t, I.Tame t ∧ ∀ᶠ i in I.𝒰, |(u i : ℝ)| ≤ Real.exp (t i * I.U i) := by
  refine ⟨fun h => ⟨_, h, .of_forall fun i => ?_⟩, fun ⟨t, h, k⟩ => .of_log_le (h.max (I.tame_const 0)) (k.mono fun _ => log_div_le)⟩
  rw [div_mul_cancel₀ _ (I.U_pos i).ne', ← Real.log_abs]
  exact Real.le_exp_log _

theorem Short.abs (h : I.Short u) : I.Short fun i => |u i| := h.mono (by simp)
theorem Short.sub (h : I.Short u) (k : I.Short v) : I.Short fun i => u i - v i := h.add k.neg

theorem Tame.short (h : I.Tame fun i => u i) : I.Short u :=
  .of_log_le h.abs.div_U.tame <| .of_forall fun i =>
    div_le_div_of_nonneg_right ((Real.log_abs _).ge.trans (Real.log_le_self (abs_nonneg _))) (I.U_pos i).le

namespace Z
variable {M N D : I.Z} {t : I.K}

theorem short (N : I.Z) : I.Short N.out := (Exists.choose_spec (Subtype.property N)).2

theorem eq_iff_out : M = N ↔ ∀ᶠ i in I.𝒰, M.out i = N.out i :=
  ⟨fun e => by simp [e], fun e => Subtype.ext (M.coe_out.symm.trans ((Germ.coe_eq.2 e).trans N.coe_out))⟩

theorem out_intCast (I : Index) (k : ℤ) : ∀ᶠ i in I.𝒰, (k : I.Z).out i = k := Germ.coe_eq.1 (coe_out (k : I.Z))
theorem out_zero (I : Index) : ∀ᶠ i in I.𝒰, (0 : I.Z).out i = 0 := Germ.coe_eq.1 (coe_out (0 : I.Z))
theorem out_one (I : Index) : ∀ᶠ i in I.𝒰, (1 : I.Z).out i = 1 := Germ.coe_eq.1 (coe_out (1 : I.Z))

theorem out_add (M N : I.Z) : ∀ᶠ i in I.𝒰, (M + N).out i = M.out i + N.out i :=
  Germ.coe_eq.1 ((M + N).coe_out.trans congr($M.coe_out + $N.coe_out).symm)

theorem out_sub (M N : I.Z) : ∀ᶠ i in I.𝒰, (M - N).out i = M.out i - N.out i :=
  Germ.coe_eq.1 ((M - N).coe_out.trans congr($M.coe_out - $N.coe_out).symm)

theorem out_mul (M N : I.Z) : ∀ᶠ i in I.𝒰, (M * N).out i = M.out i * N.out i :=
  Germ.coe_eq.1 ((M * N).coe_out.trans congr($M.coe_out * $N.coe_out).symm)

theorem out_neg (N : I.Z) : ∀ᶠ i in I.𝒰, (-N).out i = -N.out i :=
  Germ.coe_eq.1 ((-N).coe_out.trans congr(-$N.coe_out).symm)

theorem out_pow (N : I.Z) (k : ℕ) : ∀ᶠ i in I.𝒰, (N ^ k).out i = N.out i ^ k :=
  Germ.coe_eq.1 ((N ^ k).coe_out.trans congr($N.coe_out ^ k).symm)

theorem eq_zero_iff : N = 0 ↔ ∀ᶠ i in I.𝒰, N.out i = 0 :=
  eq_iff_out.trans (eventually_congr ((out_zero I).mono fun _ e => by rw [e]))

theorem ne_zero_iff : N ≠ 0 ↔ ∀ᶠ i in I.𝒰, N.out i ≠ 0 := eq_zero_iff.not.trans Ultrafilter.eventually_not.symm

theorem dvd_iff_out : M ∣ N ↔ ∀ᶠ i in I.𝒰, M.out i ∣ N.out i := by
  refine ⟨fun ⟨D, e⟩ => e ▸ (M.out_mul D).mono fun _ k => ⟨_, k⟩, fun h => ⟨mk fun i => N.out i / M.out i, eq_iff_out.2 ?_⟩⟩
  filter_upwards [h, M.out_mul (mk fun i => N.out i / M.out i),
    out_mk (N.short.mono (.of_forall fun i => Int.abs_ediv_le_abs (N.out i) (M.out i)))] with i d a b
  rw [a, b, Int.mul_ediv_cancel' d]

instance instCharZero : CharZero I.Z := ⟨fun a b e => by
  obtain ⟨i, h, k⟩ := ((out_intCast I a).and (out_intCast I b)).exists
  simp_all⟩

instance instIsDomain : IsDomain I.Z :=
  have : NoZeroDivisors I.Z := ⟨fun {M N} e => (Ultrafilter.eventually_or.1 <|
    ((M.out_mul N).and (eq_zero_iff.1 e)).mono fun _ k => mul_eq_zero.1 (k.1.symm.trans k.2)).imp eq_zero_iff.2 eq_zero_iff.2⟩
  NoZeroDivisors.to_isDomain _

theorem is_size (N : I.Z) : I.IsTameRepresentative (fun i => Real.log (N.out i) / I.U i) N.size := Tame.is N.short

theorem is_size_of {u : I → ℤ} (e : ∀ᶠ i in I.𝒰, N.out i = u i) : I.IsTameRepresentative (fun i => Real.log (u i) / I.U i) N.size :=
  N.is_size.congr (e.mono fun _ k => by rw [k])

theorem size_le_size (h : ∀ᶠ i in I.𝒰, |M.out i| ≤ |N.out i|) : M.size ≤ N.size :=
  M.is_size.le N.is_size (h.mono fun i k => div_le_div_of_nonneg_right (log_int_le k) (I.U_pos i).le)

@[simp] theorem size_intCast (k : ℤ) : (k : I.Z).size = 0 :=
  (is_size_of (out_intCast I k)).eq.symm.trans (is_zero_iff.2 (I.tame_const _).div_U).eq

@[simp] theorem size_natCast (k : ℕ) : (k : I.Z).size = 0 := Int.cast_natCast (R := I.Z) k ▸ size_intCast _
@[simp] theorem size_zero : (0 : I.Z).size = 0 := Int.cast_zero (R := I.Z) ▸ size_intCast _
@[simp] theorem size_one : (1 : I.Z).size = 0 := Int.cast_one (R := I.Z) ▸ size_intCast _

@[simp, bound] theorem size_nonneg (N : I.Z) : 0 ≤ N.size :=
  I.is_zero.le N.is_size (.of_forall fun i => div_nonneg (Real.log_intCast_nonneg _) (I.U_pos i).le)

@[simp] theorem size_neg (N : I.Z) : (-N).size = N.size := (is_size_of N.out_neg).unique N.is_size (by simp)

theorem size_mul (hM : M ≠ 0) (hN : N ≠ 0) : (M * N).size = M.size + N.size :=
  (is_size_of (M.out_mul N)).unique (M.is_size.add N.is_size) <|
    ((ne_zero_iff.1 hM).and (ne_zero_iff.1 hN)).mono fun _ k => by simp [Real.log_mul, k, add_div]

theorem size_mul_le (M N : I.Z) : (M * N).size ≤ M.size + N.size := by
  by_cases h : M * N = 0
  · simpa [h] using add_nonneg M.size_nonneg N.size_nonneg
  · exact (size_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).le

@[simp] theorem size_pow (N : I.Z) (k : ℕ) : (N ^ k).size = k * N.size :=
  (is_size_of (N.out_pow k)).unique ((I.is_natCast k).mul N.is_size) (by simp [mul_div_assoc])

theorem size_add_le (hM : M.size ≤ t) (hN : N.size ≤ t) : (M + N).size ≤ t := by
  have two (D : I.Z) (h : ∀ᶠ i in I.𝒰, |(M + N).out i| ≤ |2 * D.out i|) : (M + N).size ≤ D.size := by
    refine (size_le_size ?_).trans ((size_mul_le (2 : ℤ) D).trans_eq (by rw [size_intCast, zero_add]))
    filter_upwards [h, out_mul (2 : ℤ) D, out_intCast I 2] with i h a b using by rwa [a, b]
  exact (Ultrafilter.eventually_or.1 ((M.out_add N).mono fun i e => by grind)).elim (two M · |>.trans hM) (two N · |>.trans hN)

theorem size_sub_le (hM : M.size ≤ t) (hN : N.size ≤ t) : (M - N).size ≤ t :=
  sub_eq_add_neg M N ▸ size_add_le hM (by simpa)

theorem size_le_of_dvd (h : M ∣ N) (hN : N ≠ 0) : M.size ≤ N.size := by
  obtain ⟨D, rfl⟩ := h
  simp [size_mul (left_ne_zero_of_mul hN) (right_ne_zero_of_mul hN)]

theorem size_le_of_abs_le {r : I → ℝ} (s : I.IsTameRepresentative r t) (pos : 0 ≤ t) (h : ∀ᶠ i in I.𝒰, |(N.out i : ℝ)| ≤ Real.exp (r i * I.U i)) :
    N.size ≤ t :=
  max_eq_left pos ▸ N.is_size.le (s.max I.is_zero) (h.mono fun _ => log_div_le)

theorem abs_lt_of_size_lt {r : I → ℝ} (s : I.IsTameRepresentative r t) (h : N.size < t) :
    ∀ᶠ i in I.𝒰, |(N.out i : ℝ)| < Real.exp (r i * I.U i) :=
  (N.is_size.eventually_lt s h).mono fun i k => (Real.le_exp_log _).trans_lt (by simpa [div_lt_iff₀ (I.U_pos i)] using k)

theorem exists_family {t' : I.K} (pos : 0 ≤ t) (lt : t < t') :
    ∃ s : Family I.Z, (∀ N : I.Z, N.size ≤ t → N ∈ s) ∧ ∀ N ∈ s, N.size ≤ t' := by
  let B (i) : ℕ := ⌊Real.exp (t'.out i * I.U i)⌋₊
  have mem {i} {k : ℤ} : k ∈ Finset.Icc (-B i : ℤ) (B i) ↔ |(k : ℝ)| ≤ Real.exp (t'.out i * I.U i) := by
    rw [Finset.mem_Icc, ← abs_le, Int.natCast_floor_eq_floor (Real.exp_nonneg _), Int.le_floor, Int.cast_abs]
  have (i : I) : Nonempty (Finset.Icc (-B i : ℤ) (B i)) := ⟨0, by simp⟩
  have e (j : ∀ i, Finset.Icc (-B i : ℤ) (B i)) :=
    out_mk (N := fun i => j i) (short_iff.2 ⟨_, t'.is_out.tame, .of_forall fun i => mem.1 (j i).2⟩)
  refine ⟨⟨fun i => Finset.Icc (-B i : ℤ) (B i), fun j => mk fun i => j i, fun _ j => j, e⟩, fun N le => ?_, ?_⟩
  · obtain ⟨j, h⟩ := (I.eventually_exists (Q := fun i (j : Finset.Icc (-B i : ℤ) (B i)) => j = N.out i)).1 <|
      (abs_lt_of_size_lt t'.is_out (le.trans_lt lt)).mono fun i k => ⟨⟨_, mem.2 k.le⟩, rfl⟩
    exact ⟨j, eq_iff_out.2 (EventuallyEq.trans (e j) h)⟩
  · rintro _ ⟨j, rfl⟩
    exact size_le_of_abs_le t'.is_out (pos.trans lt.le) ((e j).mono fun i k => mem.1 (k ▸ (j i).2))

def quo (M N : I.Z) : I.Z := mk fun i => (M.out i).tdiv (N.out i)
def rem (M N : I.Z) : I.Z := M - N * M.quo N
def gcd (M N : I.Z) : I.Z := mk fun i => (M.out i).gcd (N.out i)

theorem out_quo (M N : I.Z) : ∀ᶠ i in I.𝒰, (M.quo N).out i = (M.out i).tdiv (N.out i) :=
  out_mk <| M.short.mono <| .of_forall fun i => by
    simpa only [Int.abs_eq_natAbs, Nat.cast_le] using Int.natAbs_tdiv_le_natAbs _ _

theorem out_rem (M N : I.Z) : ∀ᶠ i in I.𝒰, (M.rem N).out i = (M.out i).tmod (N.out i) := by
  filter_upwards [M.out_sub (N * M.quo N), N.out_mul (M.quo N), M.out_quo N] with i a b c
  rw [rem, a, b, c, Int.tmod_def]

theorem out_gcd (M N : I.Z) : ∀ᶠ i in I.𝒰, (M.gcd N).out i = (M.out i).gcd (N.out i) :=
  out_mk <| (M.short.abs.add N.short.abs).mono <| .of_forall fun i => by
    rcases eq_or_ne (M.out i) 0 with e | n
    · simp [e]
    · have := Int.gcd_le_natAbs_left (N.out i) n
      grind

theorem quo_add_rem (M N : I.Z) : N * M.quo N + M.rem N = M := add_sub_cancel _ _

theorem size_rem_le (M : I.Z) (hN : N ≠ 0) : (M.rem N).size ≤ N.size := size_le_size <| by
  filter_upwards [M.out_rem N, ne_zero_iff.1 hN] with i e n
  simpa only [e, Int.abs_eq_natAbs, Nat.cast_le, Int.natAbs_tmod] using (Nat.mod_lt _ (by omega)).le

theorem size_rem_le_self (M N : I.Z) : (M.rem N).size ≤ M.size := size_le_size <| (M.out_rem N).mono fun i e => by
  simpa only [e, Int.abs_eq_natAbs, Nat.cast_le, Int.natAbs_tmod] using Nat.mod_le _ _

theorem size_quo_le (pos : 0 ≤ t) (h : M.size ≤ t + N.size) : (M.quo N).size ≤ t := by
  by_cases q : M.quo N = 0
  · simpa [q]
  have n : N ≠ 0 := fun e => q (eq_zero_iff.2 (((M.out_quo N).and (eq_zero_iff.1 e)).mono fun _ k => by simp [k]))
  have := size_sub_le le_rfl (M.size_rem_le_self N)
  rw [rem, sub_sub_cancel, size_mul n q] at this
  linarith

theorem gcd_dvd_left (M N : I.Z) : M.gcd N ∣ M := dvd_iff_out.2 ((M.out_gcd N).mono fun _ e => e ▸ Int.gcd_dvd_left ..)
theorem gcd_dvd_right (M N : I.Z) : M.gcd N ∣ N := dvd_iff_out.2 ((M.out_gcd N).mono fun _ e => e ▸ Int.gcd_dvd_right ..)

theorem dvd_gcd (hM : D ∣ M) (hN : D ∣ N) : D ∣ M.gcd N := dvd_iff_out.2 <| by
  filter_upwards [M.out_gcd N, dvd_iff_out.1 hM, dvd_iff_out.1 hN] with i e a b using e ▸ Int.dvd_coe_gcd a b

theorem bezout (M N : I.Z) : ∃ a b : I.Z, a * M + b * N = M.gcd N ∧ a.size ≤ N.size ∧ b.size ≤ M.size := by
  have int (m n : ℤ) : ∃ a b, a * m + b * n = m.gcd n ∧ |a| ≤ |n| + 1 ∧ |b| ≤ |m| + 1 := by
    rcases eq_or_ne n 0 with rfl | ne
    · rcases abs_choice m with e | e
      exacts [⟨1, 0, by simp [e], by simp, by positivity⟩, ⟨-1, 0, by simp [e], by simp, by positivity⟩]
    have e : m.gcdA n % n * m + (m.gcdB n + m.gcdA n / n * m) * n = m.gcd n := by rw [Int.gcd_eq_gcd_ab, Int.emod_def]; ring
    have a : |m.gcdA n % n| ≤ |n| := (abs_of_nonneg (Int.emod_nonneg _ ne)).trans_le (Int.emod_lt_abs _ ne).le
    have g : |(m.gcd n : ℤ)| ≤ |n| := by have := Int.gcd_le_natAbs_right m ne; grind
    refine ⟨_, _, e, by omega, le_of_mul_le_mul_right ?_ (abs_pos.2 ne)⟩
    rw [← abs_mul, eq_sub_of_add_eq' e]
    grw [abs_sub, abs_mul, a, g]
    linarith
  have short (N : I.Z) {u : I → ℤ} (h : ∀ i, |u i| ≤ |N.out i| + 1) : ∃ a : I.Z, a.size ≤ N.size ∧ ∀ᶠ i in I.𝒰, a.out i = u i := by
    have : ∀ᶠ i in I.𝒰, |u i| ≤ |(N + 1).out i| ∨ |u i| ≤ |(N - 1).out i| := by
      filter_upwards [N.out_add 1, N.out_sub 1, out_one I] with i a b c
      have := h i
      grind
    obtain ⟨D, s, le⟩ : ∃ D : I.Z, D.size ≤ N.size ∧ ∀ᶠ i in I.𝒰, |u i| ≤ |D.out i| :=
      (Ultrafilter.eventually_or.1 this).elim (⟨_, size_add_le le_rfl (by simp), ·⟩) (⟨_, size_sub_le le_rfl (by simp), ·⟩)
    have e := out_mk (D.short.mono le)
    exact ⟨mk u, (size_le_size ((e.and le).mono fun _ k => k.1 ▸ k.2)).trans s, e⟩
  choose u v e hu hv using fun i => int (M.out i) (N.out i)
  obtain ⟨a, sa, ea⟩ := short N hu
  obtain ⟨b, sb, eb⟩ := short M hv
  refine ⟨a, b, eq_iff_out.2 ?_, sa, sb⟩
  filter_upwards [ea, eb, M.out_gcd N, a.out_mul M, b.out_mul N, out_add (a * M) (b * N)] with i h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₆, h₅, h₄, h₃, h₂, h₁, e]

theorem isCoprime_iff_out : IsCoprime M N ↔ ∀ᶠ i in I.𝒰, IsCoprime (M.out i) (N.out i) := by
  refine ⟨fun ⟨a, b, e⟩ => ?_, fun h => ?_⟩
  · filter_upwards [a.out_mul M, b.out_mul N, out_add (a * M) (b * N), out_one I] with i h₁ h₂ h₃ h₄
    exact ⟨a.out i, b.out i, by rw [← h₁, ← h₂, ← h₃, e, h₄]⟩
  · obtain ⟨a, b, e, -⟩ := M.bezout N
    refine ⟨a, b, e.trans (eq_iff_out.2 ?_)⟩
    filter_upwards [h, M.out_gcd N, out_one I] with i h a b using by simp [a, b, Int.isCoprime_iff_gcd_eq_one.1 h]

theorem bezout_one (h : IsCoprime M N) : ∃ a b : I.Z, a * M + b * N = 1 ∧ a.size ≤ N.size ∧ b.size ≤ M.size := by
  obtain ⟨a, b, e, sa, sb⟩ := M.bezout N
  obtain ⟨u, k⟩ := (h.isUnit_of_dvd' (M.gcd_dvd_left N) (M.gcd_dvd_right N)).exists_left_inv
  have s : u.size ≤ 0 := by simpa using size_le_of_dvd ⟨_, k.symm⟩ one_ne_zero
  exact ⟨u * a, u * b, by linear_combination u * e + k, by linarith [u.size_mul_le a], by linarith [u.size_mul_le b]⟩

def npow (N : I.Z) (n : I.N) : I.Z := mk fun i => N.out i ^ n.out i

theorem out_npow (N : I.Z) (n : I.N) : ∀ᶠ i in I.𝒰, (N.npow n).out i = N.out i ^ n.out i :=
  out_mk (by simpa [Short, mul_div_assoc] using n.is_out.tame.mul N.short)

@[simp] theorem npow_zero (N : I.Z) : N.npow 0 = 1 := eq_iff_out.2 <| by
  filter_upwards [N.out_npow 0, Index.N.out_zero I, out_one I] with i a b c using by simp [a, b, c]

@[simp] theorem npow_one (N : I.Z) : N.npow 1 = N := eq_iff_out.2 <| by
  filter_upwards [N.out_npow 1, Index.N.out_one I] with i a b using by simp [a, b]

theorem npow_add (N : I.Z) (m n : I.N) : N.npow (m + n) = N.npow m * N.npow n := eq_iff_out.2 <| by
  filter_upwards [N.out_npow (m + n), N.out_npow m, N.out_npow n, m.out_add n, out_mul (N.npow m) (N.npow n)] with i a b c d e
  simp only [a, b, c, d, e, pow_add]

theorem npow_succ (N : I.Z) (n : I.N) : N.npow (n + 1) = N.npow n * N := by rw [npow_add, npow_one]

theorem mul_npow (M N : I.Z) (n : I.N) : (M * N).npow n = M.npow n * N.npow n := eq_iff_out.2 <| by
  filter_upwards [(M * N).out_npow n, M.out_npow n, N.out_npow n, M.out_mul N, out_mul (M.npow n) (N.npow n)] with i a b c d e
  simp only [a, b, c, d, e, mul_pow]

theorem npow_ne_zero (h : N ≠ 0) (n : I.N) : N.npow n ≠ 0 :=
  ne_zero_iff.2 (((N.out_npow n).and (ne_zero_iff.1 h)).mono fun _ k => by simp [k])

@[simp] theorem size_npow (N : I.Z) (n : I.N) : (N.npow n).size = n.val * N.size :=
  (is_size_of (N.out_npow n)).unique (n.is_out.mul N.is_size) (by simp [mul_div_assoc])

theorem isCoprime_npow (h : IsCoprime M N) (n : I.N) : IsCoprime (M.npow n) N :=
  isCoprime_iff_out.2 (((M.out_npow n).and (isCoprime_iff_out.1 h)).mono fun _ k => k.1 ▸ k.2.pow_left)

end Z
end Index

variable {f g : X → I.Z}

theorem Internal.indexedZ (h : Internal f) : Indexed fun x => (f x).out := ⟨fun p => h.plot p⟩

theorem Indexed.internalZ {k : X → I → ℤ} (h : Indexed k) (e : ∀ x, ∀ᶠ i in I.𝒰, (f x).out i = k x i) : Internal f :=
  ⟨fun p => (h.congr e).plot p⟩

instance instDiscreteZ : Discrete I.Z := ⟨_, _, internal_id.indexedZ, fun _ _ => Z.eq_iff_out.2⟩

namespace Internal

@[fun_prop] theorem int_add (h : Internal f) (k : Internal g) : Internal fun x => f x + g x :=
  (h.indexedZ.map₂ k.indexedZ fun _ a b => a + b).internalZ fun _ => Z.out_add _ _

@[fun_prop] theorem int_sub (h : Internal f) (k : Internal g) : Internal fun x => f x - g x :=
  (h.indexedZ.map₂ k.indexedZ fun _ a b => a - b).internalZ fun _ => Z.out_sub _ _

@[fun_prop] theorem int_mul (h : Internal f) (k : Internal g) : Internal fun x => f x * g x :=
  (h.indexedZ.map₂ k.indexedZ fun _ a b => a * b).internalZ fun _ => Z.out_mul _ _

@[fun_prop] theorem int_neg (h : Internal f) : Internal fun x => -f x := ((internal_const 0).int_sub h).congr (by simp)

@[fun_prop] theorem int_pow (h : Internal f) (n : ℕ) : Internal fun x => f x ^ n :=
  (h.indexedZ.map fun _ a => a ^ n).internalZ fun _ => Z.out_pow _ _

@[fun_prop] theorem npow {n : X → I.N} (h : Internal f) (k : Internal n) : Internal fun x => (f x).npow (n x) :=
  (h.indexedZ.map₂ k.indexedN fun _ a b => a ^ b).internalZ fun _ => Z.out_npow _ _

@[fun_prop] theorem quo (h : Internal f) (k : Internal g) : Internal fun x => (f x).quo (g x) :=
  (h.indexedZ.map₂ k.indexedZ fun _ => Int.tdiv).internalZ fun _ => Z.out_quo _ _

@[fun_prop] theorem rem (h : Internal f) (k : Internal g) : Internal fun x => (f x).rem (g x) :=
  h.int_sub (k.int_mul (h.quo k))

@[fun_prop] theorem gcd (h : Internal f) (k : Internal g) : Internal fun x => (f x).gcd (g x) :=
  (h.indexedZ.map₂ k.indexedZ fun _ a b => (a.gcd b : ℤ)).internalZ fun _ => Z.out_gcd _ _

@[fun_prop] theorem size (h : Internal f) : Internal fun x => (f x).size :=
  (h.indexedZ.map fun i a => Real.log a / I.U i).internal_of_is fun _ => Z.is_size _

@[fun_prop] theorem dvd (h : Internal f) (k : Internal g) : InternalSet fun x => f x ∣ g x :=
  (h.indexedZ.map₂ k.indexedZ fun _ a b => a ∣ b).internalSet fun _ => Z.dvd_iff_out

@[fun_prop] theorem isCoprime (h : Internal f) (k : Internal g) : InternalSet fun x => IsCoprime (f x) (g x) :=
  (h.indexedZ.map₂ k.indexedZ fun _ => IsCoprime).internalSet fun _ => Z.isCoprime_iff_out

end Internal

namespace Index.Z
variable (n : I.N) {f g : I.N → I.Z} {t : I.K} {D : I.Z}

def list (f : I.N → I.Z) : I → ℕ → ℤ := Classical.epsilon fun r => ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)

def sum (f : I.N → I.Z) : I.Z := mk fun i => ∑ k ∈ .range (n.out i), list n f i k
def prod (f : I.N → I.Z) : I.Z := mk fun i => ∏ k ∈ .range (n.out i), list n f i k

theorem out_list (hf : Internal f) : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = list n f i (j.out i) :=
  Classical.epsilon_spec (p := fun r : I → ℕ → ℤ => ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) <|
    (hf.indexedZ.plot ((internal_const n).clip indexed_id).isPlot).imp fun r e j lt => by
      simpa only [N.clip_out_of_le lt.le] using e j.out

private theorem exists_longest {r : I → ℕ → ℤ} (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) :
    ∃ M : I.Z, (M = 0 ∨ ∃ j < n, M = f j) ∧ ∀ᶠ i in I.𝒰, ∀ k ∈ Finset.range (n.out i), |r i k| ≤ |M.out i| := by
  rcases eq_zero_or_pos n with rfl | pos
  · exact ⟨0, .inl rfl, (N.out_zero I).mono fun i e => by simp [e]⟩
  obtain ⟨j, lt, m⟩ := (n.eventually_exists (Q := fun i j => ∀ k ∈ Finset.range (n.out i), |r i k| ≤ |r i j|)).1 <|
    (N.out_pos pos).mono fun i p => by simpa using (Finset.range (n.out i)).exists_max_image (|r i ·|) ⟨0, by simpa⟩
  exact ⟨f j, .inr ⟨j, lt, rfl⟩, ((h j lt).and m).mono fun _ k => k.1 ▸ k.2⟩

private theorem list_eq {r : I → ℕ → ℤ} (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) :
    ∀ᶠ i in I.𝒰, ∀ k ∈ Finset.range (n.out i), list n f i k = r i k := by
  simp only [Finset.mem_range]
  exact n.eventually_forall.2 fun j lt => ((h j lt).and (Classical.epsilon_spec (p := fun r : I → ℕ → ℤ =>
    ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) ⟨r, h⟩ j lt)).mono fun _ k => k.2.symm.trans k.1

private theorem out_mk_of_eq {u v : I → ℤ} (e : ∀ᶠ i in I.𝒰, u i = v i) (h : I.Short v) : ∀ᶠ i in I.𝒰, (mk u).out i = v i :=
  EventuallyEq.trans (out_mk (h.mono (e.mono fun _ k => (congrArg abs k).le))) e

private theorem abs_sum_le {r : ℕ → ℤ} {n : ℕ} {M : ℤ} (h : ∀ k ∈ Finset.range n, |r k| ≤ |M|) :
    |∑ k ∈ .range n, r k| ≤ |n * M| := by
  simpa using (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

theorem out_sum {r : I → ℕ → ℤ} (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) :
    ∀ᶠ i in I.𝒰, (sum n f).out i = ∑ k ∈ .range (n.out i), r i k :=
  let ⟨M, _, le⟩ := exists_longest n h
  out_mk_of_eq ((list_eq n h).mono fun _ => Finset.sum_congr rfl) <|
    ((Tame.short (u := fun i => n.out i) n.is_out.tame).mul M.short).mono (le.mono fun _ => abs_sum_le)

theorem out_prod {r : I → ℕ → ℤ} (h : ∀ j < n, ∀ᶠ i in I.𝒰, (f j).out i = r i (j.out i)) :
    ∀ᶠ i in I.𝒰, (prod n f).out i = ∏ k ∈ .range (n.out i), r i k :=
  let ⟨M, _, le⟩ := exists_longest n h
  out_mk_of_eq ((list_eq n h).mono fun _ => Finset.prod_congr rfl) <|
    (M.npow n).short.mono <| (le.and (M.out_npow n)).mono fun i k => by
      simpa [k.2, Finset.abs_prod] using Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) k.1

private theorem internal_fold {n : X → I.N} {F : X → I.N → I.Z} {G : X → I.Z} (φ : ℕ → (ℕ → ℤ) → ℤ) (hn : Internal n)
    (h : Internal fun z : X × I.N => F z.1 z.2) (out : ∀ x (r : I → ℕ → ℤ),
      (∀ j < n x, ∀ᶠ i in I.𝒰, (F x j).out i = r i (j.out i)) → ∀ᶠ i in I.𝒰, (G x).out i = φ ((n x).out i) (r i)) :
    Internal G := by
  refine ⟨fun {_ p} k => ?_⟩
  obtain ⟨q, hq, e⟩ := hn.plot_below k
  obtain ⟨r, s⟩ := h.indexedZ.plot hq
  obtain ⟨m, t⟩ := hn.indexedN.plot k
  refine ⟨fun i j => φ (m i j) fun k => r i (j, k), fun j => ?_⟩
  filter_upwards [t j, out (p j) (fun i k => r i (j i, k)) fun k lt => by
    simpa only [e j k lt.le] using s fun i => (j i, k.out i)] with i a b
  exact a ▸ b

@[fun_prop] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Internal.int_sum {n : X → I.N} {F : X → I.N → I.Z} (hn : Internal n)
    (h : Internal fun z : X × I.N => F z.1 z.2) : Internal fun x => sum (n x) (F x) :=
  internal_fold (fun n r => ∑ k ∈ .range n, r k) hn h fun _ _ => out_sum _

@[fun_prop] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Internal.int_prod {n : X → I.N} {F : X → I.N → I.Z} (hn : Internal n)
    (h : Internal fun z : X × I.N => F z.1 z.2) : Internal fun x => prod (n x) (F x) :=
  internal_fold (fun n r => ∏ k ∈ .range n, r k) hn h fun _ _ => out_prod _

@[simp] theorem sum_zero (f : I.N → I.Z) : sum 0 f = 0 :=
  eq_zero_iff.2 (((out_sum 0 (f := f) (r := 0) (by simp)).and (N.out_zero I)).mono fun _ k => by simp [k])

@[simp] theorem prod_zero (f : I.N → I.Z) : prod 0 f = 1 := eq_iff_out.2 <| by
  filter_upwards [out_prod 0 (f := f) (r := 0) (by simp), N.out_zero I, out_one I] with i a b c using by simp [a, b, c]

theorem sum_succ (hf : Internal f := by fun_prop) : sum (n + 1) f = sum n f + f n := eq_iff_out.2 <| by
  have e := out_list (n + 1) hf
  filter_upwards [out_sum _ e, out_sum n fun j h => e j (h.trans (lt_add_one n)), e n (lt_add_one n), n.out_succ,
    out_add (sum n f) (f n)] with i a b c d e
  simp only [a, b, c, d, e, Finset.sum_range_succ]

theorem prod_succ (hf : Internal f := by fun_prop) : prod (n + 1) f = prod n f * f n := eq_iff_out.2 <| by
  have e := out_list (n + 1) hf
  filter_upwards [out_prod _ e, out_prod n fun j h => e j (h.trans (lt_add_one n)), e n (lt_add_one n), n.out_succ,
    out_mul (prod n f) (f n)] with i a b c d e
  simp only [a, b, c, d, e, Finset.prod_range_succ]

theorem size_sum_le (pos : 0 ≤ t) (h : ∀ j < n, (f j).size ≤ t) (hf : Internal f := by fun_prop) : (sum n f).size ≤ t := by
  obtain ⟨M, e, le⟩ := exists_longest n (out_list n hf)
  refine le_trans ?_ (show M.size ≤ t by rcases e with rfl | ⟨j, lt, rfl⟩ <;> simp [*])
  refine (is_size_of (out_sum n (out_list n hf))).le_of_near M.is_size n.is_out.tame.div_U (le.mono fun i k => ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ((log_int_le (abs_sum_le k)).trans ((log_int_mul_le _ _).trans ?_)) (I.U_pos i).le
  simpa [add_comm] using Real.log_le_self (n.out i).cast_nonneg

theorem prod_ne_zero (h : ∀ j < n, f j ≠ 0) (hf : Internal f := by fun_prop) : prod n f ≠ 0 :=
  n.induction (P := (prod · f ≠ 0)) (by simp) fun j lt k => prod_succ j hf ▸ mul_ne_zero k (h j lt)

theorem size_prod (h : ∀ j < n, f j ≠ 0) (hf : Internal f := by fun_prop) : (prod n f).size = n.sum fun j => (f j).size := by
  simpa using n.eq_add_sum (fun j => (prod j f).size) fun j lt =>
    prod_succ j hf ▸ size_mul (prod_ne_zero j fun k l => h k (l.trans lt)) (h j lt)

theorem dvd_prod {j} (lt : j < n) (hf : Internal f := by fun_prop) : f j ∣ prod n f := dvd_iff_out.2 <| by
  filter_upwards [out_prod n (out_list n hf), out_list n hf j lt, N.lt_iff_out.1 lt] with i a b c
  exact a ▸ b ▸ Finset.dvd_prod_of_mem _ (by simpa)

theorem isCoprime_prod (h : ∀ j < n, IsCoprime (f j) D) (hf : Internal f := by fun_prop) : IsCoprime (prod n f) D :=
  n.induction (P := fun j => IsCoprime (prod j f) D) (by simpa using isCoprime_one_left)
    fun j lt k => prod_succ j hf ▸ k.mul_left (h j lt)

end Index.Z
end FiniteCoverTheory.DivisibilityMarkings
