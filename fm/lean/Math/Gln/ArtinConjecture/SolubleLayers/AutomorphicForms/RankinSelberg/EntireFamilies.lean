import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
namespace ArtinSoluble.X.A12.BrumleyBound
open Complex Filter
set_option linter.unusedSectionVars false

class Sized (X : Type*) where
  Q : X → ℝ
  two : ∀ x, 2 ≤ Q x
open Sized
variable {X : Type*} [Sized X] {S : Set X} {E G P : X → ℂ → ℂ} {ε : X → ℂ} {t : X → ℝ} {k l : ℕ}
theorem one_le (x : X) : 1 ≤ Q x := one_le_two.trans (two x)

theorem absorb (c C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ q ≥ (2 : ℝ), ∀ y ≥ (1 : ℝ), y ≤ q ^ k → c * y ^ C ≤ q ^ n := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt c one_lt_two
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine eventually_atTop.2 ⟨a + k * b, fun n le q hq y hy h => le_trans ?_ (pow_le_pow_right₀ (by linarith) le)⟩
  rw [pow_add, pow_mul]
  exact mul_le_mul (ha.le.trans (by gcongr)) ((Real.rpow_le_rpow_of_exponent_le hy hb).trans (by rw [Real.rpow_natCast]; gcongr)) (by positivity) (by positivity)

theorem absorb' (c : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ x : X, c * Q x ^ k ≤ Q x ^ n :=
  (absorb c 1 k).mono fun _ h x => by simpa using h _ (two x) _ (one_le_pow₀ (one_le x)) le_rfl

def Tame (E : X → ℂ → ℂ) : Prop := (∀ x, Differentiable ℂ (E x)) ∧ ∃ n : ℕ, ∀ x s, -2 ≤ s.re → ∀ q ≥ Q x, ‖s - 1‖ ≤ q → ‖E x s‖ ≤ q ^ n

theorem Tame.mul : Tame E → Tame G → Tame fun x s => E x s * G x s := fun ⟨a, n, b⟩ ⟨c, m, d⟩ =>
  ⟨fun x => (a x).mul (c x), n + m, fun x s r q i j => pow_add q n m ▸ norm_mul_le_of_le (b x s r q i j) (d x s r q i j)⟩

theorem Tame.shift (h : Tame E) (ht : ∀ x, |t x| ≤ Q x) : Tame fun x s => E x (s + t x * I) :=
  ⟨fun x => (h.1 x).comp (differentiable_id.add_const _), h.2.elim fun n b => ⟨2 * n, fun x s r q i j => by
    have := two x
    rw [pow_mul]
    refine b x _ (by simpa) _ (by nlinarith) ?_
    grw [add_sub_right_comm, norm_add_le]; simp; nlinarith [ht x]⟩⟩

theorem Tame.der (h : Tame E) (i : ℕ) : ∃ n : ℕ, ∀ x (t : ℝ), |t| ≤ Q x → ‖iteratedDeriv i (E x) (1 + t * I)‖ ≤ Q x ^ n := by
  obtain ⟨n, b⟩ := h.2
  refine (absorb' (X := X) i.factorial (2 * n)).exists.imp fun m k x t ht => le_trans ?_ (k x)
  have := two x
  simpa [pow_mul] using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 1 + t * I) (C := (Q x ^ 2) ^ n) i one_pos (h.1 x).diffContOnCl fun s m => by
    rw [mem_sphere_iff_norm] at m
    have r := (abs_le.1 ((abs_re_le_norm _).trans m.le)).1
    have n := norm_sub_le_norm_sub_add_norm_sub s (1 + t * I) 1
    simp [m] at r n
    exact b x s (by linarith) _ (by nlinarith) (by nlinarith)

def Van (S : Set X) (ε : X → ℂ) (t : X → ℝ) (k : ℕ) (E : X → ℂ → ℂ) : Prop :=
  Tame E ∧ ∃ n : ℕ, ∀ i < k, ∀ x ∈ S, ‖iteratedDeriv i (E x) (1 + t x * I)‖ ≤ Q x ^ n * ‖ε x‖
theorem Tame.zero (h : Tame E) : Van S ε t 0 E := ⟨h, 0, nofun⟩
theorem Tame.one (h : Tame E) (e : ∀ x ∈ S, ‖E x (1 + t x * I)‖ = ‖ε x‖) : Van S ε t 1 E := ⟨h, 0, by simp +contextual [e]⟩

theorem Van.mul (ht : ∀ x, |t x| ≤ Q x) (a : Van S ε t k E) (b : Van S ε t l G) : Van S ε t (k + l) fun x s => E x s * G x s := by
  have term : ∀ {E G k}, Van S ε t k E → Tame G → ∀ i < k, ∀ j, ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖iteratedDeriv i (E x) (1 + t x * I) * iteratedDeriv j (G x) (1 + t x * I)‖ ≤ Q x ^ n * ‖ε x‖ := fun ⟨_, n, a⟩ b i lt j => by
    obtain ⟨m, b⟩ := b.der j
    refine eventually_atTop.2 ⟨n + m, fun _ le x s => (norm_mul_le_of_le (a i lt x s) (b x _ (ht x))).trans ?_⟩
    rw [mul_right_comm, ← pow_add]; gcongr; exact one_le x
  refine ⟨a.1.mul b.1, (((Set.finite_Iio (k + l)).eventually_all (l := atTop)).2 fun i (lt : i < _) => ?_).exists⟩
  obtain ⟨n, h⟩ := ((Finset.range (i + 1)).eventually_all.2 fun j m => (lt_or_ge j k).elim (term a b.1 j · (i - j))
    fun _ => (term b a.1 (i - j) (by grind) j).mono fun _ h x s => (congrArg _ (mul_comm _ _)).trans_le (h x s)).exists
  refine (absorb' (X := X) (∑ j ∈ .range (i + 1), ‖(i.choose j : ℂ)‖) n).mono fun m le x s => ?_
  grw [← le x]
  rw [iteratedDeriv_fun_mul (a.1.1 x).contDiff.contDiffAt (b.1.1 x).contDiff.contDiffAt, mul_assoc, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun j m => by rw [mul_assoc]; exact norm_mul_le_of_le le_rfl (h j m x s)

def Ser (P G : X → ℂ → ℂ) : Prop := ∃ (H : X → ℂ → ℂ) (n : ℕ), Tame H ∧ ∀ x, ∃ (b : ℕ → ℝ) (N : ℕ), (∀ n, 0 ≤ b n) ∧ 2 ≤ N ∧ N ≤ Q x ^ n ∧ (∀ m, 1 ≤ b (N ^ m)) ∧
  ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (b n : ℂ)) s ∧ P x s * LSeries (fun n => (b n : ℂ)) s = H x s * G x s

def Low (S : Set X) (ε : X → ℂ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, 1 ≤ Q x ^ n * ‖ε x‖

theorem Ser.low (h : Ser P G) (core : ArtinGalois.BaseChangeLemmaOfInputs.Core) (hk : k ≤ 4) (c : Fin k → ℤ) (t : X → ℝ) (ht : ∀ j x, |c j * t x| ≤ Q x) (sep : ∀ x ∈ S, 1 ≤ Q x ^ l * |t x|)
    (eP : ∀ x ∈ S, ∀ s, P x s = ∏ j, (s - (1 + (c j * t x : ℝ) * I))) (van : ∀ j, Van S ε (c j * t ·) (Finset.card {l | c l = c j}) G) (hG : Tame G) : Low S ε := by
  obtain ⟨H, n, hH, ser⟩ := h
  obtain ⟨df, A, bd⟩ := hG.mul hH
  obtain ⟨B, C, C0, core⟩ := core A
  choose v van using fun j => ((van j).mul (ht j) hH.zero).2
  obtain ⟨V, hV⟩ := Finite.exists_le v
  obtain ⟨m, ab⟩ := (absorb C⁻¹ B (n + A + l + 1)).exists
  refine eventually_atTop.2 ⟨m + V, fun w hw x mem => ?_⟩
  obtain ⟨b, N, b0, N2, Nle, b1, ser⟩ := ser x
  have q1 := one_le x
  have pw := fun {i j} => pow_le_pow_right₀ (m := i) (n := j) q1
  have sep := sep x mem
  have t0 : t x ≠ 0 := fun z => by norm_num [z] at sep
  obtain ⟨j, i, lt, low⟩ := core k (fun j => 1 + (c j * t x : ℝ) * I) b _ N (Q x ^ (n + A + l + 1)) hk (one_le_pow₀ q1) b0 N2 (Nle.trans (pw (by omega))) b1
    (fun j => by simpa using (ht j x).trans (le_self_pow₀ q1 (n + A + l).succ_ne_zero))
    (fun i j => (eq_or_ne (c i) (c j)).imp (fun e => by simp only [e]) fun ne => by
      have : (1 : ℝ) ≤ |(c i - c j : ℝ)| := mod_cast Int.one_le_abs (sub_ne_zero.2 ne)
      rw [add_sub_add_left_eq_sub, ← sub_mul, ← ofReal_sub, ← sub_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, inv_le_iff_one_le_mul₀' (by positivity)]
      exact sep.trans (mul_le_mul (pw (by omega)) (le_mul_of_one_le_left (abs_nonneg _) this) (abs_nonneg _) (by positivity))) (df x)
    (fun s r => (bd x s r (Q x * (2 + ‖s - 1‖)) (by nlinarith [norm_nonneg (s - 1)]) (by nlinarith [norm_nonneg (s - 1)])).trans (by
      rw [mul_pow, Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right (pw (by omega)) (by positivity)))
    fun s r => ⟨(ser s r).1, by rw [← eP x mem, (ser s r).2]; exact mul_comm _ _⟩
  have := mul_le_mul (ab _ (two x) _ (one_le_pow₀ q1) le_rfl) (low.trans (van j i (by simpa [t0] using lt) x mem)) (by positivity) (by positivity)
  rw [mul_mul_mul_comm, inv_mul_cancel₀ C0.ne', ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul, ← mul_assoc, ← pow_add] at this
  exact this.trans (mul_le_mul_of_nonneg_right (pw (by linarith [hV j])) (norm_nonneg _))

theorem Tame.near (h : Tame E) (ht : ∀ x, |t x| ≤ Q x) (low : Low S (E · 1)) : ∃ l : ℕ, Low {x ∈ S | Q x ^ l * |t x| ≤ 1} fun x => E x (1 + t x * I) := by
  obtain ⟨n, low⟩ := Eventually.exists low
  obtain ⟨m, d⟩ := h.der 1
  refine ⟨n + m + 1, (absorb' (X := X) 2 n).mono fun w hw x ⟨s, le⟩ => ?_⟩
  have q := two x
  have mv := (convex_Icc (-Q x) (Q x)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => E x (1 + t * I)) (C := Q x ^ m) (x := t x) (y := 0)
    (fun t _ => (((h.1 x) _).hasDerivAt.comp (t : ℂ) ((hasDerivAt_mul_const I).const_add 1)).comp_ofReal.hasDerivWithinAt)
    (fun t m => by simpa using d x t (abs_le.2 m)) (abs_le.1 (ht x)) ⟨by linarith, by linarith⟩
  have mv : ‖E x 1‖ ≤ Q x ^ m * |t x| + ‖E x (1 + t x * I)‖ := by simpa using (norm_sub_norm_le _ _).trans mv
  have low : 1 ≤ Q x ^ n * ‖E x 1‖ := low x s
  have le : Q x ^ n * Q x ^ m * 2 * |t x| ≤ 1 := le_trans (by rw [pow_succ, pow_add]; gcongr) le
  grw [mv] at low
  grw [← hw x]; linarith

end ArtinSoluble.X.A12.BrumleyBound
