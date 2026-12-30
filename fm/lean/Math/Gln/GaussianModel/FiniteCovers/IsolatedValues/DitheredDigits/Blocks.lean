import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.SweepTests
import Mathlib.Data.Nat.Nth

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open Set

theorem exists_cuts {I a : ℕ} {p m : ℕ → ℕ} (a0 : 0 < a) (ap : a < p 0) (pos : ∀ i, 0 < m i) (h : ∀ i < I, p i + m i ≤ p (i + 1)) :
    ∃ e ρ : ℕ → ℕ, StrictMono e ∧ e 0 = 0 ∧ e 1 = a ∧ e 2 = p 0 ∧ ∀ i ≤ I, e (ρ i) = p i ∧
      ∀ r, p i ≤ e r → (i < I → e r < p (i + 1)) → e (r + 1) - e r ∈ Icc (m i) (2 * m i) := by
  classical
  let E (x : ℕ) := x = 0 ∨ x = a ∨ ∃ i ≤ I, ∃ j, x = p i + j * m i ∧ (i < I → x + m i ≤ p (i + 1))
  have inf : {x | E x}.Infinite := infinite_of_forall_exists_gt fun x =>
    ⟨_, .inr (.inr ⟨I, le_rfl, x + 1, rfl, by omega⟩), by nlinarith [pos I]⟩
  have mono {i j} (l : i ≤ j) : j ≤ I → p i ≤ p j := by
    induction j, l using Nat.le_induction with
    | base => simp
    | succ j _ ih => have := h j; omega
  have ends (i) (l : i ≤ I) : E (p i) := .inr (.inr ⟨i, l, 0, by simp, h i⟩)
  have strict := Nat.nth_strictMono inf
  have mem : ∀ r, E (Nat.nth E r) := Nat.nth_mem_of_infinite inf
  have next (r) {x} (e : E x) (l : Nat.nth E r < x) : Nat.nth E (r + 1) ≤ x := not_lt.1 fun k => (Nat.le_nth_of_lt_nth_succ k e).not_gt l
  have low (r) : Nat.nth E r = 0 ∨ Nat.nth E r = a ∨ p 0 ≤ Nat.nth E r :=
    (mem r).imp_right (.imp_right fun ⟨i, l, _, e, _⟩ => by have := mono i.zero_le l; omega)
  have zero : Nat.nth E 0 = 0 := Nat.nth_zero_of_zero (.inl rfl)
  have one : Nat.nth E 1 = a := by
    have : Nat.nth E 1 ≤ a := next 0 (.inr (.inl rfl)) (by omega)
    have : Nat.nth E 0 < Nat.nth E 1 := strict one_pos
    have := low 1; omega
  refine ⟨Nat.nth E, fun i => Nat.count E (p i), strict, zero, one, ?_, fun i l => ⟨Nat.nth_count (ends i l), fun r u v => ?_⟩⟩
  · have : Nat.nth E 2 ≤ p 0 := next 1 (ends 0 I.zero_le) (by omega)
    have : Nat.nth E 1 < Nat.nth E 2 := strict one_lt_two
    have := low 2; omega
  have key {x} (e : E x) (u : p i ≤ x) (v : i < I → x < p (i + 1)) : ∃ j, x = p i + j * m i ∧ (i < I → x + m i ≤ p (i + 1)) := by
    have := mono i.zero_le l
    obtain ⟨i', l', j, e, k⟩ := (e.resolve_left (by omega)).resolve_left (by omega)
    obtain c | rfl | c := lt_trichotomy i' i
    · have := mono (Nat.add_one_le_of_lt c) l; have := pos i'; omega
    · exact ⟨j, e, k⟩
    · have := mono (Nat.add_one_le_of_lt c) l'; omega
  have lt : Nat.nth E r < Nat.nth E (r + 1) := strict (lt_add_one r)
  obtain ⟨j, e, k⟩ := key (mem r) u v
  have := pos i
  constructor
  · by_cases c : i < I → Nat.nth E (r + 1) < p (i + 1)
    · obtain ⟨j', e', -⟩ := key (mem (r + 1)) (by omega) c
      exact Nat.le_of_dvd (by omega) ⟨j' - j, by rw [e, e', Nat.add_sub_add_left, ← Nat.sub_mul, mul_comm]⟩
    · omega
  · by_cases c : i < I → Nat.nth E r + m i + m i ≤ p (i + 1)
    · have := next r (.inr (.inr ⟨i, l, j + 1, by rw [e]; ring, c⟩)); omega
    · have := next r (ends (i + 1) (by omega)); omega

theorem exists_blocks {I : ℕ} (N : ℕ → ℕ) (Q : ℕ → ℝ) (pos : 0 < I) (h : ∀ i < I, 2 * N i ≤ N (i + 1) ∧ 2 ≤ Q i ∧ Q i ^ 11 ≤ 2 ^ N i) :
    ∃ (B : Blocks (N I)) (ρ : ℕ → ℕ), B.e 1 + N 0 = N I ∧ B.e 2 = N I + N 0 ∧ ρ 0 = 2 ∧ ρ I = B.R ∧
      ∀ i < I, B.IsRange (Q i) (Q (i + 1)) (ρ i) (ρ (i + 1)) (N i) (N (i + 1)) := by
  choose m up low using fun i => exists_nat_pow_near (le_max_right (Q i ^ 10) 1) one_lt_two
  have low (i) {j} (l : m i + 1 ≤ j) : Q i ^ 10 ≤ 2 ^ j := (le_max_left ..).trans ((low i).le.trans (pow_le_pow_right₀ one_le_two l))
  have up (i) (l : i < I) : 2 ^ (m i + 1) ≤ Q i ^ 11 := by
    have := (h i l).2.1
    rw [pow_succ, pow_succ _ 10]; gcongr; exact (up i).trans (max_le le_rfl (one_le_pow₀ (by linarith)))
  have short (i) (l : i < I) : m i + 1 ≤ N i := (pow_le_pow_iff_right₀ one_lt_two).1 ((up i l).trans (h i l).2.2)
  have grow (i) (l : i < I) : 2 * N 0 ≤ N (i + 1) := by
    induction i with
    | zero => exact (h 0 l).1
    | succ i ih => have := (h _ l).1; omega
  have top := grow (I - 1) (by omega)
  rw [Nat.sub_add_cancel pos] at top
  have := short 0 pos
  obtain ⟨e, ρ, mono, zero, one, two, k⟩ := exists_cuts (I := I) (a := N I - N 0) (p := (N I + N ·)) (m := (m · + 1)) (by omega) (by omega) (by simp)
    fun i l => by have := short i l; have := (h i l).1; omega
  refine ⟨⟨ρ I, e, zero, mono, by rw [(k I le_rfl).1, two_mul]⟩, ρ, by dsimp only; omega, two, mono.injective ((k 0 pos.le).1.trans two.symm), rfl, fun i l => ?_⟩
  have lt (i) (l : i < I) : N I + N i < N I + N (i + 1) := by have := short i l; have := (h i l).1; omega
  have step (i) (l : i < I) : ρ i < ρ (i + 1) := mono.lt_iff_lt.1 (by rw [(k i l.le).1, (k (i + 1) l).1]; exact lt i l)
  obtain ⟨a, b⟩ := k i l.le
  obtain ⟨a', b'⟩ := k (i + 1) l
  refine ⟨step i l, Nat.decreasingInduction (motive := fun j _ => ρ j ≤ ρ I) (fun j l => (step j l).le.trans) le_rfl l, a, a', fun r mem => ?_,
    low _ (b' _ a'.ge fun l => a' ▸ lt _ l).1⟩
  obtain ⟨u, v⟩ := b r (a ▸ mono.monotone mem.1) fun _ => a' ▸ mono mem.2
  exact ⟨low i u, (pow_le_pow_right₀ one_le_two v).trans (by rw [pow_mul', pow_mul _ 11 2]; gcongr; exact up i l)⟩

end FiniteCoverTheory.Isolation.Dither
