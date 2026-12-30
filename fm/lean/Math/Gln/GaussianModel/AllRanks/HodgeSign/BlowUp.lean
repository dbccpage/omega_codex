import Gln.GaussianModel.AllRanks.HodgeSign.ClassGroups

namespace Grand.Sign
open Pointwise Submodule Finset
variable {A B : Type*} [CommRing A] [Algebra ℝ A] {F : Cone A} {S : Set A} {H pt ξ : A} {k : ℕ}

structure Exceptional (S : Set A) (k : ℕ) (pt : A) (δ : ℝ) (e Z : A) : Prop where
  nonneg : 0 ≤ δ
  rel : ∃ L : Fin (k + 1) → A, (∀ i, L i ∈ S) ∧ e * ∏ i, (L i - e) = Z
  kills : ∀ m ∈ S ^ (k + 1), e * m = 0
  self : Z * e = 0
  degree : ∀ m ∈ S ^ k, Within {pt} δ (Z * m)

namespace Exceptional
variable {δ m : ℝ} {e Z : A} (h : Exceptional S k pt δ e Z)
include h

theorem bound : ∀ w ∈ insert e S ^ (2 * k + 1), Within {pt} (2 ^ (2 * k + 1) * δ) (e * w) := by
  obtain ⟨L, mem, rel⟩ := h.rel
  have zero (j : ℕ) {w : A} (z : w = 0) : Within {pt} (2 ^ j * δ) w := Within.zero.congr (mul_nonneg (by positivity) h.nonneg) z.symm
  suffices ∀ (j a) (s : Finset (Fin (k + 1))), #s + a + j = 2 * k + 1 → ∀ m ∈ S ^ a, ∀ w ∈ insert e S ^ j,
      Within {pt} (2 ^ j * δ) (e * (∏ i ∈ s, (L i - e)) * m * w) by simpa using this (2 * k + 1) 0 ∅ (by simp) 1 (by simp)
  intro j
  induction j with
  | zero =>
    rintro a s c m n _ rfl
    obtain rfl | u := eq_or_ne s univ
    · obtain rfl : a = k := by rw [card_fin] at c; omega
      simpa [rel] using h.degree m n
    · have := (card_lt_iff_ne_univ s).2 u
      exact zero 0 (by linear_combination (∏ i ∈ s, (L i - e)) * kills_of_le h.kills (by rw [Fintype.card_fin] at this; omega) m n)
  | succ j ih =>
    rw [pow_succ (insert e S)]
    rintro a s c m n _ ⟨w, mw, v, rfl | mv, rfl⟩
    · obtain rfl | u := eq_or_ne s univ
      · exact zero _ (by rw [rel]; linear_combination m * w * h.self)
      obtain ⟨i, ni⟩ := not_forall.1 (mt eq_univ_of_forall u)
      exact ((ih (a + 1) s (by omega) _ (mul_mem_succ n (mem i)) w mw).sub (ih a (cons i s ni) (by rw [card_cons]; omega) m n w mw)).congr
        (le_of_eq (by ring)) (by rw [prod_cons]; ring)
    · exact (ih (a + 1) s (by omega) _ (mul_mem_succ n mv) w mw).congr (by have := h.nonneg; gcongr <;> simp) (by ring)

theorem within {c w} (b : Within (insert e S ^ (2 * k + 1)) c w) : Within {pt} (c * (2 ^ (2 * k + 1) * δ)) (e * w) :=
  b.bind (mul_nonneg (by positivity) h.nonneg) h.bound

theorem exists_quotient (mem : H ∈ S) (p : 0 ≤ m) : ∃ w, Within (insert e S ^ k) ((k + 1) * (m + 2) ^ k) w ∧ (m • H - e) * (e * w) = Z := by
  obtain ⟨L, n, rel⟩ := h.rel
  have old {v} (a : v ∈ S) : Within (insert e S) 1 v := .of_mem (.inr a)
  obtain ⟨w, b, q⟩ := Within.telescope (c := m + 2) (d := m • H - e) (fun i => ((old (n i)).sub (.of_mem (.inl rfl))).mono (by linarith))
    (fun i => ((old (n i)).sub ((old mem).smul m)).mono (by rw [abs_of_nonneg p]; linarith)) fun i => by ring
  have := kills_span h.kills (Within.prod fun i => (Within.of_mem (n i)).sub ((Within.of_mem mem).smul m)).mem_span
  exact ⟨w, b, by linear_combination rel - e * q - this⟩

theorem volume (mem : H ∈ S) (p : 1 ≤ m) :
    Within {pt} ((2 * k + 2) * (4 * m) ^ (2 * k + 1) * δ) ((m • H - e) ^ (2 * k + 2) - (m • H) ^ (2 * k + 2)) := by
  have old : Within (insert e S) m (m • H) := ((Within.of_mem (.inr mem)).smul m).mono (by rw [abs_of_nonneg (by linarith), mul_one])
  obtain ⟨w, b, q⟩ := Within.telescope (j := 2 * k + 1) (c := 2 * m) (d := -e) (fun _ => (old.sub (.of_mem (.inl rfl))).mono (by linarith))
    (fun _ => old.mono (by linarith)) fun i => by ring
  simp only [prod_const, card_fin] at q
  refine (h.within b).neg.congr (le_of_eq ?_) (by linear_combination -q)
  rw [show 4 * m = 2 * m * 2 by ring, mul_pow (2 * m)]
  push_cast
  ring

end Exceptional

section
variable {e : B → A} (orth : Pairwise fun a b => e a * e b = 0)
include orth
omit [Algebra ℝ A]

theorem monomial_cases (j : ℕ) : ∀ w ∈ (S ∪ Set.range e) ^ (j + 1), w ∈ S ^ (j + 1) ∨ w = 0 ∨ ∃ b, ∃ v ∈ insert (e b) S ^ j, w = e b * v := by
  induction j with
  | zero =>
    rw [zero_add, pow_one, pow_one]
    rintro w (m | ⟨b, rfl⟩)
    exacts [.inl m, .inr (.inr ⟨b, by simp⟩)]
  | succ j ih =>
    rw [pow_succ _ (j + 1)]
    rintro _ ⟨w, mw, v, n, rfl⟩
    obtain m | rfl | ⟨a, w, m, rfl⟩ := ih w mw
    · obtain n | ⟨b, rfl⟩ := n
      exacts [.inl (mul_mem_succ m n), .inr (.inr ⟨b, w, Set.pow_subset_pow_left (Set.subset_insert ..) m, mul_comm ..⟩)]
    · simp
    · obtain n | ⟨b, rfl⟩ := n
      · exact .inr (.inr ⟨a, _, mul_mem_succ m (.inr n), mul_assoc ..⟩)
      obtain rfl | n := eq_or_ne a b
      exacts [.inr (.inr ⟨a, _, mul_mem_succ m (.inl rfl), mul_assoc ..⟩), .inr (.inl (by linear_combination w * orth n))]

variable [Fintype B]

theorem mul_sum_orth (w : B → A) (b) : e b * ∑ a, e a * w a = e b * (e b * w b) := by
  rw [mul_sum, Fintype.sum_eq_single b fun a n => by rw [← mul_assoc, orth n.symm, zero_mul]]

theorem sub_sum_pow (K : A) (n : ℕ) : (K - ∑ b, e b) ^ n - K ^ n = ∑ b, ((K - e b) ^ n - K ^ n) := by
  have s (b) : e b * ∑ a, e a = e b * e b := by simpa using mul_sum_orth orth 1 b
  have t (b) (n : ℕ) : e b * (K - ∑ b, e b) ^ n = e b * (K - e b) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => linear_combination (K - ∑ b, e b) * ih - (K - e b) ^ n * s b
  induction n with
  | zero => simp
  | succ n ih =>
    trans K * ((K - ∑ b, e b) ^ n - K ^ n) - (∑ b, e b) * (K - ∑ b, e b) ^ n
    · ring
    · rw [ih, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by rw [t]; ring

end

def room (k : ℕ) : ℕ := (2 * k + 2) * 4 ^ (2 * k + 1) + 3

def cost (k : ℕ) : ℝ := (room k * ((k + 1) * (room k + 2) ^ k)) ^ 2 * 2 ^ (2 * k + 1)

variable [Fintype B] {e Z : B → A} {α δ : B → ℝ} (orth : Pairwise fun a b => e a * e b = 0) (ex : ∀ b, Exceptional S k pt (δ b) (e b) (Z b)) (mem : H ∈ S)
include orth ex mem

theorem Piece.blow (P : Piece F (2 * k + 2) (span ℝ S) H pt) {h : ℝ} (ph : 0 < h) (eh : H ^ (2 * k + 2) = h • pt) (small : ∑ b, δ b ≤ h)
    (free : ∀ t : Finset B, 2 • H - ∑ b ∈ t, e b ∈ F) : Piece F (2 * k + 2) (span ℝ (S ∪ Set.range e)) ((room k : ℝ) • H - ∑ b, e b) pt := by
  classical
  have rest : (room k : ℝ) • H - 3 • H ∈ F := by convert nsmul_mem P.free ((2 * k + 2) * 4 ^ (2 * k + 1)) using 1; unfold room; module
  have big : (room k : ℝ) • H - ∑ b, e b - H ∈ F := by convert add_mem rest (free univ) using 1; module
  have old : span ℝ S ≤ span ℝ (S ∪ Set.range e) := span_mono Set.subset_union_left
  have new (b) : e b ∈ span ℝ (S ∪ Set.range e) := subset_span (.inr ⟨b, rfl⟩)
  refine ⟨sub_mem (smul_mem _ _ (old P.mem)) (sum_mem fun b _ => new b), by simpa using add_mem big P.free, ?_, fun v => kills_span ?_, ?_, ?_⟩
  · rw [span_pow, span_le]
    intro w mw
    obtain m | rfl | ⟨b, v, m, rfl⟩ := monomial_cases orth _ w mw
    exacts [P.top (span_pow (R := ℝ) S _ ▸ subset_span m), zero_mem _, ((ex b).bound v m).mem_span]
  · rintro v (m | ⟨b, rfl⟩)
    · exact P.above v (subset_span m)
    · simpa [eh, ph.ne', mul_comm pt] using kills_of_le (j := 2 * k + 2) (ex b).kills (by omega) _ (Set.pow_mem_pow mem)
  · refine span_le.2 ?_
    rintro v (m | ⟨b, rfl⟩)
    · exact span_mono (Set.inter_subset_inter old (Cone.below_mono big)) (P.ample (subset_span m))
    · refine subset_span ⟨new b, 2, ?_, by convert add_mem (nsmul_mem big 2) (free {b}) using 1; rw [sum_singleton]; module⟩
      convert add_mem (add_mem big rest) (add_mem (nsmul_mem P.free 2) (free (univ.erase b))) using 1
      rw [sum_erase_eq_sub (mem_univ b)]
      module
  · have one : (1 : ℝ) ≤ room k := by simp [room, -Nat.cast_add]
    obtain ⟨r, l, q⟩ := (Within.sum (s := univ) fun b => (ex b).volume mem one).exists_smul
    rw [← sub_sum_pow orth, sub_eq_iff_eq_add, smul_pow, eh, smul_smul, ← add_smul] at q
    refine ⟨_, ?_, q⟩
    have : |r| < room k ^ (2 * k + 2) * h := calc
      _ ≤ (2 * k + 2) * (4 * room k) ^ (2 * k + 1) * h := by rw [← mul_sum] at l; grw [l, small]
      _ < _ := by
        rw [mul_pow, ← mul_assoc, pow_succ' _ (2 * k + 1)]
        gcongr
        simp [room]
    linarith [neg_abs_le r]

theorem exists_correction (m : ξ ∈ span ℝ S ^ (k + 1)) (eq : H * ξ = ∑ b, α b • Z b) : ∃ ξ' ∈ span ℝ (S ∪ Set.range e) ^ (k + 1),
    ((room k : ℝ) • H - ∑ b, e b) * ξ' = 0 ∧ Within {pt} (cost k * ∑ b, α b ^ 2 * δ b) (ξ' ^ 2 - ξ ^ 2) := by
  choose w bd q using fun b => (ex b).exists_quotient mem (room k).cast_nonneg
  have z (b) : e b * ξ = 0 := kills_span (ex b).kills (span_pow (R := ℝ) S _ ▸ m)
  have z' (v : B → A) : (∑ b, e b * v b) * ξ = 0 := by simp [sum_mul, mul_right_comm _ _ ξ, z]
  let v (b) := (room k * α b) • w b
  refine ⟨ξ - ∑ b, e b * v b, sub_mem (pow_le_pow_left' (span_mono (R := ℝ) Set.subset_union_left) _ m) (sum_mem fun b _ => ?_), ?_, ?_⟩
  · rw [_root_.pow_succ', span_pow]
    exact mul_mem_mul (subset_span (.inr ⟨b, rfl⟩)) (smul_mem _ _ ((bd b).subset (Set.pow_subset_pow_left (by simp [Set.insert_subset_iff]))).mem_span)
  · have : ((room k : ℝ) • H - ∑ b, e b) * ∑ b, e b * v b = (room k : ℝ) • H * ξ := by
      rw [smul_mul_assoc, eq, mul_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      have s : e b * ∑ a, e a = e b * e b := by simpa using mul_sum_orth orth 1 b
      simp only [v, mul_smul_comm, smul_smul, ← q]
      congr 1
      linear_combination -w b * s
    have y : (∑ b, e b) * ξ = 0 := by simpa using z' 1
    linear_combination -this - y
  · have : (∑ b, e b * v b) * ∑ b, e b * v b = ∑ b, e b * (v b * v b * e b) := by
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by linear_combination v b * mul_sum_orth orth v b
    rw [show (ξ - ∑ b, e b * v b) ^ 2 - ξ ^ 2 = ∑ b, e b * (v b * v b * e b) by linear_combination this - 2 * z' v, mul_sum]
    refine .sum fun b => ?_
    have u := (((bd b).smul (room k * α b)).mul ((bd b).smul (room k * α b))).mul (.of_mem (Set.mem_insert (e b) S))
    rw [← pow_add, ← two_mul, ← _root_.pow_succ] at u
    refine ((ex b).within u).mono (le_of_eq ?_)
    rw [← sq, mul_pow, sq_abs, cost]
    ring

end Grand.Sign
