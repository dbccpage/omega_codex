import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ

theorem bernoulli_int {q : ℝ} (hq : 1 < q) (i j : ℤ) : q ^ j * (1 + (i - j) * (q - 1)) ≤ q ^ i := by
  have q0 : 0 < q := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, i = j + m := ⟨i - j, by ring⟩
  rw [zpow_add₀ q0.ne']; gcongr
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using one_add_mul_sub_le_pow (a := q) (by linarith) k
  · have i0 := inv_pos.2 q0
    have := one_add_mul_sub_le_pow (a := q⁻¹) (by linarith) k
    have e : 2 ≤ q + q⁻¹ := by nlinarith [mul_inv_cancel₀ q0.ne', sq_nonneg (q - 1)]
    simp at this ⊢; nlinarith [k.cast_nonneg (α := ℝ)]

variable (L) in
def ϖ : ℝ := ‖L.ξ‖ ^ ((p : ℝ) ^ f)⁻¹

theorem four_le (L : Cover B f κ) : (4 : ℝ) ≤ (p : ℝ) ^ f := by
  exact_mod_cast (Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos L.two_le)

theorem ϖ_pos : 0 < ϖ L := Real.rpow_pos_of_pos L.ξ_pos _
theorem ϖ_lt : ϖ L < 1 := Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (inv_pos.2 (pow_pos pR0 _))
theorem ϖ_rpow_pos (s : ℝ) : 0 < ϖ L ^ s := Real.rpow_pos_of_pos ϖ_pos s
theorem ϖ_le_iff {s t : ℝ} : ϖ L ^ s ≤ ϖ L ^ t ↔ t ≤ s := Real.rpow_le_rpow_left_iff_of_base_lt_one ϖ_pos ϖ_lt
theorem ϖ_lt_iff {s t : ℝ} : ϖ L ^ s < ϖ L ^ t ↔ t < s := Real.rpow_lt_rpow_left_iff_of_base_lt_one ϖ_pos ϖ_lt
theorem ϖ_pow (s : ℝ) (k : ℕ) : (ϖ L ^ s) ^ k = ϖ L ^ (s * k) := (Real.rpow_mul_natCast ϖ_pos.le _ _).symm

theorem ϖ_ξ : ‖L.ξ‖ = ϖ L ^ ((p : ℝ) ^ f) := (Real.rpow_inv_rpow (norm_nonneg _) (pow_pos pR0 _).ne').symm

variable (L) in
theorem ϖ_p : (p : ℝ)⁻¹ = ϖ L ^ ((p : ℝ) ^ f - 1) := by
  rw [← pow_left_inj₀ (by positivity) (ϖ_rpow_pos _).le (pow_ne_zero f hp.1.ne_zero), ← L.norm_ξ, ϖ_ξ, ϖ_pow, ϖ_pow,
    Nat.cast_sub (Nat.one_le_pow _ _ hp.1.pos)]
  simp [mul_comm]

theorem ϖ_ξ' (h : ℕ) : ‖(p : 𝕠) ^ h • L.ξ‖ = ϖ L ^ ((p : ℝ) ^ f * ((p : ℝ) ^ f) ^ h) := by
  rw [L.norm_ppow, ϖ_ξ, ϖ_pow, pow_mul]; simp

theorem ϖ_rad (h : ℕ) : ‖L.rad h‖ = ϖ L ^ ((p : ℝ) ^ f / p * ((p : ℝ) ^ f) ^ h) := by
  rw [Phase.LT.rad, norm_frobeniusIterate, L.norm_c, ϖ_ξ, ← Real.rpow_mul ϖ_pos.le, zpow_sub_one₀ pR0.ne', zpow_mul]
  congr 1; simp only [zpow_natCast]; ring

theorem exists_ϖ {b : ℝ} (hb : b < 1) : ∃ s : ℝ, 0 < s ∧ b ≤ ϖ L ^ s := by
  have h0 : 0 < max b 2⁻¹ := by positivity
  exact ⟨Real.logb (ϖ L) (max b 2⁻¹), Real.logb_pos_of_base_lt_one ϖ_pos ϖ_lt h0 (max_lt hb (by norm_num)),
    by rw [Real.rpow_logb ϖ_pos ϖ_lt.ne h0]; simp⟩

variable (B f n) in
def Y (i : ℤ) : B.T →*₀ C := (B.tm n).comp (frobeniusZPow p (n + f * i)).toRingHom.toMonoidWithZeroHom

theorem Y_apply (i t) : Y B f n i t = B.tm n (frobeniusZPow p (n + f * i) t) := rfl

theorem norm_Y (i t) : ‖Y B f n i t‖ = ‖t‖ ^ (((p : ℝ) ^ f) ^ i) := by
  rw [Y_apply, ← frobenius_pow_prime_pow, map_pow, norm_pow, B.norm_teichmuller_pow, norm_frobeniusIterate, zpow_mul, zpow_natCast]

theorem Y_pow (i t) (h : ℕ) : Y B f n i t ^ p ^ (f * h) = Y B f n (i + h) t := by
  rw [Y_apply, ← map_pow, frobenius_pow_prime_pow, Y_apply]; congr 3; push_cast; ring

theorem Log_eq (j t) : B.Log f n j t = ∑' i : ℤ, (p : C) ^ (-i) * Y B f n i (frobeniusZPow p (j - n) t) :=
  tsum_congr fun i => by rw [Y_apply, frobenius_frobenius]; congr 4; ring

theorem term_le {s : ℝ} {t : B.T} (ht : ‖t‖ ≤ ϖ L ^ s) (i : ℤ) :
    ‖(p : C) ^ (-i) * Y B f n i t‖ ≤ ϖ L ^ (s * ((p : ℝ) ^ f) ^ i - i * ((p : ℝ) ^ f - 1)) := by
  rw [norm_mul, norm_Y, norm_zpow, B.norm_prime_eq_inv₈, ϖ_p L, ← Real.rpow_mul_intCast ϖ_pos.le]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ht (by positivity)) (ϖ_rpow_pos _).le).trans_eq ?_
  rw [← Real.rpow_mul ϖ_pos.le, ← Real.rpow_add ϖ_pos]; congr 1; push_cast; ring

variable (L) in
theorem term_null {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i : ℤ => ϖ L ^ (s * ((p : ℝ) ^ f) ^ i - i * ((p : ℝ) ^ f - 1))) cofinite (𝓝 0) := by
  refine (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [ϖ_pos (L := L)]) (ϖ_lt (L := L))).comp ?_
  have hq := four_le L
  generalize (p : ℝ) ^ f = q at *
  have q1 : 0 < q - 1 := by linarith
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine tendsto_atTop_mono (fun i => ?_) ((tendsto_intCast_atTop_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const q1)
    simp; positivity
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt s⁻¹ (sub_pos.1 q1)
    rw [inv_lt_iff_one_lt_mul₀ hs, ← sub_pos] at hj
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (s * q ^ j * (1 - j * (q - 1)))
      (tendsto_intCast_atTop_atTop.atTop_mul_const (mul_pos hj q1)))
    have := mul_le_mul_of_nonneg_left (bernoulli_int (sub_pos.1 q1) i j) hs.le
    simp only [zpow_natCast, Int.cast_natCast] at this; linarith

theorem Log_sub {s e : ℝ} (hs : 0 < s) {t : B.T} (ht : ‖t‖ ≤ ϖ L ^ s) (I : Finset ℤ)
    (h : ∀ i ∉ I, e ≤ s * ((p : ℝ) ^ f) ^ i - i * ((p : ℝ) ^ f - 1)) :
    ‖B.Log f n n t - ∑ i ∈ I, (p : C) ^ (-i) * Y B f n i t‖ ≤ ϖ L ^ e := by
  rw [Log_eq, sub_self, frobeniusIterate_zero, ← (summable_of_le (term_null L hs) (term_le ht)).sum_add_tsum_compl (s := I), add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (ϖ_rpow_pos _).le fun i =>
    (term_le ht _).trans (ϖ_le_iff.2 (h i i.2))

variable (L n) in
theorem Log_dominant {s : ℝ} (h1 : 1 < s) (h2 : s < (p : ℝ) ^ f) :
    ∃ c < 1, ∀ t : B.T, ‖t‖ = ϖ L ^ s → ‖B.Log f n n t / Y B f n 0 t - 1‖ ≤ c := by
  obtain ⟨e, he, H⟩ : ∃ e > s, ∀ i : ℤ, i ≠ 0 → e ≤ s * ((p : ℝ) ^ f) ^ i - i * ((p : ℝ) ^ f - 1) := by
    generalize (p : ℝ) ^ f = q at *
    have hq := h1.trans h2
    have q0 : 0 < q := by linarith
    have a := mul_pos (sub_pos.2 h1) (sub_pos.2 hq)
    have b := mul_pos (sub_pos.2 ((div_lt_one q0).2 h2)) (sub_pos.2 hq)
    refine ⟨min (s + (s - 1) * (q - 1)) (s + (1 - s / q) * (q - 1)), by simp [a, b], fun i hi => ?_⟩
    have E j := mul_le_mul_of_nonneg_left (bernoulli_int hq i j) (show 0 ≤ s by linarith)
    rcases lt_or_gt_of_ne hi with k | k
    · have k : (i : ℝ) + 1 ≤ 0 := mod_cast k
      have := E (-1)
      simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, ← mul_assoc, ← div_eq_mul_inv] at this
      exact min_le_of_right_le (by nlinarith [div_mul_cancel₀ s q0.ne'])
    · have k : (1 : ℝ) ≤ i := mod_cast k
      have := E 0
      simp only [zpow_zero, Int.cast_zero] at this
      exact min_le_of_left_le (by nlinarith)
  refine ⟨ϖ L ^ e / ϖ L ^ s, (div_lt_one (ϖ_rpow_pos _)).2 (ϖ_lt_iff.2 he), fun t ht => ?_⟩
  have N : ‖Y B f n 0 t‖ = ϖ L ^ s := by simp [norm_Y, ht]
  rw [div_sub_one (norm_pos_iff.1 (N ▸ ϖ_rpow_pos _)), norm_div, N, div_le_div_iff_of_pos_right (ϖ_rpow_pos _)]
  simpa using Log_sub (n := n) (by linarith) ht.le {0} (by simpa using H)

variable (L n) in
def Lo (j : ℕ) : L.X →+ C := .mk' (fun x => B.Log f n j (L.c x)) fun x y => by simpa using L.Log_linear n j 1 x y

theorem Lo_apply (j x) : Lo L n j x = B.Log f n j (L.c x) := rfl

@[simp] theorem Lo_smul (j) (a : 𝕠) (x) : Lo L n j (a • x) = B.type L.τ₀ j a * Lo L n j x := by
  simpa [← Lo_apply] using L.Log_linear n j a x 0

@[simp] theorem Lo_ξ : Lo L n n L.ξ = 0 := L.Log_ξ n

theorem Lo_ξ_ne (s : Fin (f - 1)) : Lo L n (n + 1 + s) L.ξ ≠ 0 := by
  obtain ⟨y, hy⟩ := L.div 1 L.ξ
  have N : ‖y‖ = ϖ L := by
    rw [ϖ, hy, L.norm_ppow, mul_one, ← Nat.cast_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero f hp.1.ne_zero)]
  obtain ⟨c, hc, H⟩ := Log_dominant L n (s := (p : ℝ) ^ (s.1 + 1)) (one_lt_pow₀ pR (by simp)) (pow_lt_pow_right₀ pR (by omega))
  have := H (frobeniusZPow p (s.1 + 1 : ℕ) (L.c y)) (by rw [norm_frobeniusIterate, L.norm_c, N, zpow_natCast])
  rw [hy, Lo_smul]
  refine mul_ne_zero (norm_pos_iff.1 (by simp [B.norm_prime_eq_inv₈, hp.1.pos])) fun e => ?_
  rw [Lo_apply, Log_eq, show ((n + 1 + s : ℕ) : ℤ) - n = (s.1 + 1 : ℕ) by omega] at e
  rw [Log_eq, sub_self, frobeniusIterate_zero, e] at this
  simp at this; linarith

theorem Y_ξ : ‖Y B f n (-1) (L.c L.ξ) ^ (p ^ f - 1) + p‖ < ‖(p : C)‖ := by
  have hq := four_le L
  have := Log_sub (n := n) (e := (p : ℝ) ^ f + 1) (pow_pos pR0 f) ((L.norm_c _).trans ϖ_ξ).le {0, -1} fun i hi => by
    generalize (p : ℝ) ^ f = q at *
    obtain k | k : (1 : ℝ) ≤ i ∨ (i : ℝ) + 2 ≤ 0 := by simp at hi; norm_cast; omega
    · have := bernoulli_int (q := q) (by linarith) i 0
      simp only [zpow_zero, Int.cast_zero] at this
      have : 1 ≤ i * (q - 1) := by nlinarith
      nlinarith
    · have : 0 < q * q ^ i := by positivity
      nlinarith
  have E := Y_pow (f := f) (n := n) (-1) (L.c L.ξ) 1
  rw [mul_one, ← pow_sub_one_mul (pow_ne_zero f hp.1.ne_zero), Nat.cast_one, neg_add_cancel] at E
  have N : ‖Y B f n (-1) (L.c L.ξ)‖ = ϖ L := by simp [norm_Y, ϖ]
  rw [L.Log_ξ, zero_sub, norm_neg, Finset.sum_pair (by decide), neg_zero, zpow_zero, one_mul, neg_neg, zpow_one, ← E, ← add_mul,
    norm_mul, N, Real.rpow_add_one ϖ_pos.ne'] at this
  rw [B.norm_prime_eq_inv₈, ϖ_p L]
  exact (le_of_mul_le_mul_right this ϖ_pos).trans_lt (ϖ_lt_iff.2 (by linarith))

variable (L n) in
theorem exists_major (l : ℤ) {b : ℝ} (hb : b < 1) : ∃ m : ℤ → ℝ, Tendsto m cofinite (𝓝 0) ∧
    ∀ x : L.X, ‖x‖ ≤ b → ∀ i, ‖(p : C) ^ (-i) * Y B f n i (frobeniusZPow p l (L.c x))‖ ≤ m i := by
  obtain ⟨s, hs, k⟩ := exists_ϖ (L := L) hb
  refine ⟨_, term_null L (mul_pos hs (zpow_pos (pR0 (p := p)) l)), fun x hx => term_le ?_⟩
  rw [norm_frobeniusIterate, L.norm_c, Real.rpow_mul ϖ_pos.le]; gcongr; exact hx.trans k

variable (L n) in
theorem Lo_small (j) {b : ℝ} (h0 : 0 ≤ b) (hb : b < 1) :
    ∃ M, ∀ (h : ℕ) (x : L.X), ‖x‖ ≤ b ^ p ^ (f * h) → ‖Lo L n j x‖ ≤ M * (p : ℝ)⁻¹ ^ h := by
  obtain ⟨m, hm, H⟩ := exists_major L n (j - n) hb
  obtain ⟨M, hM⟩ := hm.bddAbove_range_of_cofinite
  refine ⟨M, fun h x hx => ?_⟩
  obtain ⟨y, rfl⟩ := L.div h x
  rw [L.norm_ppow, pow_le_pow_iff_left₀ (norm_nonneg _) h0 (pow_ne_zero _ hp.1.ne_zero)] at hx
  rw [Lo_smul, map_pow, map_natCast, norm_mul, norm_pow, B.norm_prime_eq_inv₈, mul_comm, Lo_apply, Log_eq]
  gcongr
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (H y hx i).trans (hM ⟨i, rfl⟩)

theorem analytic_Y_comp {S : Set d} {U} (hU : L.Dom U) {F} (h : L.IsLaurentAnalyticOn (.id p B.T) S U F) (i) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => Y B f n i (F x) :=
  (h.frobenius_zpow_comp _).tm hU

theorem analytic_logarithm_coord {S : Set d} {U} (hU : L.Dom U) (j) (i : d) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => Lo L n j (x i) := by
  obtain ⟨a, b, hb, k⟩ := Hol.coord hU i
  obtain ⟨m, hm, H⟩ := exists_major L n (j - n) hb
  simp only [Lo_apply, Log_eq]
  exact IsLaurentAnalyticOn.tsum (fun i => (IsLaurentAnalyticOn.const _).mul hU (analytic_Y_comp hU (a.any.frobenius_zpow_comp _) i)) hm fun x hx => H _ (k x hx)

end ArtinSoluble.P.LubinTateResidues
