import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDifferentiable
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.ThetaDifferentiable

open Complex Matrix

namespace MumfordTateTateForms.AH
open Je

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem Je.top_O₀ (Ω : Mat ℂ g) : top (O₀ Ω) = NormalizedPeriodMatrix Ω := by
  ext i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [-Fin.natAdd_eq_addNat, top, O₀, blk, NormalizedPeriodMatrix, one_apply, Pi.single_apply, eq_comm]
theorem Je.bot_O₀ (Ω : Mat ℂ g) (x) : bot (O₀ Ω) *ᵥ rc x = (-(2 * Real.pi * I) : ℂ) • rc (fs x) := by
  ext i
  simp [-Fin.natAdd_eq_addNat, bot, O₀, blk, mulVec, dotProduct, Fin.sum_univ_add, one_apply, rc, fs]
theorem Je.exists_shiftedIntegerVector_eq_div {M : ℕ} (hM : M ≠ 0) {p : FactorCharacteristic g} (hp : Lev M p) (l) :
    ∃ n : Fin g → ℤ, ∀ i, shiftedIntegerVector l (fs p.2) i = n i / M := by
  obtain ⟨m, hm⟩ := hp.2
  refine ⟨fun i => l i * M + fs m i, fun i => ?_⟩
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  simp only [hm, shiftedIntegerVector, fs, rr]; push_cast; field_simp
theorem Je.even {M : ℕ} (hM : M ≠ 0) {S : Mat ℤ g} (hS : ∀ a b, (2 * M ^ 2 : ℤ) ∣ S a b)
    {p : FactorCharacteristic g} (hp : Lev M p) (l) :
    ∃ N : ℤ, shiftedIntegerVector l (fs p.2) ⬝ᵥ S.map (↑) *ᵥ shiftedIntegerVector l (fs p.2) = 2 * N := by
  obtain ⟨n, hn⟩ := exists_shiftedIntegerVector_eq_div hM hp l
  choose T hT using hS
  refine ⟨∑ a, ∑ b, n a * T a b * n b, ?_⟩
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  simp only [dotProduct, mulVec, hn, hT, map_apply, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast; field_simp
theorem Je.shiftedIntegerVector_apply_ne_zero {y : Fin g → ℝ} {i} (off : ∀ m : ℤ, y i ≠ m) (l) : shiftedIntegerVector l y i ≠ 0 := fun h =>
  off (-l i) (by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_right h)
theorem Je.levelRestriction_norm {p : FactorCharacteristic g} (hp : ‖p.1‖ = 1) : ‖jt Ω p []‖ = ‖ser [] p.2 (of.symm Ω, 0)‖ := by
  rw [jt, norm_mul, hp, one_mul, List.foldr_nil, holomorphicTheta_eq_series]

theorem jet_nil (p : FactorCharacteristic g) : jt Ω p [] = p.1 * thetaConstantWithChar Ω p.2 := by simp [jt, hth, thetaConstantWithChar]
theorem sec_eq (h : Sieg Ω) (p : FactorCharacteristic g) : Differentiable ℂ (hth Ω p.2) ∧ ∀ x, sec Ω p x
    = exp (Real.pi * I * (rc (fs x) ⬝ᵥ NormalizedPeriodMatrix Ω *ᵥ rc x)) * (p.1 * hth Ω p.2 (NormalizedPeriodMatrix Ω *ᵥ rc x)) := by
  refine ⟨fold_diff h _ [], fun x => ?_⟩
  rw [sec, Pi.smul_apply, ← frameTranslate_holomorphicTheta_zero h, tx, top_O₀, bot_O₀, add_zero, add_zero, smul_eq_mul,
    mul_left_comm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2; ring
theorem holomorphic_thetaJet (p : FactorCharacteristic g) (L : List (Fin g)) (hL : L.length ≤ 2) : HolS fun Ω => jt Ω p L := by
  intro d X Φ _ hs hd
  refine DifferentiableOn.congr (f := fun z => p.1 * ser L p.2 (of.symm (Φ z), 0)) (fun z hz => ?_)
    fun z hz => by simp only [jt, fold_ser (hs z hz)]
  obtain ⟨D, hD, -⟩ := ser_deriv (z := (of.symm (Φ z), 0)) (hs z hz) L p.2
  exact (hD.differentiableAt.comp_differentiableWithinAt z (f := fun z => (of.symm (Φ z), 0))
    ((differentiableWithinAt_pi.2 fun i => differentiableWithinAt_pi.2 fun j => hd i j z hz).prodMk
      (differentiableWithinAt_const _))).const_mul _
theorem exists_norm_thetaJet_le (hF : Facts g) (H : ℝ) : ∃ C : ℝ, ∀ Ω : Mat ℂ g, Sieg Ω → Reg H Ω →
    (∀ (p : FactorCharacteristic g) L, ‖p.1‖ = 1 → L.length ≤ 2 → ‖jt Ω p L‖ ≤ C) ∧ 1 ≤ sup Ω ∧ sup Ω ≤ C ∧
      ∀ x, ‖thetaConstantWithChar Ω x‖ ≤ sup Ω := by
  obtain ⟨C, hC⟩ := ser_le (g := g) (le_max_right H 1) 2
  refine ⟨C, fun Ω s r => ?_⟩
  have r' : Reg (max H 1) Ω := fun v => (r v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by simpa using s.2.posSemidef.dotProduct_mulVec_nonneg v))
  have a : ∀ (p : FactorCharacteristic g) L, ‖p.1‖ = 1 → L.length ≤ 2 → ‖jt Ω p L‖ ≤ C := fun p L hp hL => by
    rw [jt, norm_mul, hp, one_mul, fold_ser s]
    simpa using hC L p.2 Ω 0 hL fun l => reg_div (le_max_right H 1) r' _
  have b : ∀ x, ‖thetaConstantWithChar Ω x‖ ≤ C := fun x => by simpa [jet_nil] using a (1, x) [] norm_one (by simp)
  have c : ∀ x, ‖thetaConstantWithChar Ω x‖ ≤ sup Ω := le_ciSup (f := fun x => ‖thetaConstantWithChar Ω x‖) ⟨C, Set.forall_mem_range.2 b⟩
  obtain ⟨x, hx⟩ := hF.big Ω s
  exact ⟨a, hx.trans (c x), ciSup_le b, c⟩
theorem thetaJet_add_period {M : ℕ} (hM : M ≠ 0) {S : Mat ℤ g} (hS : ∀ a b, (2 * M ^ 2 : ℤ) ∣ S a b)
    {p : FactorCharacteristic g} (hp : Lev M p) (L) : jt (Ω + S.map (↑)) p L = jt Ω p L := by
  have : hth (Ω + S.map (↑)) p.2 = hth Ω p.2 := funext fun v => tsum_congr fun l => by
    obtain ⟨N, hN⟩ := even hM hS hp l
    have e : rc (shiftedIntegerVector l (fs p.2)) ⬝ᵥ S.map (↑) *ᵥ rc (shiftedIntegerVector l (fs p.2)) = 2 * N := by
      simpa [dotProduct, mulVec, rc] using congrArg ((↑) : ℝ → ℂ) hN
    rw [intVector_add_realVector_eq_shifted, add_mulVec, dotProduct_add, e, exp_eq_exp_iff_exists_int]
    exact ⟨N, by ring⟩
  rw [jt, jt, this]
theorem norm_thetaJet_le_exp_neg_two_pi_im (h : Sieg u) {M : ℕ} (hM : M ≠ 0) {S : Mat ℤ g}
    (hS : ∀ a b, (2 * M ^ 2 : ℤ) ∣ S a b) {i : Fin g}
    (pos : ∀ x : Fin g → ℝ, x i ≠ 0 → 0 < x ⬝ᵥ S.map (↑) *ᵥ x) {p : FactorCharacteristic g} (hp : Lev M p)
    (off : ∀ m : ℤ, fs p.2 i ≠ m) : ∃ C : ℝ, ∀ τ : ℂ, 0 ≤ τ.im →
      ‖jt (u + τ • S.map (↑)) p []‖ ≤ C * Real.exp (-(2 * Real.pi * τ.im)) := by
  obtain ⟨H, hH, r⟩ := h.exists_reg
  obtain ⟨C, hC⟩ := ser_le (g := g) hH 0
  refine ⟨C, fun τ hτ => ?_⟩
  rw [levelRestriction_norm hp.1, mul_comm 2 Real.pi, mul_assoc]
  refine hC _ _ _ _ le_rfl fun l => ?_
  obtain ⟨N, hN⟩ := even hM hS hp l
  have p0 := pos _ (shiftedIntegerVector_apply_ne_zero off l)
  have : (1 : ℝ) ≤ N := by
    rw [hN] at p0
    exact_mod_cast (show (0 : ℤ) < N by exact_mod_cast (show (0 : ℝ) < N by linarith))
  have e : (u + τ • S.map ((↑) : ℤ → ℂ)).map im = u.map im + τ.im • S.map ((↑) : ℤ → ℝ) := by ext; simp
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hN, smul_eq_mul]
  nlinarith [reg_div hH r (shiftedIntegerVector l (fs p.2))]
theorem norm_thetaJet_le_exp_neg_diagonal_im (C : ℝ) {M : ℕ} (hM : M ≠ 0) : ∃ c C' : ℝ, 0 < c ∧ ∀ (u : Mat ℂ g) (p : FactorCharacteristic g) i,
    Red C u → Lev M p → (∀ m : ℤ, fs p.2 i ≠ m) →
      ‖jt u p []‖ ≤ C' * Real.exp (-(c * (u i i).im)) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  rcases le_or_gt C 0 with h | h
  · refine ⟨1, 0, one_pos, fun u p i r _ _ => ?_⟩
    have : 0 < (u i i).im := r.1.2.diag_pos
    nlinarith [r.2.2.1 i]
  obtain ⟨C', hC⟩ := ser_le (g := g) (H := 2 * C ^ 2 + 1) (by nlinarith) 0
  refine ⟨Real.pi * (1 / (2 * C) * (1 / M) ^ 2), C', by positivity, fun u p i r hp off => ?_⟩
  rw [levelRestriction_norm hp.1, mul_assoc]
  refine hC _ _ _ _ le_rfl fun l => ?_
  obtain ⟨n, hn⟩ := exists_shiftedIntegerVector_eq_div hM hp l
  have ne := shiftedIntegerVector_apply_ne_zero off l
  have y0 : ∀ j, 0 < (u j j).im := fun j => r.1.2.diag_pos
  have q := r.2.2.2.2 (shiftedIntegerVector l (fs p.2))
  have a : (1 / M : ℝ) ^ 2 ≤ shiftedIntegerVector l (fs p.2) i ^ 2 := by
    rw [hn] at ne ⊢
    have : (1 : ℝ) ≤ n i ^ 2 := by
      exact_mod_cast (show 0 < n i ^ 2 from pow_pos (abs_pos.2 fun z => ne (by simp [z])) 2
        |>.trans_eq (sq_abs _))
    rw [div_pow, div_pow, one_pow]; gcongr
  generalize shiftedIntegerVector l (fs p.2) = t at q a ⊢
  have b := Finset.single_le_sum (f := fun j => (u j j).im * t j ^ 2)
    (fun j _ => mul_nonneg (y0 j).le (sq_nonneg _)) (Finset.mem_univ i)
  have c : t ⬝ᵥ t ≤ C * ∑ j, (u j j).im * t j ^ 2 := by
    rw [dotProduct_self_eq_sum_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [r.2.2.1 j, sq_nonneg (t j)]
  have q0 : 0 ≤ t ⬝ᵥ u.map im *ᵥ t := by simpa using r.1.2.posSemidef.dotProduct_mulVec_nonneg t
  generalize t ⬝ᵥ u.map im *ᵥ t = Q at q q0 ⊢
  have e1 : t ⬝ᵥ t / (2 * C ^ 2 + 1) ≤ Q / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left q h.le]
  have e2 : 1 / (2 * C) * (1 / M) ^ 2 * (u i i).im ≤ Q / 2 := by
    rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left a (y0 i).le]
  linarith

end MumfordTateTateForms.AH
