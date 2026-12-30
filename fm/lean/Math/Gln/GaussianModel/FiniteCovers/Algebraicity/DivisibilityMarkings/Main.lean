import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.PrimaryQuotientAscent
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.WindowChange
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.PrimaryQuotientToMarking

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

namespace Leg

theorem tame_exp {a b g : I → ℕ} (hU : ∀ i, I.U i = (2 ^ a i : ℕ)) (top : Tendsto b I.𝒰 atTop) (le : ∀ i, b i * g i ≤ a i) :
    I.Tame fun i => Real.exp (g i) := fun c pos => by
  filter_upwards [((tendsto_natCast_atTop_atTop.comp top).const_mul_atTop (mul_pos (Real.log_pos one_lt_two) pos)).eventually_ge_atTop 1] with i h
  rw [Real.abs_exp, Real.rpow_def_of_pos (I.U_pos i), Real.exp_le_exp, hU, Nat.cast_pow, Real.log_pow]
  grw [← le]
  dsimp at h
  push_cast
  linear_combination (g i : ℝ) * h

theorem tame_two_pow {g : I → ℕ} (h : I.Tame fun i => Real.exp (g i)) : I.Tame fun i => (2 ^ g i : ℕ) := h.of_le <| .of_forall fun i => by
  simpa using pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) (g i)

theorem tame_self {g : I → ℕ} (h : I.Tame fun i => Real.exp (g i)) : I.Tame (g ·) := h.of_le <| .of_forall fun i => by
  rw [Nat.abs_cast]; linarith [Real.add_one_le_exp (g i)]

theorem is_pow {g : I → ℕ} {a} (h : I.IsTameRepresentative (g ·) a) (n : ℕ) : I.IsTameRepresentative (fun i => (g i ^ n : ℕ)) (a ^ n) := by simpa using h.pow n

theorem log_mem {g : I → ℕ} {a b} (h : I.IsTameRepresentative (g ·) a) (k : I.IsTameRepresentative (fun i => Real.log (2 ^ g i : ℕ)) b) : b ∈ Set.Icc (a / 2) a := by
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at k
  exact ⟨(h.div (I.is_ofNat 2) two_ne_zero).le k (.of_forall fun i => by nlinarith [Real.log_two_gt_d9, (g i).cast_nonneg (α := ℝ)]),
    k.le h (.of_forall fun i => by nlinarith [Real.log_two_lt_d9, (g i).cast_nonneg (α := ℝ)])⟩

theorem log_two_pow {g : I → ℕ} {a b} (h : I.IsTameRepresentative (g ·) a) (k : I.IsTameRepresentative (fun i => (2 ^ g i : ℕ)) b) : 0 < b ∧ b.log ∈ Set.Icc (a / 2) a :=
  have := one_pos.trans_le (I.is_one.le k (.of_forall fun _ => mod_cast Nat.one_le_two_pow))
  ⟨this, log_mem h (k.log this)⟩

variable {T : Theory I X} {ε : ℝ} {M t τ : I.K}

theorem real_mem (h : ε ∈ Set.Ioc 0 1000⁻¹) (hM : M.Large) : I.real ε ∈ Set.Icc M⁻¹ 1000⁻¹ :=
  ⟨inv_le_of_inv_le₀ (real_pos.2 h.1) (by simpa using hM.real_le ε⁻¹), (real_le.2 h.2).trans_eq (by simp [map_ofNat])⟩

theorem foot (T : Theory I X) {c : ℕ} (hε : ε ∈ Set.Ioc 0 1000⁻¹) (hM : M.Large) (hU : I.logU ≤ (2 * M.log) ^ 2) (hc : c ≠ 0) :
    T.Primary (M ^ c) M (I.real ε) 1 :=
  have : I.logU ^ (T.const + 2) ≤ M := (pow_le_pow_left₀ I.large_logU.pos.le hU _).trans (by
    rw [← pow_mul, mul_pow]; exact mod_cast hM.mul_log_pow_le _ _)
  T.primary_of_fan (this.trans (le_self_pow₀ hM.one_le hc)) this (real_mem hε I.large_logU).1

theorem middle (h : T.Primary (M ^ (3 * (T.const + 71))) (2 * M) (I.real ε) τ) (hε : ε ∈ Set.Ioc 0 1000⁻¹) (τ₀ : 0 < τ) (hM : M.Large)
    (hU : I.logU ∈ Set.Icc (M ^ 3 / 2) (M ^ 3)) (ht : 0 < t ∧ t.log ∈ Set.Icc (M ^ 2 / 2) (M ^ 2)) :
    ∃ τ' > 0, T.Primary (t ^ 11) (3 * M - (t ^ 11).log) (I.real (350 * ε)) τ' ((M ^ (3 * (T.const + 71))) ^ 2) := by
  have M₀ := hM.pos
  have lg : 2 * (M ^ (3 * (T.const + 71))).log ≤ M := by
    simpa [K.log_pow M₀, mul_assoc] using hM.mul_log_pow_le (2 * (3 * (T.const + 71))) 1
  refine (h.window (L' := t ^ 11) (by rw [pow_mul]; exact pow_le_pow_left₀ I.large_logU.pos.le hU.2 _) ?_ (real_mem hε I.large_logU) τ₀
    (by positivity) (fun k => ?_) le_rfl).imp fun _ => .imp_right fun h => h.mono (by linarith only [lg]) (by simp [map_ofNat]) le_rfl
  · rw [← K.log_le_log_iff (by positivity) (pow_pos ht.1 _), K.log_pow ht.1]
    push_cast
    nlinarith only [lg, ht.2.1, hM.one_le]
  · have := hM.mul_pow_le (4 * k) (show 1 < 3 by simp)
    push_cast at this
    linarith only [this, hU.1]

theorem top {P : I.N} {ε'} (h : T.Primary (t ^ 11) (4 * M - (t ^ 11).log) (I.real ε) τ⁻¹) (hε : ε ∈ Set.Ioc 0 1000⁻¹) (le : 100 * I.real ε ≤ ε')
    (hM : M.Large) (hU : I.logU ∈ Set.Icc (t ^ 10 / 2) (t ^ 10)) (ht : 0 < t ∧ t.log ∈ Set.Icc (M ^ 2 / 2) (M ^ 2))
    (hτ : 0 < τ ∧ τ.log ∈ Set.Icc (M ^ 3 / 2) (M ^ 3)) (hP : P.val = t ^ 11) : Nonempty (Leg T ε') := by
  have M₀ := hM.pos
  have t₀ := ht.1
  have small (n : ℕ) : n * (4 * M) ≤ t.log := by
    have := hM.mul_pow_le (8 * n) one_lt_two
    push_cast at this
    linarith only [this, ht.2.1]
  obtain ⟨R, R₀, e⟩ := K.exists_log_eq (a := 4 * M) (b := t) (by simpa [abs_of_pos M₀] using small 1)
  have hR : R.Large := hM.mono (by linarith only [e, K.log_le_sub_one R₀, M₀])
  have mild (n : ℕ) : R ^ n ≤ t := (K.log_le_log_iff (by positivity) t₀).1 (by rw [K.log_pow R₀, e]; exact small n)
  have big : t.Large := hR.mono (by simpa using mild 1)
  have pw (C n : ℕ) : C * M ^ n ≤ R := le_trans (by rw [e]; gcongr; linarith only [M₀]) (hR.mul_log_pow_le C n)
  have tame (n : ℕ) : n * |t ^ 9| ≤ I.logU := by
    have := big.mul_pow_le (2 * n) (show 9 < 10 by simp)
    rw [abs_of_pos (by positivity)]
    push_cast at this
    linarith only [this, hU.1]
  rw [← e, ← K.log_div R₀ (by positivity), ← hP] at h
  refine h.exists_leg (W := (t ^ 9).exp) ?_ hR (fun n => hP ▸ (mild n).trans (le_self_pow₀ big.one_le (by simp))) (real_mem hε hR) le
    (inv_pos.2 hτ.1) (by simpa using hτ.2.2.trans (by simpa using pw 1 3)) ?_ ?_ ?_
  · rw [hP, pow_right_comm]
    exact pow_le_pow_left₀ I.large_logU.pos.le hU.2 _
  · grw [hP, K.log_pow t₀, ht.2.2, pw]
  · rw [← K.log_le_log_iff one_pos (K.exp_pos tame), K.log_exp tame, K.log_one]
    positivity
  · rw [K.log_exp tame, hP, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ big.one_le (by simp)

theorem one_le_unit (a : ℕ) : (1 : ℝ) ≤ (2 ^ a : ℕ) := mod_cast Nat.one_le_two_pow

theorem tendsto_unit {α} {F : Filter α} {a : α → ℕ} (h : Tendsto a F atTop) : Tendsto (fun i => ((2 ^ a i : ℕ) : ℝ)) F atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) h)

theorem rungs {a a' b L : ℕ} (h : b + a ≤ a') (le : a' ≤ L) :
    2 ^ a' = 2 ^ (a' - (b + a)) * (2 ^ b * 2 ^ a) ∧ Real.log (2 ^ a' : ℕ) ≤ L ∧ a' - (b + a) ≤ L := by
  refine ⟨by rw [← pow_add, ← pow_add, Nat.sub_add_cancel h], ?_, by omega⟩
  grw [← le, Nat.cast_pow, Real.log_pow]
  exact mul_le_of_le_one_right (by simp) (by push_cast; linarith [Real.log_two_lt_d9])

end Leg

set_option maxHeartbeats 1000000 in
open Leg in
theorem legsTheorem : DivisibilityMarkingTheorem := fun X A n n₀ => by
  obtain ⟨I, a, top₀, hU⟩ : ∃ (I : Index) (a : I → ℕ), Tendsto a I.𝒰 atTop ∧ ∀ i, I.U i = (2 ^ a i ^ 2 : ℕ) :=
    have : Tendsto id (hyperfilter ℕ : Filter ℕ) atTop := Nat.hyperfilter_le_atTop
    ⟨⟨ℕ, hyperfilter ℕ, _, fun i => one_le_unit (i ^ 2), tendsto_unit ((tendsto_pow_atTop two_ne_zero).comp this)⟩, id, this, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : I → ℕ, m = fun i => 2 ^ a i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : I → ℕ, t = fun i => 2 ^ m i ^ 2 := ⟨_, rfl⟩
  have am (i) : a i ≤ m i := hm ▸ Nat.lt_two_pow_self.le
  have mt (i) : m i ≤ t i := ht ▸ (Nat.le_self_pow two_ne_zero _).trans Nat.lt_two_pow_self.le
  have m₁ (i) : 0 < m i := by simp [hm]
  have t₁ (i) := (m₁ i).trans_le (mt i)
  have top₁ := tendsto_atTop_mono am top₀
  have top₂ := tendsto_atTop_mono mt top₁
  have top := tendsto_natCast_atTop_atTop (R := ℝ).comp top₁
  let I₁ := I.withUnit _ (fun i => one_le_unit (m i ^ 3)) (tendsto_unit ((tendsto_pow_atTop (n := 3) (by simp)).comp top₁))
  let I₂ := I₁.withUnit _ (fun i => one_le_unit (t i ^ 10)) (tendsto_unit ((tendsto_pow_atTop (n := 10) (by simp)).comp top₂))
  obtain ⟨c, hc⟩ : ∃ c, c = 3 * ((A.theory I₁).const + 71) := ⟨_, rfl⟩
  obtain ⟨ε, ε₀, ε₁⟩ := exists_pos_mul_lt (show (0 : ℝ) < (n : ℝ)⁻¹ by positivity) (10 ^ 10)
  have ε₂ := ε₁.le.trans (Nat.cast_inv_le_one n)
  have small (C : ℝ) (pos : 0 < C) (d : ℕ) : ∀ᶠ i in I.𝒰, Real.log (C * m i ^ d) ≤ m i :=
    (((Real.tendsto_exp_div_pow_atTop d).comp top).eventually_ge_atTop C).mono fun i h => by
      have := m₁ i
      exact (Real.log_le_iff_le_exp (by positivity)).2 ((le_div_iff₀ (by positivity)).1 h)
  have e₀ := tame_exp (g := a) hU top₀ fun _ => (sq _).ge
  have a₀ := (tame_self e₀).is
  have M₀ : I.IsTameRepresentative (m ·) (I.st (m ·)) := hm ▸ (tame_two_pow e₀).is
  have h₀ := foot (A.theory I) (c := c) ⟨ε₀, by linarith only [ε₂]⟩ (M₀.large_iff.2 top)
    ((log_mem (is_pow a₀ 2) (by simpa only [hU] using I.isTameRepresentative_logU)).2.trans (pow_le_pow_left₀ (I.is_zero.le a₀ (by simp))
      ((div_le_iff₀' two_pos).1 (log_two_pow a₀ (by subst hm; exact M₀)).2.1) 2)) (by omega)
  have e₁ := tame_exp (I := I₁) (g := fun i => m i ^ 2) (fun _ => rfl) top₁ fun _ => (pow_succ' ..).ge
  have e₁' := tame_exp (I := I₁) (g := m) (fun _ => rfl) top₁ fun i => (sq _).ge.trans (Nat.pow_le_pow_right (m₁ i) (by simp))
  have M₁ := (tame_self e₁').is
  have T₁ : I₁.IsTameRepresentative (t ·) (I₁.st (t ·)) := ht ▸ (tame_two_pow e₁).is
  have K₁ := (tame_two_pow (tame_exp (I := I₁) (g := fun i => a i ^ 2) (fun _ => rfl) top₁ fun i => by grw [am, ← pow_succ'])).is
  have h₁ : (A.theory I₁).Primary _ _ _ _ := A.climb (θ := fun _ => 2 ^ 0) h₀ ⟨ε₀, by linarith only [ε₂]⟩ one_pos hU (by simpa using I.is_one)
    (is_pow M₀ c) M₀ ((I.tame_const 1).of_le (by simp)) (is_pow M₁ c) ((I₁.is_ofNat 2).mul M₁) K₁ e₁' (by simp)
    (J := fun i => m i ^ 3 - (0 + a i ^ 2)) ((small (100 / ε) (by positivity) 0).mono fun i h => by
      obtain ⟨x, y, z⟩ := rungs (b := 0) (a := a i ^ 2) (a' := m i ^ 3) (L := m i ^ c)
        (by grw [am, zero_add]; exact Nat.pow_le_pow_right (m₁ i) (by simp)) (Nat.pow_le_pow_right (m₁ i) (by omega))
      exact ⟨x, y, z, by simpa [two_mul] using h⟩)
  have lg₁ := log_two_pow (b := I₁.st (t ·)) (is_pow M₁ 2) (by simpa only [ht] using T₁)
  rw [hc] at h₁
  obtain ⟨τ, τ₀, h₂⟩ := middle h₁ ⟨by positivity, by linarith only [ε₂]⟩
    (inv_pos.2 (one_pos.trans_le (I₁.is_one.le K₁ (.of_forall fun _ => one_le_unit _)))) (M₁.large_iff.2 top) (log_mem (is_pow M₁ 3) I₁.isTameRepresentative_logU) lg₁
  rw [← hc] at h₂
  have e₂ {g : I → ℕ} (le : ∀ i, g i ≤ t i ^ 9) := tame_exp (I := I₂) (g := g) (fun _ => rfl) top₂ fun i => by grw [le, ← pow_succ']
  have e₂' := e₂ fun i => (mt i).trans (Nat.le_self_pow (by simp) _)
  have M₂ := (tame_self e₂').is
  have T₂ := (tame_self (e₂ fun i => Nat.le_self_pow (by simp) (t i))).is
  have K₂ := (tame_two_pow (I := I₂) (e₂ (g := fun i => m i ^ 3) fun i => by grw [mt]; exact Nat.pow_le_pow_right (t₁ i) (by simp))).is
  have lg₂ := log_two_pow (is_pow M₂ 2) (T₂.congr (.of_forall fun i => congrArg _ (congrFun ht i)))
  have exp (i) : Real.exp (3 * m i - Real.log (t i ^ 11 : ℕ)) = Real.exp (m i) ^ 3 / (t i ^ 11 : ℕ) := by
    rw [Real.exp_sub, Real.exp_log (by have := t₁ i; positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
  have h₃ : (A.theory I₂).Primary _ _ _ _ := A.climb (I := I₁) h₂ ⟨by positivity, by linarith only [ε₂]⟩ τ₀ (fun _ => rfl) (is_pow (is_pow M₁ c) 2)
    (is_pow T₁ 11) (((I₁.is_ofNat 3).mul M₁).sub ((is_pow T₁ 11).log (pow_pos lg₁.1 _)))
    ((is_pow T₁ 11).tame.of_le (.of_forall fun i => by
      rw [Real.abs_exp, Real.exp_neg, exp, inv_div]; exact div_le_self (by positivity) (one_le_pow₀ (by simp))))
    (is_pow T₂ 11) (((I₂.is_ofNat 4).mul M₂).sub ((is_pow T₂ 11).log (pow_pos lg₂.1 _))) K₂
    ((e₂'.pow 3).of_le (.of_forall fun i => by
      rw [Real.abs_exp, exp]; exact div_le_self (by positivity) (Nat.one_le_cast.2 (pow_pos (t₁ i) _))))
    (fun i => pow_pos (pow_pos (m₁ i) _) _) (J := fun i => t i ^ 10 - (a i * (c * 2) + m i ^ 3)) (by
      refine ((small (100 / (350 * (70 * ε))) (by positivity) (c * 2)).and (top₁.eventually_ge_atTop (c * 2))).mono fun i ⟨h, k⟩ => ?_
      obtain ⟨x, y, z⟩ := rungs (b := a i * (c * 2)) (a := m i ^ 3) (a' := t i ^ 10) (L := t i ^ 11) (by
        grw [am, k, ← mt, ← Nat.pow_le_pow_right (m₁ i) (show 4 ≤ 10 by simp)]
        nlinarith only [Nat.pow_le_pow_right (m₁ i) (show 2 ≤ 3 by simp), Nat.mul_le_mul_left (m i ^ 3) (show 2 ≤ m i by omega)])
        (Nat.pow_le_pow_right (t₁ i) (by simp))
      refine ⟨by rwa [← pow_mul, congrFun hm i, ← pow_mul 2 _ (c * 2), ← congrFun hm i], y, z, ?_⟩
      rw [← pow_mul, Nat.cast_pow (m i)]
      linarith only [h])
  exact ⟨I₂, Leg.top (P := .mk _ (is_pow T₂ 11).tame) h₃ ⟨by positivity, by linarith only [ε₂]⟩
    (by simpa [map_ofNat] using (real_le (I := I₂)).2 (show 100 * (70 * (350 * (70 * ε))) ≤ (n : ℝ)⁻¹ by linarith only [ε₀, ε₁]))
    (M₂.large_iff.2 top) (log_mem (is_pow T₂ 10) I₂.isTameRepresentative_logU) lg₂ (log_two_pow (is_pow M₂ 3) K₂) (is_pow T₂ 11).eq⟩

end FiniteCoverTheory.DivisibilityMarkings
