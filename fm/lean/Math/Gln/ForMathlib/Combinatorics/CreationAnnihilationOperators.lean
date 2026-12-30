import Gln.ForMathlib.Analysis.SumBounds
import Gln.ForMathlib.Analysis.TensorPowerTrick

open Finset Real Function
open Fintype (card equivFin)
open scoped Matrix

noncomputable section

namespace Fermion

section Modes

variable {I : Type} [Fintype I] [DecidableEq I] {h : I → Bool} {μ ν : I} {b : Bool}

def sign (h : I → Bool) (μ : I) : ℤ := ∏ ν with equivFin I ν < equivFin I μ, if h ν then -1 else 1

def ladderOperator (μ : I) (b : Bool) : Matrix (I → Bool) (I → Bool) ℤ :=
  .of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0

theorem mul_ladderOperator_apply (A : Matrix (I → Bool) (I → Bool) ℤ) (g h : I → Bool) :
    (A * ladderOperator μ b) g h = if h μ ≠ b then A g (update h μ b) * sign h μ else 0 := by
  simp [Matrix.mul_apply, ladderOperator, ite_and]

theorem sign_update (ne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ = (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have factor (i) : (if update h ν b i then -1 else 1 : ℤ) =
      (if i = ν then -1 else 1) * if h i then -1 else 1 := by grind
  simp only [sign, factor, prod_mul_distrib, prod_ite_eq', mem_filter_univ]

theorem ladderOperator_mul_same_apply (μ : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator μ b * ladderOperator μ b') g h = if b ≠ b' ∧ h μ = b ∧ g = h then 1 else 0 := by
  rw [mul_ladderOperator_apply]
  by_cases back : b ≠ b' ∧ h μ = b
  ·
    obtain ⟨ne, rfl⟩ := back
    have same : sign (update h μ b') μ = sign h μ := by simp [sign_update ne]
    have square : sign h μ * sign h μ = 1 := prod_mul_distrib.symm.trans (prod_eq_one (by grind))
    simp [ne, ne.symm, ladderOperator, same, square]
  ·
    have stuck : h μ = b' ∨ b' = b := by grind [cases Bool]
    rw [if_neg (c := _ ∧ _) (by tauto)]
    obtain rfl | rfl := stuck <;> simp [ladderOperator]

theorem ladderOperator_mul_apply_of_ne (ne : μ ≠ ν) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator μ b * ladderOperator ν b') g h =
      if h μ ≠ b ∧ h ν ≠ b' ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν else 0 := by
  rw [mul_ladderOperator_apply]
  by_cases state : h ν = b' <;> simp [ladderOperator, sign_update, ne, state]

theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator μ b * ladderOperator ν b' + ladderOperator ν b' * ladderOperator μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | ne := eq_or_ne μ ν
  ·
    rw [ladderOperator_mul_same_apply, ladderOperator_mul_same_apply]
    obtain rfl | differ := eq_or_ne b b'
    · simp
    have state : h μ = b ∨ h μ = b' := by grind [cases Bool]
    obtain state | state := state <;> simp [state, differ, differ.symm, Matrix.one_apply]
  ·
    have switches : h ν ≠ b' ∧ h μ ≠ b ∧ g = update (update h μ b) ν b' ↔
        h μ ≠ b ∧ h ν ≠ b' ∧ g = update (update h ν b') μ b := by
      rw [update_comm ne, and_left_comm]
    have opposite : (if equivFin I ν < equivFin I μ then -1 else 1 : ℤ) =
        -if equivFin I μ < equivFin I ν then -1 else 1 := by
      grind [(equivFin I).injective.ne ne]
    have cancel : (ladderOperator μ b * ladderOperator ν b') g h =
        -(ladderOperator ν b' * ladderOperator μ b) g h := by
      simp only [ladderOperator_mul_apply_of_ne ne, ladderOperator_mul_apply_of_ne ne.symm,
        switches, opposite]
      split_ifs <;> ring
    simp [cancel, ne]

theorem transpose_ladderOperator (μ : I) : (ladderOperator μ true)ᵀ = ladderOperator μ false := by
  ext g h
  by_cases filled : g μ = false ∧ h = update g μ true
  · simp [ladderOperator, filled, sign_update, update_eq_self_iff.2]
  · have : ¬ (h μ = true ∧ g = update h μ false) := fun emptied =>
      filled (by simp [emptied, update_eq_self_iff.2])
    simp [ladderOperator, *]

variable (R : Type*) [Ring R] (μ ν : I)

def create : Matrix (I → Bool) (I → Bool) R := (Int.castRingHom R).mapMatrix (ladderOperator μ true)

theorem create_anticomm : create R μ * create R ν + create R ν * create R μ = 0 := by
  simp only [create, ← map_mul, ← map_add, ladderOperator_anticomm]
  simp

theorem transpose_create_mul :
    (create R μ)ᵀ * create R ν = (if μ = ν then 1 else 0) - create R ν * (create R μ)ᵀ := by
  have annihilate : (create R μ)ᵀ = (Int.castRingHom R).mapMatrix (ladderOperator μ false) :=
    transpose_ladderOperator μ ▸ rfl
  rw [annihilate, create, ← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add,
    ladderOperator_anticomm]
  split_ifs <;> simp_all

end Modes

variable {M N : ℕ} {X : Type} [Fintype X] [DecidableEq X]

abbrev State (M : ℕ) (X : Type) : Type := Fin (2 * M + 1) × X → Bool

def modeEnergy (k : Fin (2 * M + 1)) (b : Bool) : ℕ := if b then k - M else M - k

def energy (h : Fin N → State M X) : ℕ := ∑ i, ∑ μ, modeEnergy μ.1 (h i μ)

variable (M) in
def annihilateLetter (x : X) : Matrix (State M X) (State M X) ℤ := ∑ k, ladderOperator (k, x) false

def createDifference (j : Fin (2 * M)) (y : X) : Matrix (State M X) (State M X) ℤ :=
  ladderOperator (j.succ, y) true - ladderOperator (j.castSucc, y) true

theorem annihilateLetter_mul_ladderOperator (x y : X) (k : Fin (2 * M + 1)) :
    annihilateLetter M x * ladderOperator (k, y) true = (if x = y then 1 else 0) - ladderOperator
    (k, y) true * annihilateLetter M x := by
  simp [annihilateLetter, eq_sub_iff_add_eq, sum_mul, mul_sum, ← sum_add_distrib,
    ladderOperator_anticomm, ite_and]

theorem annihilateLetter_mul_createDifference (x y : X) (j : Fin (2 * M)) :
    annihilateLetter M x * createDifference j y = createDifference j y * -annihilateLetter M x := by
  simp only [createDifference, mul_sub, annihilateLetter_mul_ladderOperator]
  noncomm_ring

theorem sum_annihilateLetter_mul_createDifference {g h : State M X}
    (hg : ∀ μ, modeEnergy μ.1 (g μ) < M) (hh : ∀ μ, modeEnergy μ.1 (h μ) < M)
    (x y : X) : ∑ j : Fin (2 * M), (annihilateLetter M x * createDifference j y) g h = if h = g ∧
    x = y then 1 else 0 := by
  let top := Fin.last (2 * M)
  have telescope : ∑ j,
    createDifference j y = ladderOperator (top, y) true - ladderOperator (0, y) true := by
    simp only [createDifference, sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    rw [add_comm,
      ← Fin.sum_univ_succ fun k => ladderOperator (k, y) true, Fin.sum_univ_castSucc, add_comm]
  have lowest : h (0, y) = true ∧ 0 < M := by
    simpa [modeEnergy, apply_ite (· < M)] using hh (0, y)
  have highest : g (top, y) = false ∧ 0 < M := by
    simpa [top, modeEnergy, apply_ite (· < M), two_mul] using hg (top, y)
  have vanishes : (ladderOperator (top, y) true * annihilateLetter M x) g h = 0 :=
    sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (if_neg fun filled => by simp [filled.2] at highest) _
  have full : (annihilateLetter M x * ladderOperator (0, y) true :) g h = 0 := by
    simp [mul_ladderOperator_apply, lowest]
  calc _ = (annihilateLetter M x * ladderOperator (top, y) true) g h := by
        rw [← Matrix.sum_apply, ← mul_sum, telescope, mul_sub, Matrix.sub_apply, full, sub_zero]
    _ = (if x = y then 1 else 0 : Matrix _ _ ℤ) g h := by
        rw [annihilateLetter_mul_ladderOperator, Matrix.sub_apply, vanishes, sub_zero]
    _ = _ := by by_cases same : x = y <;> simp [same, Matrix.one_apply, eq_comm]

theorem energy_mem_Icc_of_createDifference_ne_zero {j : Fin N → Fin (2 * M)} {y : Fin N → X}
    {g h : Fin N → State M X} (ne : ∀ i, createDifference (j i) (y i) (g i) (h i) ≠ 0) :
    energy g + N * M ∈ Set.Icc (energy h + ∑ i, (j i : ℕ)) (energy h + ∑ i, (j i : ℕ) + N) := by
  let e (h : State M X) := ∑ μ, modeEnergy μ.1 (h μ)
  have fill {μ} {g h : State M X} (ne : ladderOperator μ true g h ≠ 0) : e g + M = e h + μ.1 := by
    obtain ⟨was_empty, rfl⟩ : h μ = false ∧ g = update h μ true := by
      simpa using (ite_ne_right_iff.1 ne).1
    let rest := ∑ ν ∈ univ \ {μ}, modeEnergy ν.1 (h ν)
    calc _ = rest + (modeEnergy μ.1 true + M) := by
          simp only [e, apply_update fun ν : Fin (2 * M + 1) × X => modeEnergy ν.1,
            sum_update_of_mem (mem_univ μ)]
          ring
      _ = rest + modeEnergy μ.1 (h μ) + μ.1 := by grind [modeEnergy]
      _ = _ := by rw [← sum_eq_sum_sdiff_singleton_add (mem_univ μ) fun ν => modeEnergy ν.1 (h ν)]
  have one (i) : e (h i) + j i ≤ e (g i) + M ∧ e (g i) + M ≤ e (h i) + j i + 1 := by
    obtain upper | lower : ladderOperator ((j i).succ, y i) true (g i) (h i) ≠ 0 ∨
        ladderOperator ((j i).castSucc, y i) true (g i) (h i) ≠ 0 :=
      not_and_or.1 fun zero => ne i (by simp [createDifference, zero])
    · simp [fill upper, add_assoc]
    · simp [fill lower]
  have total : ∑ i, (e (g i) + M) ∈ Set.Icc (∑ i, (e (h i) + j i)) (∑ i, (e (h i) + j i + 1)) :=
    ⟨sum_le_sum fun i _ => (one i).1, sum_le_sum fun i _ => (one i).2⟩
  simpa [sum_add_distrib] using! total

variable {β : ℝ}

variable (M N X) in
abbrev lowEnergyStates (m : ℕ) : Finset (Fin N → State M X) := {h | energy h ≤ m}

theorem lowEnergyStates_nonempty (m : ℕ) : (lowEnergyStates M N X m).Nonempty :=
  ⟨fun _ μ => μ.1 <
    M, by simp [energy, show ∀ k : Fin (2 * M + 1), modeEnergy k (k < M) = 0 by grind [modeEnergy]]⟩

theorem log_card_lowEnergyStates_le (hβ : 0 < β) (m : ℕ) :
    log #(lowEnergyStates M N X m) ≤ β * m + N * (card X * (1 + 2 / β)) := by
  let x := exp (-β)
  have level (k : Fin (2 * M + 1)) : ∑ b, x ^ modeEnergy k b ≤ exp (x ^ (k - M : ℤ).natAbs) := by
    rw [show (k - M : ℤ).natAbs = k - M + (M - k) by omega]
    obtain le | le := le_total k.1 M <;> simp [modeEnergy, le, add_comm (1 : ℝ), add_one_le_exp]
  have weights : ∑ k : Fin (2 * M + 1), x ^ (k - M : ℤ).natAbs ≤ 1 + 2 / β := by
    grw [← sum_exp_neg_pow_natAbs_le hβ (univ.image fun k : Fin (2 * M + 1) => k - M),
      sum_image (by grind [Set.InjOn])]
  rw [log_le_iff_le_exp (mod_cast (lowEnergyStates_nonempty m).card_pos), exp_add,
    ← inv_mul_le_iff₀ (exp_pos _)]
  calc _ = #(lowEnergyStates M N X m) • x ^ m := by simp [x, ← exp_nat_mul, exp_neg, mul_comm]
    _ ≤ ∑ h : Fin N → State M X, x ^ energy h :=
        (card_nsmul_le_sum _ _ _ fun h hh =>
          pow_le_pow_of_le_one (exp_nonneg _) (by simpa [x] using hβ.le) (mem_filter.1 hh).2).trans
          (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = (∏ μ : Fin (2 * M + 1) × X, ∑ b, x ^ modeEnergy μ.1 b) ^ N := by
        simp only [energy, ← prod_pow_eq_pow_sum, Fintype.prod_sum, Fintype.sum_pow]
    _ ≤ _ := by
        grw [level, ← exp_sum, ← exp_nat_mul, Fintype.sum_prod_type_right, weights, sum_const,
          card_univ, nsmul_eq_mul]

open Filter in
variable (M N X) in
theorem exists_log_card_lowEnergyStates_le (hβ : β ∈ Set.Ioc 0 1) : ∃ m : ℕ,
    log #(lowEnergyStates M N X m) ∈ Set.Icc (β * m) (12 * card X * N / β) ∧
      ∀ k : ℕ, log #(lowEnergyStates M N X k) - β * k ≤ log #(lowEnergyStates M N X m) - β * m := by
  let e (m : ℕ) := log #(lowEnergyStates M N X m) - β * m
  have half (m : ℕ) : e m ≤ -(β / 2) * m + 6 * card X * N / β :=
    calc _ ≤ β / 2 * m + N * (card X * (2 / β + 2 / (β / 2))) - β * m := by
          unfold e
          grw [log_card_lowEnergyStates_le (half_pos hβ.1),
            ← (one_le_div hβ.1).2 (hβ.2.trans one_le_two)]
      _ = _ := by field
  have linear : Tendsto (fun m : ℕ => -(β / 2) * m) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hβ.1))
  have decay : Tendsto e cofinite atBot :=
    Nat.cofinite_eq_atTop ▸ tendsto_atBot_mono half (tendsto_atBot_add_const_right _ _ linear)
  obtain ⟨m, largest⟩ := decay.exists_forall_ge
  have nonneg : 0 ≤ e m := .trans (by simpa [e] using log_natCast_nonneg _) (largest 0)
  exact ⟨m, ⟨sub_nonneg.1 nonneg, by linear_combination 2 * half m + nonneg⟩, largest⟩

end Fermion
