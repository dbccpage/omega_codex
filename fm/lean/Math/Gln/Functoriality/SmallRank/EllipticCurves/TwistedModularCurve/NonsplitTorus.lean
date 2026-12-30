import Mathlib
open scoped Matrix
noncomputable section
namespace TotallyRealModularity.P.Q
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] [CharP κ l]
abbrev M2 (l : ℕ) : Type := Matrix (Fin 2) (Fin 2) (ZMod l)

lemma comm_form {A M : M2 l} (h : A 0 1 ≠ 0) (hc : A * M = M * A) :
    M = (M 0 0 - M 0 1 / A 0 1 * A 0 0) • (1 : M2 l) + (M 0 1 / A 0 1) • A := by
  have e0 := congrFun (congrFun hc 0) 0
  have e1 := congrFun (congrFun hc 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  · field_simp
  · field_simp
    linear_combination e0
  · field_simp
    linear_combination e1

lemma sq_form (A : M2 l) : A * A = (-A.det) • (1 : M2 l) + A.trace • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.one_apply] <;> ring

lemma tr_sq (A : M2 l) : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

lemma cc_mul (A : M2 l) (x y x' y' : ZMod l) : (x • (1 : M2 l) + y • A) * (x' • (1 : M2 l) + y' • A) =
    (x * x' - y * y' * A.det) • (1 : M2 l) + (x * y' + x' * y + y * y' * A.trace) • A := by
  have h := sq_form A
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h, smul_add, smul_smul]
  module

lemma tr_cc (A : M2 l) (x y : ZMod l) : (x • (1 : M2 l) + y • A).trace = 2 * x + y * A.trace := by
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]; ring

def sg (i : ZMod l →+* κ) (a : κ) (A M : M2 l) : κ := i (M 0 0) + i (M 0 1 / A 0 1) * (a - i (A 0 0))

lemma torusCharacter_smul_one_add_smul (i : ZMod l →+* κ) (a : κ) {A : M2 l} (h : A 0 1 ≠ 0) (x y : ZMod l) :
    sg i a A (x • (1 : M2 l) + y • A) = i x + i y * a := by
  have : (y * A 0 1) / A 0 1 = y := by field_simp
  simp [sg, Matrix.one_apply, this]; ring

lemma eigenvalueChar_mul (i : ZMod l →+* κ) {a : κ} {A M M' : M2 l} (h : A 0 1 ≠ 0) (ha : a ^ 2 = i A.trace * a - i A.det)
    (c : A * M = M * A) (c' : A * M' = M' * A) : sg i a A (M * M') = sg i a A M * sg i a A M' := by
  rw [comm_form h c, comm_form h c']
  generalize M 0 0 - M 0 1 / A 0 1 * A 0 0 = x, M 0 1 / A 0 1 = y, M' 0 0 - M' 0 1 / A 0 1 * A 0 0 = x',
    M' 0 1 / A 0 1 = y'
  rw [cc_mul, torusCharacter_smul_one_add_smul i a h, torusCharacter_smul_one_add_smul i a h, torusCharacter_smul_one_add_smul i a h]
  simp only [map_add, map_sub, map_mul]
  linear_combination (-(i y * i y')) * ha

lemma frob (i : ZMod l →+* κ) (x y : ZMod l) (a : κ) : (i x + i y * a) ^ l = i x + i y * a ^ l := by
  rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]

lemma two_ne (hl : l ≠ 2) : (2 : κ) ≠ 0 := fun h => by
  have : ((2 : ℕ) : κ) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff κ l] at this
  exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

lemma one_idem {x : κ} (h : x * x = x) (h0 : x ≠ 0) : x = 1 := mul_left_cancel₀ h0 (by rw [h, mul_one])

theorem core {Γ : Type} [Group Γ] (hl : l ≠ 2) (i : ZMod l →+* κ) (D I : Subgroup Γ) (ρ : Γ → GL (Fin 2) (ZMod l)) (w : Γ → κ)
    (hID : I ≤ D) (hn : ∀ d ∈ D, ∀ g ∈ I, d * g * d⁻¹ ∈ I) (hρ : ∀ a ∈ D, ∀ b ∈ D, ρ (a * b) = ρ a * ρ b)
    (hw : ∀ a ∈ D, ∀ b ∈ D, w (a * b) = w a * w b) (hw1 : ∀ g ∈ D, w g ^ (l ^ 2 - 1) = 1)
    (htr : ∀ g ∈ I, i (ρ g).val.trace = w g + w g ^ l) {g₀ : Γ} (hg₀ : g₀ ∈ I)
    (hns : ¬ IsSquare ((ρ g₀).val.trace ^ 2 - 4 * (ρ g₀).val.det)) (hcom : ∀ g ∈ I, ρ g * ρ g₀ = ρ g₀ * ρ g) :
    ∃ s : Γ → κ, (∀ a ∈ D, ∀ b ∈ D, s (a * b) = s a * s b) ∧ (∀ g ∈ D, s g ^ (l ^ 2 - 1) = 1) ∧
      (∀ g ∈ D, i (ρ g).val.trace = s g + s g ^ l) ∧ (∀ g ∈ I, s g = w g) ∧ ∀ g ∈ D, ρ g = 1 → s g = 1 := by
  have hl2 : 0 < l ^ 2 - 1 := by
    have := (Fact.out : l.Prime).two_le
    have : 4 ≤ l ^ 2 := by nlinarith
    omega
  have two' : (2 : ZMod l) ≠ 0 := fun h => two_ne (κ := κ) hl (by
    have := congrArg i h
    rwa [map_ofNat, map_zero] at this)
  have inj := i.injective
  set A := (ρ g₀).val with hA
  set a := w g₀ with ha_def
  set t := A.trace with ht
  set δ := A.det with hδ
  have gD := hID hg₀
  have h1 : i t = a + a ^ l := htr g₀ hg₀
  have h2 : i (t ^ 2 - 2 * δ) = a ^ 2 + a ^ (2 * l) := by
    have := htr _ (I.mul_mem hg₀ hg₀)
    rw [hρ _ gD _ gD, hw _ gD _ gD, Units.val_mul, tr_sq, ← hA, ← ha_def] at this
    rw [this]; ring
  have hdl : i δ = a ^ (l + 1) := by
    have : 2 * i δ = 2 * a ^ (l + 1) := by
      have e : i (t ^ 2 - 2 * δ) = i t ^ 2 - 2 * i δ := by simp [map_ofNat]
      rw [e, h1] at h2
      linear_combination (-1 : κ) * h2
    exact mul_left_cancel₀ (two_ne hl) this
  have ha : a ^ 2 = i t * a - i δ := by rw [h1, hdl]; ring
  have hd0 : t ^ 2 - 4 * δ ≠ 0 := fun h => hns (h ▸ IsSquare.zero)
  have hne : a - a ^ l ≠ 0 := fun h => by
    have : i (t ^ 2 - 4 * δ) = 0 := by
      have e : i (t ^ 2 - 4 * δ) = i t ^ 2 - 4 * i δ := by simp [map_ofNat]
      rw [e, h1, hdl]
      linear_combination (a - a ^ l) * h
    exact hd0 (inj (by rw [this, map_zero]))
  have hq : A 0 1 ≠ 0 := fun h => hns ⟨A 0 0 - A 1 1, by
    rw [ht, hδ, Matrix.trace_fin_two, Matrix.det_fin_two, h]; ring⟩
  have rigid : ∀ M : M2 l, A * M = M * A → i M.trace = a + a ^ l → i (A * M).trace = a ^ 2 + a ^ (2 * l) → M = A := by
    intro M c e1 e2
    have e3 : (A * M).trace = t ^ 2 - 2 * δ := inj (by rw [e2, h2])
    have e4 : M.trace = t := inj (by rw [e1, h1])
    obtain ⟨x, y, rfl⟩ : ∃ x y, M = x • (1 : M2 l) + y • A := ⟨_, _, comm_form hq c⟩
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, tr_sq, ← ht, ← hδ, smul_eq_mul, smul_eq_mul] at e3
    rw [tr_cc, ← ht] at e4
    have hy : (y - 1) * (t ^ 2 - 4 * δ) = 0 := by linear_combination 2 * e3 - t * e4
    have y1 : y = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right hd0)
    have x0 : x = 0 := by
      subst y1
      have : 2 * x = 0 := by linear_combination e4
      exact (mul_eq_zero.1 this).resolve_left two'
    simp [y1, x0]
  have w1 : w 1 = 1 := by
    have e : w 1 * w 1 = w 1 := by rw [← hw _ D.one_mem _ D.one_mem, mul_one]
    refine one_idem e fun h => ?_
    have := hw1 1 D.one_mem
    rw [h, zero_pow hl2.ne'] at this
    exact zero_ne_one this
  have r1 : ρ 1 = 1 := by
    have e : ρ 1 * ρ 1 = ρ 1 := by rw [← hρ _ D.one_mem _ D.one_mem, mul_one]
    simpa using e
  have comm : ∀ d ∈ D, A * (ρ d).val = (ρ d).val * A := by
    intro d hd
    have hd' := D.inv_mem hd
    have g1 := hn d hd g₀ hg₀
    have g1D := hID g1
    have ww : w d * w d⁻¹ = 1 := by rw [← hw _ hd _ hd', mul_inv_cancel, w1]
    have wg : w (d * g₀ * d⁻¹) = a := by
      rw [hw _ (D.mul_mem hd gD) _ hd', hw _ hd _ gD, ← ha_def]
      linear_combination a * ww
    have c : A * (ρ (d * g₀ * d⁻¹)).val = (ρ (d * g₀ * d⁻¹)).val * A := by
      have := congrArg Units.val (hcom _ g1)
      simpa using this.symm
    have t1 := htr _ g1
    rw [wg] at t1
    have t2 := htr _ (I.mul_mem hg₀ g1)
    rw [hρ _ gD _ g1D, hw _ gD _ g1D, wg, ← ha_def, Units.val_mul, ← hA] at t2
    have e := rigid _ c t1 (by rw [t2]; ring)
    have e' : ρ (d * g₀ * d⁻¹) = ρ g₀ := Units.ext e
    have rr : ρ d⁻¹ * ρ d = 1 := by rw [← hρ _ hd' _ hd, inv_mul_cancel, r1]
    rw [hρ _ (D.mul_mem hd gD) _ hd', hρ _ hd _ gD] at e'
    have : ρ d * ρ g₀ = ρ g₀ * ρ d := by
      calc ρ d * ρ g₀ = ρ d * ρ g₀ * (ρ d⁻¹ * ρ d) := by rw [rr, mul_one]
        _ = ρ g₀ * ρ d := by rw [← mul_assoc, e']
    have := congrArg Units.val this
    simpa using this.symm
  have sA : sg i a A A = a := by
    have := torusCharacter_smul_one_add_smul i a hq 0 1
    simpa using this
  have s1 : sg i a A (1 : M2 l) = 1 := by simp [sg]
  have smul : ∀ x ∈ D, ∀ y ∈ D, sg i a A (ρ (x * y)).val = sg i a A (ρ x).val * sg i a A (ρ y).val := by
    intro x hx y hy
    rw [hρ _ hx _ hy, Units.val_mul, eigenvalueChar_mul i hq ha (comm x hx) (comm y hy)]
  have tr : ∀ g ∈ D, i (ρ g).val.trace = sg i a A (ρ g).val + sg i a A (ρ g).val ^ l := by
    intro g hg
    rw [comm_form hq (comm g hg)]
    generalize (ρ g).val 0 0 - (ρ g).val 0 1 / A 0 1 * A 0 0 = x, (ρ g).val 0 1 / A 0 1 = y
    rw [torusCharacter_smul_one_add_smul i a hq, frob, tr_cc, ← ht]
    simp only [map_add, map_mul, h1, map_ofNat]
    ring
  have ne : ∀ g ∈ D, sg i a A (ρ g).val ≠ 0 := fun g hg h => by
    have := smul _ hg _ (D.inv_mem hg)
    rw [h, mul_inv_cancel, r1, zero_mul] at this
    exact one_ne_zero (s1.symm.trans this)
  have aa : a ^ (l ^ 2) = a := by
    have h' : a ^ (l ^ 2 - 1) = 1 := hw1 g₀ gD
    have e : l ^ 2 = l ^ 2 - 1 + 1 := by omega
    rw [e, pow_succ, h', one_mul]
  refine ⟨fun g => sg i a A (ρ g).val, smul, ?_, tr, ?_, ?_⟩
  · intro g hg
    have e : sg i a A (ρ g).val ^ (l ^ 2) = sg i a A (ρ g).val := by
      rw [comm_form hq (comm g hg)]
      generalize (ρ g).val 0 0 - (ρ g).val 0 1 / A 0 1 * A 0 0 = x, (ρ g).val 0 1 / A 0 1 = y
      rw [torusCharacter_smul_one_add_smul i a hq, sq, pow_mul, frob, frob, ← pow_mul, ← sq, aa]
    have e' : l ^ 2 = l ^ 2 - 1 + 1 := by omega
    rw [e', pow_succ] at e
    exact mul_right_cancel₀ (ne g hg) (by rw [e, one_mul])
  · intro g hg
    have gd := hID hg
    have u1 := tr g gd
    rw [htr g hg] at u1
    have u2 := tr _ (D.mul_mem gd gD)
    rw [htr _ (I.mul_mem hg hg₀), hw _ gd _ gD, smul _ gd _ gD, sA, ← ha_def, mul_pow, mul_pow] at u2
    have : (sg i a A (ρ g).val - w g) * (a - a ^ l) = 0 := by
      linear_combination (-1 : κ) * u2 + a ^ l * u1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  · intro g _ h
    show sg i a A (ρ g).val = 1
    rw [h]; exact s1
end TotallyRealModularity.P.Q
