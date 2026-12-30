import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open Finset Filter Topology Nat ComplexConjugate

abbrev Jet (r : ℕ) := Fin (r + 1) → ℝ

abbrev CentralCharge (r : ℕ) := Jet r →L[ℝ] ℂ

variable {r : ℕ} {v : Jet r} {z : CentralCharge r} {η : ℚ}

def der : Jet r →L[ℝ] Jet r := .pi fun i => if h : i.1 + 1 < r + 1 then .proj ⟨_, h⟩ else 0

theorem der_apply (v : Jet r) (i) : der v i = if h : i.1 + 1 < r + 1 then v ⟨_, h⟩ else 0 := by
  simp only [der, ContinuousLinearMap.pi_apply]; split <;> rfl

theorem der_pow (k : ℕ) (v : Jet r) (i) : (der ^ k : Jet r →L[ℝ] _) v i = if h : i.1 + k < r + 1 then v ⟨_, h⟩ else 0 := by
  induction k generalizing v with
  | zero => split; exacts [rfl, by omega]
  | succ k ih => rw [_root_.pow_succ]; refine (ih (der v)).trans ?_; simp only [der_apply]; split_ifs <;> first | rfl | omega

theorem der_pow_eq_zero {k} (l : r < k) (v : Jet r) : (der ^ k : Jet r →L[ℝ] _) v = 0 := funext fun i => (der_pow k v i).trans (dite_eq_right (by omega))

theorem norm_der (v : Jet r) : ‖der v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => by rw [der_apply]; split; exacts [norm_le_pi_norm v _, by simp]

def quot (a : ℝ) : Jet r →L[ℝ] Jet r := (∑ k ∈ range (r + 1), (a ^ k / (k + 1)!) • der ^ k) * der

def move (a : ℝ) (v : Jet r) : Jet r := v + a • quot a v

@[simp] theorem quot_zero : quot (r := r) 0 = der := by simp [quot, sum_range_succ']

@[fun_prop] theorem continuous_quot : Continuous (quot (r := r)) := by unfold quot; fun_prop

variable (r) in
theorem exists_quot_le : ∃ c ≥ (1 : ℝ), ∀ a : ℝ, |a| ≤ 1 → ∀ v : Jet r, ‖quot a v‖ ≤ c * ‖der v‖ := by
  obtain ⟨c, h⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun a => ∑ k ∈ range (r + 1), (a ^ k / (k + 1)!) • (der (r := r)) ^ k) (by fun_prop)
  exact ⟨max c 1, le_max_right .., fun a l v => ContinuousLinearMap.le_of_opNorm_le _ ((h a (abs_le.1 l)).trans (le_max_left ..)) (der v)⟩

open Polynomial in
theorem vanish (f : Jet r →L[ℝ] ℝ) (pos : 0 < η) (h : ∀ a ∈ Set.Icc 0 η, f (move a v) = 0) (k : ℕ) : f ((der ^ k : Jet r →L[ℝ] _) v) = 0 := by
  have zero : f v = 0 := by simpa [move] using h 0 ⟨le_rfl, pos.le⟩
  obtain _ | k := k; exact zero
  obtain l | l := lt_or_ge r k; rw [der_pow_eq_zero (by omega), map_zero]
  have : ∑ k ∈ range (r + 1), monomial k (f ((der ^ (k + 1) : Jet r →L[ℝ] _) v) / (k + 1)!) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (((Set.Ioo_infinite pos).image (Rat.cast_injective (α := ℝ)).injOn).mono ?_)
    rintro _ ⟨a, m, rfl⟩
    have := h a (Set.Ioo_subset_Icc_self m)
    rw [move, map_add, zero, zero_add, map_smul, smul_eq_zero_iff_right (mod_cast m.1.ne')] at this
    refine Eq.trans ?_ this
    simp [quot, eval_finsetSum, _root_.pow_succ]; exact sum_congr rfl fun _ _ => by ring
  simpa [coeff_monomial, l, factorial_ne_zero] using congrArg (coeff · k) this

theorem exists_last (n : v ≠ 0) : ∃ k : ℕ, (der ^ k : Jet r →L[ℝ] _) v ≠ 0 ∧ der ((der ^ k : Jet r →L[ℝ] _) v) = 0 := by
  by_contra! h
  exact Nat.rec (motive := fun k => (der ^ k : Jet r →L[ℝ] _) v ≠ 0) n (fun k n => by rw [_root_.pow_succ']; exact h k n) (r + 1) (der_pow_eq_zero (by omega) v)

theorem exists_apart {X ι : Type*} [TopologicalSpace X] {K : Set X} (c : IsCompact K) (f : ι → X → ℝ) (cont : ∀ i, Continuous (f i))
    (h : ∀ x ∈ K, ∃ i, f i x ≠ 0) : ∃ δ > 0, ∀ x ∈ K, ∃ i, δ < |f i x| :=
  Eventually.exists_gt <| c.eventually_forall_of_forall_eventually (P := fun δ x => ∃ i, δ < |f i x|) fun x m => let ⟨i, n⟩ := h x m
    (continuousAt_fst.eventually_lt (x₀ := ((0 : ℝ), x)) ((cont i).abs.snd'.continuousAt) (abs_pos.2 n)).mono fun _ l => ⟨i, l⟩

theorem exists_detect (f : Jet r →L[ℝ] ℝ) (h : ∀ v, der v = 0 → f v = 0 → v = 0) (pos : 0 < η) :
    ∃ δ > 0, ∀ v, ∃ a ∈ Set.Icc 0 η, δ * ‖v‖ ≤ |f (move a v)| := by
  obtain ⟨δ, p, k⟩ := exists_apart (isCompact_sphere (0 : Jet r) 1) (fun (a : Set.Icc 0 η) v => f (move a v)) (fun _ => by unfold move; fun_prop) fun v m => by
    by_contra! z
    obtain ⟨k, a, b⟩ := exists_last (ne_zero_of_mem_unit_sphere ⟨v, m⟩)
    exact a (h _ b (vanish f pos (fun a m => z ⟨a, m⟩) k))
  refine ⟨δ, p, fun v => ?_⟩
  obtain rfl | n := eq_or_ne v 0; exact ⟨0, ⟨le_rfl, pos.le⟩, by simp⟩
  obtain ⟨a, l⟩ := k (‖v‖⁻¹ • v) (by simp [norm_smul, n])
  rw [show move a (‖v‖⁻¹ • v) = ‖v‖⁻¹ • move a v by simp [move, smul_comm ‖v‖⁻¹], map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at l
  exact ⟨a, a.2, ((lt_inv_mul_iff₀' (norm_pos_iff.2 n)).1 l).le⟩

def Admissible (z : CentralCharge r) : Prop := ∀ v, der v ≠ 0 → der (der v) = 0 → 0 < (z v * conj (z (der v))).im

def step (η : ℝ) (γ : ℂ) (z : CentralCharge r) : CentralCharge r := z.comp (quot η) + γ • z

theorem step_apply (η γ) (z : CentralCharge r) (v) : step η γ z v = z (quot η v) + γ * z v := rfl

theorem quot_eq (a : ℝ) (h : der (der v) = 0) : quot a v = der v := by simp [quot, sum_range_succ', _root_.pow_succ, h]

theorem Admissible.step (h : Admissible z) (η : ℝ) {γ : ℂ} (n : γ ≠ 0) (l : γ.im ≤ 0) : Admissible (step η γ z) := fun v a b => by
  rw [step_apply, step_apply, quot_eq η b, quot_eq η (by rw [b, map_zero]), b, map_zero]
  have := add_pos_of_pos_of_nonneg (mul_pos (Complex.normSq_pos.2 n) (h v a b)) (mul_nonneg (Complex.normSq_nonneg (z (der v))) (neg_nonneg.2 l))
  refine this.trans_eq ?_
  simp [Complex.normSq_apply]; ring

theorem exists_strict {Z : Set (CentralCharge r)} (c : IsCompact Z) (h : ∀ z ∈ Z, Admissible z) (pos : 0 < η) {ζ : ℝ} (p : 0 < ζ) :
    ∃ δ > 0, ∀ z ∈ Z, ∀ u : ℂ, ‖u‖ = 1 → ∀ v m, ‖v‖ ≤ m → ζ * m < ‖der v‖ → ∃ a ∈ Set.Icc 0 η, δ * m ≤ |(u * z (move a v)).re| := by
  obtain ⟨δ, δ0, k⟩ := exists_apart (c.prod ((isCompact_sphere (0 : ℂ) 1).prod ((isCompact_closedBall (0 : Jet r) 1).inter_right
    (t := {v | ζ ≤ ‖der v‖}) (isClosed_le continuous_const (by fun_prop))))) (fun (a : Set.Icc 0 η) x => (x.2.1 * x.1 (move a x.2.2)).re)
    (fun _ => Complex.continuous_re.comp (continuous_snd.fst.mul (continuous_fst.clm_apply (by unfold move; fun_prop)))) (by
      rintro ⟨z, u, v⟩ ⟨m, s, -, l⟩
      by_contra! zero
      replace zero := vanish (Complex.reCLM.comp (u • z)) pos fun a m => zero ⟨a, m⟩
      obtain ⟨k, a, b⟩ := exists_last (norm_pos_iff.1 (p.trans_le l))
      have e : (der ^ k : Jet r →L[ℝ] _) (der v) = der ((der ^ k : Jet r →L[ℝ] _) v) := congr($(pow_mul_comm' der k) v)
      have x : (u * z _).re = 0 := zero k
      have y : (u * z ((der ^ k : Jet r →L[ℝ] _) (der v))).re = 0 := zero (k + 1)
      dsimp only at a b; rw [e] at a b y
      have := (h z m _ a b).ne'
      refine ne_zero_of_mem_unit_sphere ⟨u, s⟩ (Complex.ext (mul_right_cancel₀ this ?_) (mul_right_cancel₀ this ?_)) <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] at x y ⊢
      · linear_combination (z ((der ^ k : Jet r →L[ℝ] _) v)).im * y - (z (der ((der ^ k : Jet r →L[ℝ] _) v))).im * x
      · linear_combination (z ((der ^ k : Jet r →L[ℝ] _) v)).re * y - (z (der ((der ^ k : Jet r →L[ℝ] _) v))).re * x)
  refine ⟨δ, δ0, fun z mem u one v m l big => ?_⟩
  have m0 : 0 < m := by nlinarith [norm_der v, norm_nonneg v]
  obtain ⟨a, l⟩ := k (z, u, m⁻¹ • v) ⟨mem, by simpa, by simpa [norm_smul, abs_of_pos m0, inv_mul_le_iff₀ m0], by
    simpa [norm_smul, abs_of_pos m0, le_inv_mul_iff₀' m0] using big.le⟩
  dsimp only at l
  rw [show move a (m⁻¹ • v) = m⁻¹ • move a v by simp [move, smul_comm m⁻¹], map_smul, mul_smul_comm, Complex.smul_re, smul_eq_mul, abs_mul, abs_inv, abs_of_pos m0] at l
  exact ⟨a, a.2, ((lt_inv_mul_iff₀' m0).1 l).le⟩

end FormsAsCovers.Hall.Angles.Regular
