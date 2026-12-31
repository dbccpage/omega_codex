import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithmFrobeniusStatements

open Polynomial Filter Topology

namespace PadicSections
namespace B
namespace PLog

theorem dvd_iff_norm {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem lim_exists {p : ℕ} [hp : Fact p.Prime] (s : ℕ → ℤ_[p])
    (h : ∀ k, (p : ℤ_[p]) ^ (k + 1) ∣ s (k + 1) - s k) :
    ∃ L : ℤ_[p], ∀ k, (p : ℤ_[p]) ^ (k + 1) ∣ L - s k := by
  have hm : ∀ k m, k ≤ m → (p : ℤ_[p]) ^ (k + 1) ∣ s m - s k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have h1 : (p : ℤ_[p]) ^ (k + 1) ∣ s (m + 1) - s m :=
        (pow_dvd_pow _ (by omega)).trans (h m)
      have h2 : s (m + 1) - s k = (s (m + 1) - s m) + (s m - s k) := by ring
      rw [h2]; exact dvd_add h1 ih
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hc : CauchySeq s := by
    refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 (inv_lt_one_of_one_lt₀ hp1) (fun n => ?_)
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    refine ((dvd_iff_norm _ _).1 (h n)).trans ?_
    rw [one_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hp1.le (by push_cast; omega)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun k => (dvd_iff_norm _ _).2 ?_⟩
  refine le_of_tendsto ((hL.sub_const (s k)).norm) ?_
  exact eventually_atTop.2 ⟨k, fun m hm' => (dvd_iff_norm _ _).1 (hm k m hm')⟩

theorem one_add_X_pow_sub {p : ℕ} [Fact p.Prime] (q : ℕ) :
    (X ^ 2 : ℤ_[p][X]) ∣ (1 + X) ^ q - 1 - C (q : ℤ_[p]) * X := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · simp [coeff_one_add_X_pow]
  · simp [coeff_one_add_X_pow, coeff_one]

theorem step {p : ℕ} [Fact p.Prime] {S : Type*} [Ring S] [Algebra ℤ_[p] S] (k : ℕ) (Y : S) :
    ∃ Z : S, (1 + (p : ℤ_[p]) ^ k • Y) ^ p =
      1 + (p : ℤ_[p]) ^ (k + 1) • Y + (p : ℤ_[p]) ^ (2 * k) • Z := by
  obtain ⟨q, hq⟩ := one_add_X_pow_sub (p := p) p
  refine ⟨Y ^ 2 * aeval ((p : ℤ_[p]) ^ k • Y) q, ?_⟩
  have := congrArg (aeval ((p : ℤ_[p]) ^ k • Y)) hq
  simp only [map_sub, map_pow, map_add, map_one, aeval_X, map_mul, aeval_C] at this
  have e1 : algebraMap ℤ_[p] S (p : ℤ_[p]) * ((p : ℤ_[p]) ^ k • Y) =
      (p : ℤ_[p]) ^ (k + 1) • Y := by
    rw [← Algebra.smul_def, smul_smul, pow_succ']
  have e2 : ((p : ℤ_[p]) ^ k • Y) ^ 2 * aeval ((p : ℤ_[p]) ^ k • Y) q =
      (p : ℤ_[p]) ^ (2 * k) • (Y ^ 2 * aeval ((p : ℤ_[p]) ^ k • Y) q) := by
    rw [_root_.smul_pow, smul_mul_assoc, ← pow_mul, mul_comm k 2]
  rw [e1, e2] at this
  rw [← this]; abel

noncomputable def onePlusPrimePowRemainder (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ_[p]) : ℕ → Matrix ι ι ℤ_[p]
  | 0 => M
  | n + 1 => onePlusPrimePowRemainder p M n + (p : ℤ_[p]) ^ n • Classical.choose (step (p := p) (n + 1) (onePlusPrimePowRemainder p M n))

theorem one_add_smul_pow_eq_onePlusPrimePowRemainder (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ_[p]) (n : ℕ) :
    (1 + (p : ℤ_[p]) • M) ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ (n + 1) • onePlusPrimePowRemainder p M n := by
  induction n with
  | zero => simp [onePlusPrimePowRemainder]
  | succ n ih =>
    have hZ := Classical.choose_spec (step (p := p) (n + 1) (onePlusPrimePowRemainder p M n))
    rw [onePlusPrimePowRemainder]
    generalize Classical.choose (step (p := p) (n + 1) (onePlusPrimePowRemainder p M n)) = Z at hZ ⊢
    rw [pow_succ, pow_mul, ih, hZ, smul_add, smul_smul, ← pow_add,
      show 2 * (n + 1) = n + 1 + 1 + n by ring, add_assoc]

end PLog

theorem padicMatrixLogarithm_holds : PadicMatrixLogarithm := by
  intro p _ ι _ _ M
  have hstep : ∀ i j k, (p : ℤ_[p]) ^ (k + 1) ∣
      ((p : ℤ_[p]) • PLog.onePlusPrimePowRemainder p M (k + 1)) i j - ((p : ℤ_[p]) • PLog.onePlusPrimePowRemainder p M k) i j := by
    intro i j k
    refine ⟨(Classical.choose (PLog.step (p := p) (k + 1) (PLog.onePlusPrimePowRemainder p M k))) i j, ?_⟩
    rw [PLog.onePlusPrimePowRemainder]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  choose A hA using fun i j => PLog.lim_exists (fun k => ((p : ℤ_[p]) • PLog.onePlusPrimePowRemainder p M k) i j)
    (hstep i j)
  refine ⟨Matrix.of A, fun n _ => ?_⟩
  choose D hD using fun i j => hA i j n
  refine ⟨-((p : ℤ_[p]) • Matrix.of D), ?_⟩
  rw [PLog.one_add_smul_pow_eq_onePlusPrimePowRemainder]
  ext i j
  have h := hD i j
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul]
  linear_combination (-(p : ℤ_[p]) ^ n) * h

end B
end PadicSections
