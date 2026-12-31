import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.Main
import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClassCombinations.PiecewiseLinearApproximation

noncomputable section

namespace Grand.Entry

open Limit Tube Real Set
open scoped SchwartzMap FourierTransform

variable {n : ℕ} (P : Type) [Places n P] (N : Window) {β ψ : 𝓢(Euc (Fin n), ℝ)}

theorem abs_sum_mul_le {m : ℕ} {a x : Fin m → ℝ} {K e : ℝ} (h : ∑ i, |a i| ≤ K) (he : 0 ≤ e) (l : ∀ i, |x i| ≤ e) : |∑ i, a i * x i| ≤ K * e := by
  grw [Finset.abs_sum_le_sum_abs, ← h, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by grw [abs_mul, l]

theorem exists_sum_hodge : ∃ K : ℝ, ∀ {φ : Test (Fin n) ℝ} {C : ℕ} {r X J η : ℝ}, Averages N φ C r X → 0 ≤ J → 0 < η →
    (∀ k ∈ Icc 2⁻¹ 2, ∃ H : P → ℝ, IsHodge N φ C r J η k H) → ∃ (H u : P → ℝ) (a b : ℝ),
    SizeLE H (K * (J * (1 + η))) ∧ SizeLE u (K * (J * (1 + η))) ∧ Dominates H u ∧ |a| ≤ K * 2 ∧ |b| ≤ K ∧
    (∀ p, z p = 0 → chain p ∈ Omega N r → |u p - (chain p).total N (exactCut N 0 0)| ≤ (K * J + 6 * J * (1 + 2 * η)) * η * majorant p) ∧
    ∀ p, ∀ s ≤ r, ∀ t ∈ (chain p).times N.mod, Ample.Central s ((chain p).ball N t) →
      |H p - a * t - b * (chain p).before N.mod t φ| ≤ K * (J * (z p + stay N (big s ^ C) (chain p) + η * majorant p)) := by
  obtain ⟨K, ramps⟩ := exists_ramps (contDiff_step (r := ⊤)) (fun x l => step_eq_one (by linarith)) fun x l => step_eq_zero (by linarith)
  refine ⟨K, fun {φ C r X J η} V hJ hη ex => ?_⟩
  choose! H h using ex
  obtain ⟨m, a, k, hk, sum, near⟩ := ramps η hη
  have sum' : ∑ i, |(|a i|)| ≤ K := by simpa
  refine ⟨fun p => ∑ i, |a i| * H (k i) p, fun p => -∑ i, a i * H (k i) p, -∑ i, |a i| * k i, ∑ i, |a i|, fun p => ?_, .neg fun p => ?_,
    .neg (.sum fun i _ => (h _ (hk i)).convex.dominates.mul le_rfl), ?_, by rwa [abs_of_nonneg (by positivity)], fun p s mem => ?_, fun p s sr t ht cen => ?_⟩
  · exact (abs_sum_mul_le sum' (mul_nonneg (by positivity) (majorant_pos p).le) fun i => (h _ (hk i)).size p).trans_eq (mul_assoc ..).symm
  · exact (abs_sum_mul_le sum (mul_nonneg (by positivity) (majorant_pos p).le) fun i => (h _ (hk i)).size p).trans_eq (mul_assoc ..).symm
  · exact (abs_neg _).trans_le (abs_sum_mul_le sum' zero_le_two fun i => abs_le.2 ⟨by linarith [(hk i).1], (hk i).2⟩)
  swap
  · refine le_of_eq_of_le (congrArg abs ?_) (abs_sum_mul_le sum' ((abs_nonneg _).trans ((h 1 (by norm_num)).thin sr ht cen)) fun i => (h _ (hk i)).thin sr ht cen)
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  choose! T hT err using fun k hk => (h k hk).sharp s mem
  have hh := majorant_pos p
  have lt := V.zero_lt
  have one : ∑ i, a i * (k i - φ 0) = 1 := by
    have := near (φ 0)
    rw [show tentFunction₂ (φ 0) = 0 by clear * - lt; grind [tentFunction₂], mul_zero, abs_nonpos_iff, sub_eq_zero, step_eq_one (by linarith)] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [max_eq_left (by linarith [(hk i).1])]).trans this.symm
  obtain ⟨S, hS, close⟩ := (HasTotal.sum .univ fun i => (hT _ (hk i)).mul (a i)).exists_near
    (g' := ((chain p).times N.mod).indicator fun t => step ((chain p).mass N.mod t φ))
    ((((hT 2 (by norm_num)).sub ((hT 1 (by norm_num)).mul 3)).add ((hT 2⁻¹ (by norm_num)).mul 2)).mul η) (by ring)
    (((contDiff_step (r := 0)).continuous.measurable.comp ((chain p).measurable_mass N.mod φ)).indicator ((chain p).isOpen_times _).measurableSet) fun t => by
      by_cases ht : t ∈ (chain p).times N.mod
      · simpa only [indicator_of_mem ht, tentFunction₂] using near _
      · simp [ht]
  have total : (chain p).total N (exactCut N 0 0) = S := by
    rw [← hS.2, one, Chain.total]
    congr 1 with t
    congr 1
    · exact congrFun (indicator_congr fun t ht => by simp [exactCut, stepAt, move_ball_eq, V.step_eq s mem ht]) t
    · simp [exactCut, stepAt, AtomicBall.density_of_rank (B := (0 : AtomicBall n N)) (chain p).dim_ne_zero.symm, step, Pi.one_def]
  have size (k) (m : k ∈ Icc 2⁻¹ 2) := abs_le.1 (norm_sub_le_of_le (E := ℝ) (err k m) ((h k m).size p))
  have h₁ := abs_le.1 (abs_sum_mul_le sum (by positivity) fun i => err _ (hk i))
  have h₂ := abs_le.1 (close.trans (mul_le_mul_of_nonneg_left (c := 6 * J * (1 + 2 * η) * majorant p)
    (by linarith [(size 2 (by norm_num)).2, (size 1 (by norm_num)).1, (size 2⁻¹ (by norm_num)).2]) hη.le))
  simp only [mul_add (a _), Finset.sum_add_distrib] at h₁
  exact abs_le.2 ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩

theorem exists_negligible_tail (ψ : 𝓢(Euc (Fin n), ℝ)) (D : ℕ) {ι : Type} (R : ι → ℝ) :
    ∃ η : ι → ℝ, Negligible R η ∧ ∀ i u, big (R i) ≤ ‖u‖ → (1 + ‖u‖) ^ D * ψ u ≤ η i := by
  have pos (i K) : 0 ≤ Schwartz.size (K + D) ψ / big (R i) ^ K := div_nonneg (Schwartz.size_nonneg ..) (pow_pos (big_pos _) K).le
  refine ⟨fun i => ⨅ K, Schwartz.size (K + D) ψ / big (R i) ^ K, fun K => ⟨Schwartz.size (K + D) ψ, fun i => ?_⟩, fun i u l => le_ciInf fun K => ?_⟩
  · rw [norm_of_nonneg (le_ciInf (pos i)), ← le_div_iff₀' (pow_pos (big_pos _) K)]
    exact ciInf_le ⟨0, forall_mem_range.2 (pos i)⟩ K
  · have := big_pos (R i)
    grw [le_div_iff₀' (by positivity), le_norm_self (ψ u), l.trans (le_add_of_nonneg_left zero_le_one), ← mul_assoc, ← pow_add, Schwartz.apply_le_size]

theorem exists_exactHodge (support : ∀ {u}, β u ≠ 0 → ‖u‖ ≤ 1) (transform : ∀ ξ, ψ ξ = (𝓕 (fun u => (β u : ℂ)) ξ).re) (nonneg : ∀ u, 0 ≤ ψ u)
    (pos : 0 < ψ 0) : ∃ C : ℕ, ∀ {ι : Type} {R r : ι → ℝ}, Bounded R r → ∃ (H u : ι → P → ℝ) (a b ρ J ε : ι → ℝ),
    BoundedSize R H ∧ BoundedSize R u ∧ (∀ i, Dominates (H i) (u i)) ∧ Bounded R a ∧ Bounded R b ∧ Bounded R ρ ∧ Bounded R J ∧ Negligible R ε ∧
    (∀ i, 1 ≤ ρ i ∧ r i ≤ ρ i) ∧
    (∀ i p, z p = 0 → chain p ∈ Omega N (r i) → |u i p - (chain p).total N (exactCut N 0 0)| ≤ ε i * majorant p) ∧
    ∀ i p, ∀ s ≤ r i, ∀ t ∈ (chain p).times N.mod, Ample.Central s ((chain p).ball N t) →
      |H i p - a i * t - b i * (chain p).before N.mod t (Test.cell (stretch (ρ i) ψ) 0 (N.den : ℚ)⁻¹)| ≤
        J i * (z p + stay N (big s ^ C) (chain p)) + ε i * majorant p := by
  obtain ⟨p₀⟩ := Divisors.nonempty P
  obtain ⟨C, C1, b₀, hb, avg⟩ := exists_averages N (chain p₀).dim_ne_zero support transform nonneg pos
  obtain ⟨D, hodge⟩ := exists_isHodge N P
  obtain ⟨K, sum⟩ := exists_sum_hodge P N
  refine ⟨C, fun {ι R r} br => ?_⟩
  obtain ⟨ρ, bρ, hρ⟩ : ∃ ρ : ι → ℝ, Bounded R ρ ∧ ∀ i, big (r i) ^ C ≤ ρ i := ⟨fun i => big (r i) ^ C, by fun_prop, fun _ => le_rfl⟩
  have rρ (i) := (le_self_pow₀ (one_le_big (r i)) (by omega)).trans (hρ i)
  have ρ1 (i) := (one_le_big _).trans (rρ i)
  have ρ0 (i) := one_pos.trans_le (ρ1 i)
  have coef (i) : |b₀ / ρ i ^ n| ≤ b₀ := (abs_of_pos (div_pos hb (pow_pos (ρ0 i) n))).trans_le (div_le_self hb.le (one_le_pow₀ (ρ1 i)))
  obtain ⟨X, bX, hX⟩ : ∃ X : ι → ℝ, Bounded R X ∧
      ∀ i, max (max 96 (N.size : ℝ)) (max (ρ i * big (R i)) (b₀ * (((1 + 0 + ρ i) * (1 + 1)) ^ D * Schwartz.size D ψ))) ≤ X i :=
    ⟨_, And.symm ⟨fun _ => le_rfl, by have := Bounded.self (R := R); fun_prop⟩⟩
  simp only [max_le_iff, forall_and] at hX
  obtain ⟨⟨X₁, X₂⟩, X₃, X₄⟩ := hX
  have X0 (i) : 0 < X i := by linarith [X₁ i]
  obtain ⟨η₀, n₀, tail⟩ := exists_negligible_tail ψ D R
  have n₁ : Negligible R fun i => exp (-X i) := by
    simpa using negligible_exp_neg (Bounded.self.of_abs_le fun i => (abs_le_big (R i)).trans ((le_mul_of_one_le_left (big_pos _).le (ρ1 i)).trans (X₃ i)))
      (fun i => (X0 i).le) one_pos
  obtain ⟨η, nη, hη⟩ : ∃ η : ι → ℝ, Negligible R η ∧ ∀ i, max (exp (-X i)) (b₀ * ρ i ^ D * η₀ i) ≤ η i :=
    ⟨_, n₁.max (Bounded.mul_negligible (f := fun i => b₀ * ρ i ^ D) (by fun_prop) n₀), fun _ => le_rfl⟩
  have η0 (i) : 0 < η i := (exp_pos _).trans_le (le_of_max_le_left (hη i))
  have V (i) := avg (hρ i) ((le_mul_of_one_le_right (ρ0 i).le (one_le_big _)).trans (X₃ i))
  choose H u a b sH su dom ha hb' sharp thin using fun i => sum (V i) (pow_pos (X0 i) D).le (η0 i) <|
    hodge (V i) (X₁ i) (X₂ i) (le_of_max_le_left (hη i))
      (by
        have := Schwartz.size_nonneg D ψ
        have := ρ0 i
        grw [average, Test.seminorm_smul, Test.seminorm_cell_le, size_stretch_le this (a := 0) (f := ψ) (by simp [stretch_apply this.ne']), ← X₄]
        gcongr
        exacts [coef i, by simp, inv_le_one_of_one_le₀ (ρ1 i)])
      fun x l => by
        have p := ρ0 i
        have := nonneg ((ρ i)⁻¹ • 𝔸.real x)
        have e : ‖𝔸.real x‖ = ρ i * ‖(ρ i)⁻¹ • 𝔸.real x‖ := by simp [norm_smul, abs_of_pos p, p.ne']
        rw [average, Test.smul_apply, Test.cell_apply _ _ (inv_ne_zero N.den_ne_zero), stretch_apply p.ne']
        split_ifs
        · grw [← le_of_max_le_right (hη i), ← tail i _ (le_of_mul_le_mul_left (((X₃ i).trans l).trans_eq e) p), smul_eq_mul, le_of_abs_le (coef i),
            show 1 + ‖𝔸.real x‖ ≤ ρ i * (1 + ‖(ρ i)⁻¹ • 𝔸.real x‖) by linarith [ρ1 i], mul_pow]
          linarith
        · simp [(η0 i).le]
  have bη := nη.bounded
  refine ⟨H, u, a, fun i => b i * (b₀ / ρ i ^ n), ρ, fun i => K * X i ^ D, fun i => (K * X i ^ D + 6 * X i ^ D * (1 + 2 * η i)) * η i,
    ⟨_, And.symm ⟨sH, by fun_prop⟩⟩, ⟨_, And.symm ⟨su, by fun_prop⟩⟩, dom, .of_le_const _ ha, .mul (.of_le_const _ hb') (.of_le_const _ coef), bρ, by fun_prop,
    Bounded.mul_negligible (by fun_prop) nη, fun i => ⟨ρ1 i, (le_big _).trans (rρ i)⟩, sharp, fun i p s sr t ht cen => ?_⟩
  have smul (x : ℝ) (φ) : (chain p).before N.mod t (x • φ) = x * (chain p).before N.mod t φ := by
    simp [Chain.before, ← mul_sub, MeasureTheory.integral_const_mul, mul_add, mul_assoc]
  have := X0 i
  have := η0 i
  have := majorant_pos p
  grw [mul_assoc (b i), ← smul, ← average, thin i p s sr t ht cen]
  linarith [show 0 ≤ 6 * X i ^ D * (1 + 2 * η i) * η i * majorant p by positivity]

end Grand.Entry
