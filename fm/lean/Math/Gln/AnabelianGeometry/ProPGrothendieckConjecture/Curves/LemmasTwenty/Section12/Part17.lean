import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.R Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem eventually_exists_root_inv_prime {x : ℝ} (h : x < 1) (N : ℕ) : ∀ᶠ b : ℕ in atTop, ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ σ ^ p ^ b = (p : ℝ)⁻¹ ∧ x ≤ σ ^ N ∧ ∀ k : ℕ, (p : ℝ) ^ (-(k / p ^ b : ℝ)) = σ ^ k := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have t := (((Real.continuousAt_const_rpow (a := p) (by positivity)).tendsto.comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt p1)).neg).pow N).eventually_const_le (u := x) (by simpa)
  refine t.mono fun b o => ?_
  have e (k : ℕ) : (p : ℝ) ^ (-(k / p ^ b : ℝ)) = ((p : ℝ) ^ (-(p ^ b : ℝ)⁻¹)) ^ k := by rw [← Real.rpow_mul_natCast (by positivity), neg_mul, div_eq_inv_mul]
  exact ⟨(p : ℝ) ^ (-(p ^ b : ℝ)⁻¹), by positivity, Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity)), by rw [← e, Nat.cast_pow, div_self (by positivity), Real.rpow_neg_one], o, e⟩
theorem d5_num {σ ρ x y π : ℝ} {M d i K A : ℕ} (σ0 : 0 < σ) (σ1 : σ < 1) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (h : σ ≤ ρ ^ p ^ 2) (y0 : 0 ≤ y) (π0 : 0 ≤ π) (hy : y ^ (p - 1) = σ ^ p ^ (i + 1)) (d0 : d ≠ 0) (l : K + d ≤ p ^ i)
    (hx : max π x ≤ σ ^ (p ^ (i + 1) * d + M + (p - 1) * d + K * p ^ A + 2)) : σ ≤ ρ ∧ x / ρ ≤ ρ ^ M * ρ ^ ((p - 1) * d) * σ ^ K ∧ y / ρ ≤ ρ ^ ((p - 1) * d) * σ ^ K ∧
      π ≤ (y / ρ) ^ ((p - 1) * d) * (ρ ^ M * ρ ^ ((p - 1) * d) * σ ^ K) ∧ π ^ 2 ≤ π * (y ^ ((p - 1) * d) / ρ ^ 2) * σ ^ K ∧ π * (y ^ ((p - 1) * d) / ρ ^ 2) ≤ (σ ^ K) ^ p ^ A := by
  have mo {a c : ℕ} (h : a ≤ c) : σ ^ c ≤ σ ^ a := pow_le_pow_of_le_one σ0.le σ1.le h
  have a : σ ≤ ρ := h.trans (pow_le_of_le_one ρ0 ρ1 (NeZero.ne _))
  have r0 := σ0.trans_le a
  have b (n) := pow_le_pow_left₀ σ0.le a n
  have K1 : K ≤ K * p ^ A := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos A)
  have p1 := hp.out.one_lt
  obtain ⟨h1, h2⟩ := max_le_iff.1 hx
  have e : y ^ ((p - 1) * d) = σ ^ (p ^ (i + 1) * d) := by rw [pow_mul, hy, ← pow_mul]
  have y1 : y ≤ σ ^ p ^ i := le_of_pow_le_pow_left₀ (n := p - 1) (by omega) (by positivity) (by rw [hy, ← pow_mul, pow_succ p]; exact mo (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ r0]
    refine (h2.trans (mo (a := M + (p - 1) * d + K + 1) (by omega))).trans ?_
    rw [pow_succ, pow_add, pow_add]
    gcongr
  · rw [div_le_iff₀ r0, mul_right_comm, ← pow_succ, mul_comm]
    refine (y1.trans (mo l)).trans ?_
    rw [pow_add σ]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ σ0.le h d).trans ((pow_mul ρ _ _).ge.trans (pow_le_pow_of_le_one ρ0 ρ1 ?_))) (by positivity)
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith [Nat.sub_le p 1]) d0.bot_lt
  · rw [div_pow, e, mul_comm (ρ ^ M), mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    refine (h1.trans (mo (a := p ^ (i + 1) * d + (M + K)) (by omega))).trans ?_
    rw [pow_add σ, pow_add σ]
    gcongr
  · rw [sq π, mul_assoc, e]
    refine mul_le_mul_of_nonneg_left ((h1.trans (mo (a := p ^ (i + 1) * d + K) (by omega))).trans ?_) π0
    rw [pow_add σ]
    gcongr
    exact le_div_self (by positivity) (by positivity) (pow_le_one₀ ρ0 ρ1)
  · rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_mul]
    refine ((mul_le_of_le_one_right π0 (pow_le_one₀ σ0.le σ1.le)).trans (h1.trans (mo (a := K * p ^ A + 2) (by omega)))).trans ?_
    rw [pow_add σ]
    gcongr
theorem exists_teichmuller_neg_pow_mul_natCast_pow_sub_lt_one {ω : Qb p} {n : ℕ} (o : ‖ω‖ = 1) (pn : ¬ p ∣ n) (A C g : ℕ) : ‖(n : Qb p)‖ = 1 ∧ ∃ t : Qb p, PadicElementCondition t ∧ ‖t‖ = 1 ∧ ‖(-t) ^ p ^ C * n ^ p ^ A - ω ^ p ^ A * ω ^ g‖ < 1 := by
  have n1 : ‖(n : Qb p)‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]; exact pn
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (ω ^ p ^ A * ω ^ g / n ^ p ^ A) (pow_pos hp.out.pos C)
  have x1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ C))).1 (by rw [← norm_pow, e]; simp [o, n1])
  obtain ⟨t, t1, t2⟩ := exists_teichmuller_norm_sub_lt_one (a := -x) (by simp [x1])
  have t3 : ‖t‖ = 1 := by simpa [x1] using c2_eq (x := t) (y := -x) (by rwa [norm_sub_rev, norm_neg, x1])
  refine ⟨n1, t, t1, t3, ?_⟩
  rw [← (eq_div_iff (pow_ne_zero _ (norm_pos_iff.1 (n1 ▸ one_pos)))).1 e, ← sub_mul, norm_mul, norm_pow, n1, one_pow, mul_one]
  exact (norm_pow_sub_pow_le_of_norm_le_one₂ (by simp [t3]) x1.le _).trans_lt (by rwa [neg_sub_comm])
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F}
include na
theorem abv_pow_sub_pow_le_abv_sub₂ (a1 : v a ≤ 1) (b1 : v b ≤ 1) (n : ℕ) : v (a ^ n - b ^ n) ≤ v (a - b) := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) by ring]
    refine c5_ad na ?_ ?_ <;> rw [map_mul]
    exacts [(mul_le_of_le_one_left (v.nonneg _) a1).trans i, mul_le_of_le_one_left (v.nonneg _) ((map_pow v b n).trans_le (pow_le_one₀ (v.nonneg _) b1))]
theorem valuation_sub_smul_le_of_three_approx [Algebra (Qb p) F] (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {X Λ ψ : F} {κ ϱ c β : Qb p} {ε : ℝ} (e : β = κ * ϱ * c) (ε1 : ε ≤ 1) (b1 : v b = 1) (ψ1 : v ψ ≤ 1)
    (h1 : v (a * b - κ • (X * Λ)) ≤ ‖β‖ * ε) (h2 : v (X - c • ψ) ≤ ‖c‖ * ε) (h3 : v (Λ - ϱ • b) ≤ ε * ‖ϱ‖) : v (a - β • ψ) ≤ ‖β‖ * ε := by
  have x : v X ≤ ‖c‖ := by
    simpa using c5_ad na (h2.trans (mul_le_of_le_one_right (norm_nonneg _) ε1)) ((absoluteValue_smul_field vc c ψ).trans_le (mul_le_of_le_one_right (norm_nonneg _) ψ1))
  rw [← mul_one (v _), ← b1, ← map_mul, show (a - β • ψ) * b = a * b - κ • (X * Λ) + (κ • (X * (Λ - ϱ • b)) + (κ * ϱ) • ((X - c • ψ) * b)) by simp only [e, Algebra.smul_def, map_mul]; ring]
  refine c5_ad na h1 (c5_ad na ?_ ?_) <;> rw [absoluteValue_smul_field vc, map_mul, e]
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul x h3 (v.nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by simp only [norm_mul]; ring)
  · rw [b1, mul_one, norm_mul _ c, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
end ProPGrothendieck.CurveTowers.T.L
