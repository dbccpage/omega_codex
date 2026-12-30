import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
section
open Polynomial Finset
noncomputable section
namespace CellEstimates

def twistedMoment (z : ℂ) (i : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun k => (z ^ k * (k : ℂ) ^ i) • LinearMap.id

theorem moment_monomial (z : ℂ) (i k : ℕ) (a : ℂ) :
    twistedMoment z i (monomial k a) = z ^ k * (k : ℂ) ^ i * a := by
  simp [twistedMoment, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem moment_eq_sum (z : ℂ) (i : ℕ) (p : ℂ[X]) {N : ℕ} (h : p.natDegree < N) :
    twistedMoment z i p = ∑ k ∈ range N, p.coeff k * z ^ k * (k : ℂ) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h, map_sum]
  exact sum_congr rfl fun k _ => by rw [moment_monomial]; ring

theorem twistedMoment_zero (z : ℂ) (p : ℂ[X]) : twistedMoment z 0 p = p.eval z := by
  rw [moment_eq_sum z 0 p (Nat.lt_succ_self _), eval_eq_sum_range]; simp

theorem twistedMoment_mul (z : ℂ) (i : ℕ) (p q : ℂ[X]) :
    twistedMoment z i (p * q) = ∑ a ∈ range (i + 1), twistedMoment z a p * twistedMoment z (i - a) q * (i.choose a : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => simp only [add_mul, map_add, h, h', sum_add_distrib]
  | monomial k a =>
    induction q using Polynomial.induction_on' with
    | add q q' h h' => simp only [mul_add, add_mul, map_add, h, h', sum_add_distrib]
    | monomial l b =>
      rw [monomial_mul_monomial]
      simp only [moment_monomial]
      push_cast
      rw [add_pow, mul_sum, sum_mul]
      exact sum_congr rfl fun a _ => by ring

def l1 (p : ℂ[X]) : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖

theorem l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p := sum_nonneg fun _ _ => norm_nonneg _

theorem sum_le_l1 (p : ℂ[X]) (s : Finset ℕ) : ∑ k ∈ s, ‖p.coeff k‖ ≤ l1 p := by
  rw [← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => norm_nonneg _
  simpa using (mem_filter.1 hk).2

theorem l1_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  unfold l1
  refine (sum_le_sum fun k _ => (by rw [finset_sum_coeff]; exact norm_sum_le _ _ :
    ‖(∑ i ∈ s, f i).coeff k‖ ≤ ∑ i ∈ s, ‖(f i).coeff k‖)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_l1 _ _

theorem l1_monomial (k : ℕ) (a : ℂ) : l1 (monomial k a) ≤ ‖a‖ := by
  by_cases h : a = 0
  · simp [h, l1]
  · simp [l1, support_monomial k h]

theorem l1_mul (p q : ℂ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  rw [Polynomial.mul_eq_sum_sum]
  refine (l1_sum _ _).trans ?_
  conv_rhs => rw [l1, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (l1_sum _ _).trans ?_
  conv_rhs => rw [l1, mul_sum]
  exact sum_le_sum fun j _ => (l1_monomial _ _).trans (norm_mul_le _ _)

theorem l1_one : l1 1 ≤ 1 := by simpa using l1_monomial 0 1

theorem l1_pow {p : ℂ[X]} {c : ℝ} (h : l1 p ≤ c) (n : ℕ) : l1 (p ^ n) ≤ c ^ n := by
  induction n with
  | zero => simpa using l1_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (mul_le_mul ih h (l1_nonneg _) ((l1_nonneg _).trans ih))

theorem l1_one_sub (p : ℂ[X]) : l1 (1 - p) ≤ 1 + l1 p := by
  unfold l1
  refine (sum_le_sum fun k _ => (by rw [coeff_sub]; exact norm_sub_le _ _ :
    ‖(1 - p).coeff k‖ ≤ ‖(1 : ℂ[X]).coeff k‖ + ‖p.coeff k‖)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add ((sum_le_l1 _ _).trans l1_one) (sum_le_l1 _ _)

def Tm (z : ℂ) (δ : ℝ) (p : ℂ[X]) (s : ℕ) (c lam : ℝ) : Prop :=
  ∀ i, ‖twistedMoment z i p‖ ≤ c * lam ^ i * δ ^ (s - i)

theorem Tm.mul {z : ℂ} {δ : ℝ} {p q : ℂ[X]} {s t : ℕ} {c c' lam mu : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hp : Tm z δ p s c lam) (hq : Tm z δ q t c' mu) :
    Tm z δ (p * q) (s + t) (c * c') (lam + mu) := by
  intro i
  rw [twistedMoment_mul, add_pow, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  have ha' := mem_range.1 ha
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have h2 : δ ^ (s - a) * δ ^ (t - (i - a)) ≤ δ ^ (s + t - i) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc _ ≤ (c * lam ^ a * δ ^ (s - a)) * (c' * mu ^ (i - a) * δ ^ (t - (i - a))) * (i.choose a) := by
        gcongr
        · exact hp a
        · exact hq _
    _ = c * c' * (lam ^ a * mu ^ (i - a) * (i.choose a)) * (δ ^ (s - a) * δ ^ (t - (i - a))) := by ring
    _ ≤ _ := by gcongr

theorem Tm.base {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) (p : ℂ[X]) {c : ℝ} {N : ℕ} (hc : l1 p ≤ c)
    (hN : p.natDegree ≤ N) : Tm z δ p 0 c N := by
  intro i
  rw [moment_eq_sum z i p (Nat.lt_succ_of_le hN)]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ range (N + 1), ‖p.coeff k * z ^ k * (k : ℂ) ^ i‖ ≤ ‖p.coeff k‖ * (N : ℝ) ^ i := by
    intro k hk
    have : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_natCast]
    gcongr
  refine (sum_le_sum this).trans ?_
  rw [← sum_mul, Nat.zero_sub, pow_zero, mul_one]
  gcongr
  exact (sum_le_l1 _ _).trans hc

theorem Tm.one {z : ℂ} {δ : ℝ} {p : ℂ[X]} {c lam : ℝ} (h : Tm z δ p 0 c lam)
    (h0 : ‖p.eval z‖ ≤ c * δ) : Tm z δ p 1 c lam := by
  intro i
  rcases i with _ | i
  · simpa [twistedMoment_zero] using h0
  · simpa using h (i + 1)

theorem Tm.pow {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} {p : ℂ[X]} {c lam : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hc : 0 ≤ c) (hl : 0 ≤ lam) (hp : Tm z δ p 1 c lam) (n : ℕ) :
    Tm z δ (p ^ n) n (c ^ n) (n * lam) := by
  induction n with
  | zero => simpa using Tm.base hz δ 1 l1_one (N := 0) (by simp)
  | succ n ih =>
    have := ih.mul h0 h1 (by positivity) hc (by positivity) hl hp
    rw [pow_succ, pow_succ]
    push_cast
    rwa [add_mul, one_mul]

theorem exists_weights (K : ℕ) (hK : 1 ≤ K) (L : ℕ) (hL : 1 ≤ L) : ∃ W : ℂ[X],
    W.natDegree ≤ K ^ 2 * L ∧ l1 W ≤ K * 2 ^ K ∧ twistedMoment 1 0 W = 1 ∧
    (∀ i, 0 < i → i < K → twistedMoment 1 i W = 0) ∧
    ∀ (z : ℂ) (η : ℝ), ‖z‖ = 1 → 0 < η → η ≤ ‖z - 1‖ →
      Tm z (min 1 (2 / (L * η))) W K (K * 2 ^ K) (2 * K ^ 2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set P : ℂ[X] := ∑ k ∈ range L, monomial k (L : ℂ)⁻¹ with hP
  have dP : P.natDegree ≤ L := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (mem_range.1 hk).le
  have lP : l1 P ≤ 1 := by
    refine (l1_sum _ _).trans ((sum_le_sum fun k _ => l1_monomial _ _).trans ?_)
    simp [mul_inv_cancel₀ hL'.ne']
  have eP : ∀ z, P.eval z = (L : ℂ)⁻¹ * ∑ k ∈ range L, z ^ k := fun z => by
    simp [hP, eval_finset_sum, mul_sum]
  have dU : (1 - P ^ K).natDegree ≤ K * L := (natDegree_sub_le _ _).trans
    (max_le (by simp) (natDegree_pow_le.trans (Nat.mul_le_mul_left _ dP)))
  have lU : l1 (1 - P ^ K) ≤ 2 := (l1_one_sub _).trans (by have := l1_pow lP K; simp at this; linarith)
  set Q : ℂ[X] := ∑ i ∈ range K, (1 - P ^ K) ^ i with hQ
  have hW : P ^ K * Q = 1 - (1 - P ^ K) ^ K := by
    have := mul_neg_geom_sum (1 - P ^ K) K
    rwa [sub_sub_cancel] at this
  have dQ : Q.natDegree ≤ K ^ 2 * L := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    natDegree_pow_le.trans (by
      rw [pow_two, mul_assoc]; exact Nat.mul_le_mul (mem_range.1 hk).le dU)
  have lQ : l1 Q ≤ K * 2 ^ K := by
    refine (l1_sum _ _).trans ((sum_le_sum fun k hk => (l1_pow lU k).trans
      (pow_le_pow_right₀ one_le_two (mem_range.1 hk).le)).trans ?_)
    simp
  have h1 : Tm 1 0 ((1 - P ^ K) ^ K) K (2 ^ K) (K * (K * L : ℕ)) := by
    refine Tm.pow (by simp) le_rfl zero_le_one zero_le_two (by positivity)
      ((Tm.base (by simp) 0 _ lU dU).one ?_) K
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL'.ne'
    simp [eP, inv_mul_cancel₀ this]
  have h2 : ∀ i < K, twistedMoment 1 i ((1 - P ^ K) ^ K) = 0 := fun i hi => by
    have := h1 i
    rw [zero_pow (by omega), mul_zero] at this
    exact norm_le_zero_iff.1 this
  refine ⟨P ^ K * Q, ?_, ?_, ?_, fun i hi hi' => ?_, fun z η hz hη hη' => ?_⟩
  · rw [hW]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_pow_le.trans (by
      rw [pow_two, mul_assoc]; exact Nat.mul_le_mul_left _ dU)))
  · refine (l1_mul _ _).trans ?_
    have := l1_pow lP K
    rw [one_pow] at this
    nlinarith [l1_nonneg Q, l1_nonneg (P ^ K)]
  · rw [hW, map_sub, h2 0 hK, twistedMoment_zero]; simp
  · rw [hW, map_sub, h2 i hi', ← monomial_zero_one, moment_monomial]; simp [hi.ne']
  · have hδ : 0 ≤ min 1 (2 / (L * η)) := by positivity
    have hb := Tm.base hz (min 1 (2 / (L * η))) P lP dP
    have hz1 : ‖P.eval z‖ ≤ 1 * min 1 (2 / (L * η)) := by
      rw [one_mul]
      refine le_min (by simpa [twistedMoment_zero] using hb 0) ?_
      have hne : z ≠ 1 := fun h => by simp [h] at hη'; linarith
      rw [eP, geom_sum_eq hne, norm_mul, norm_div, norm_inv, Complex.norm_natCast]
      have : ‖z ^ L - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [hz]; norm_num)
      calc _ ≤ (L : ℝ)⁻¹ * (2 / η) := by gcongr
        _ = _ := by field_simp
    have := ((hb.one hz1).pow hz hδ (min_le_left _ _) zero_le_one hL'.le K).mul hδ (min_le_left _ _)
      (by positivity) (by positivity) (by positivity) (by positivity) (Tm.base hz _ Q lQ dQ)
    intro i
    refine (this i).trans ?_
    simp only [one_pow, one_mul, add_zero]
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    gcongr
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hK') (zero_le_one.trans hK')) hL'.le]
end CellEstimates
end
end
section
open Polynomial Finset
noncomputable section
namespace CellEstimates
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem line_deriv {K i : ℕ} (hi : i ≤ K) {G : V → ℂ} (hG : ContDiff ℝ K G) (x v : V) (s : ℝ) :
    ‖iteratedDeriv i (fun s : ℝ => G (x + s • v)) s‖ ≤
      ‖iteratedFDeriv ℝ i G (x + s • v)‖ * ‖v‖ ^ i := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h1 : ContDiff ℝ K fun y => G (x + y) := hG.comp (contDiff_const.add contDiff_id)
  have := (ContinuousLinearMap.toSpanSingleton ℝ v).iteratedFDeriv_comp_right h1 s
    (i := i) (by exact_mod_cast hi)
  rw [iteratedFDeriv_comp_add_left] at this
  have e : (fun s : ℝ => G (x + s • v)) =
      (fun y => G (x + y)) ∘ ContinuousLinearMap.toSpanSingleton ℝ v := by
    ext s; simp
  rw [e, this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

theorem line_taylor {K : ℕ} (hK : 1 ≤ K) {G : V → ℂ} (hG : ContDiff ℝ K G) (x v : V) {N h B : ℝ}
    (hN : 0 < N) (hv : ‖v‖ ≤ h)
    (hB : ∀ i ≤ K, ∀ y ∈ Metric.closedBall x (N * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) :
    ∃ a : ℕ → ℂ, a 0 = G x ∧ (∀ i < K, ‖a i‖ ≤ h ^ i * B) ∧
      ∀ s ∈ Set.Icc 0 N, ‖G (x + s • v) - ∑ i ∈ range K, a i * (s : ℂ) ^ i‖ ≤ (N * h) ^ K * B := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hh : 0 ≤ h := (norm_nonneg _).trans hv
  set g : ℝ → ℂ := fun s => G (x + s • v) with hg
  have hgc : ContDiff ℝ (n + 1 : ℕ) g :=
    hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) x (Metric.mem_closedBall_self (by positivity)))
  have hd : ∀ i ≤ n + 1, ∀ s ∈ Set.Icc 0 N,
      ‖iteratedDerivWithin i g (Set.Icc 0 N) s‖ ≤ h ^ i * B := by
    intro i hi s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hN)
      (hgc.of_le (by exact_mod_cast hi)).contDiffAt hs]
    refine (line_deriv hi hG x v s).trans ?_
    rw [mul_comm]
    gcongr
    refine hB i hi _ ?_
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1]
    gcongr
    exact hs.2
  refine ⟨fun i => ((i.factorial : ℝ)⁻¹ : ℝ) • iteratedDerivWithin i g (Set.Icc 0 N) 0,
    by simp [hg], fun i hi => ?_, fun s hs => ?_⟩
  · rw [norm_smul]
    have : ‖(i.factorial : ℝ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Real.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos)
    exact (mul_le_mul this (hd i hi.le 0 ⟨le_rfl, hN.le⟩) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  · have := taylor_mean_remainder_bound (f := g) (n := n) hN.le
      (by exact_mod_cast hgc.contDiffOn) hs (hd (n + 1) le_rfl)
    rw [taylor_within_apply] at this
    have e : ∑ i ∈ range (n + 1), (((i.factorial : ℝ)⁻¹ : ℝ) • iteratedDerivWithin i g (Set.Icc 0 N) 0)
        * (s : ℂ) ^ i = ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (s - 0) ^ k) •
          iteratedDerivWithin k g (Set.Icc 0 N) 0 := sum_congr rfl fun i _ => by simp; ring
    beta_reduce
    rw [e]
    refine this.trans ?_
    · rw [sub_zero, mul_pow]
      have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
      refine (div_le_self (by have := hs.1; positivity) h1).trans ?_
      have : s ^ (n + 1) ≤ N ^ (n + 1) := pow_le_pow_left₀ hs.1 hs.2 _
      nlinarith [mul_nonneg (pow_nonneg hh (n + 1)) hB0]

theorem line_weights {K : ℕ} (hK : 1 ≤ K) {G : V → ℂ} (hG : ContDiff ℝ K G) (x v : V) {N h B : ℝ}
    (hN : 0 < N) (hv : ‖v‖ ≤ h)
    (hB : ∀ i ≤ K, ∀ y ∈ Metric.closedBall x (N * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) :
    ∃ a : ℕ → ℂ, a 0 = G x ∧ (∀ i < K, ‖a i‖ ≤ h ^ i * B) ∧
      ∀ (I : Type) (t : Finset I) (c : I → ℂ) (s : I → ℝ), (∀ k ∈ t, s k ∈ Set.Icc 0 N) →
      ‖∑ k ∈ t, c k * G (x + s k • v) - ∑ i ∈ range K, a i * ∑ k ∈ t, c k * (s k : ℂ) ^ i‖ ≤
        (∑ k ∈ t, ‖c k‖) * ((N * h) ^ K * B) := by
  obtain ⟨a, h0, h1, h2⟩ := line_taylor hK hG x v hN hv hB
  refine ⟨a, h0, h1, fun I t c s hs => ?_⟩
  have : ∑ i ∈ range K, a i * ∑ k ∈ t, c k * (s k : ℂ) ^ i =
      ∑ k ∈ t, c k * ∑ i ∈ range K, a i * (s k : ℂ) ^ i := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← mul_sub, norm_mul]
  gcongr
  exact h2 _ (hs k hk)

theorem avg_line (K : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ ω : Fin (K ^ 2 * L + 1) → ℂ, ∑ k, ‖ω k‖ ≤ C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) (h B : ℝ) (x : V)
      (G : V → ℂ), ‖v‖ ≤ h → ContDiff ℝ K G →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x ((K ^ 2 * L : ℕ) * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      ‖∑ k, ω k * G (x + ((k : ℕ) : ℝ) • v) - G x‖ ≤ C * (L * h) ^ K * B ∧
      ∀ (z : ℂ) (η : ℝ), ‖z‖ = 1 → 0 < η → η ≤ ‖z - 1‖ →
        ‖∑ k, ω k * z ^ (k : ℕ) * G (x + ((k : ℕ) : ℝ) • v)‖ ≤
          C * (1 / (L * η) + L * h) ^ K * B := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set c : ℝ := K * 2 ^ K with hc
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ one_le_two)
  set d : ℝ := (2 * K ^ 2) ^ K with hd
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK'
  have hd1 : 1 ≤ d := one_le_pow₀ (by linarith)
  refine ⟨c * d * (K + 1), ?_, fun L hL => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hd1) (by linarith)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨W, hdeg, hl, m0, m1, m2⟩ := exists_weights K hK L hL
  have hsum : ∑ k : Fin (K ^ 2 * L + 1), ‖W.coeff k‖ ≤ c := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ‖W.coeff k‖)]; exact (sum_le_l1 _ _).trans hl
  have hcd : c ≤ c * d * (K + 1) := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
  refine ⟨fun k => W.coeff k, hsum.trans hcd, fun V _ _ v h B x G hv hG hB => ?_⟩
  have hh : 0 ≤ h := (norm_nonneg _).trans hv
  have hN : (0 : ℝ) < (K ^ 2 * L : ℕ) := by push_cast; positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) x (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨a, h0, h1, h2⟩ := line_weights hK hG x v hN hv hB
  have key : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k : Fin (K ^ 2 * L + 1), W.coeff k * z ^ (k : ℕ) *
      G (x + ((k : ℕ) : ℝ) • v) - ∑ i ∈ range K, a i * twistedMoment z i W‖ ≤ c * d * (L * h) ^ K * B := by
    intro z hz
    have := h2 (Fin (K ^ 2 * L + 1)) univ (fun k => W.coeff k * z ^ (k : ℕ)) (fun k => ((k : ℕ) : ℝ))
      fun k _ => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 k.2⟩
    simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.ofReal_natCast] at this
    simp only [moment_eq_sum z _ W (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
    simp only [← Fin.sum_univ_eq_sum_range] at this
    refine this.trans ?_
    have e : (((K ^ 2 * L : ℕ) : ℝ) * h) ^ K ≤ d * (L * h) ^ K := by
      rw [hd, ← mul_pow]; push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hK2) hL'.le) hh]
    calc _ ≤ c * (d * (L * h) ^ K * B) := by gcongr
      _ = _ := by ring
  refine ⟨?_, fun z η hz hη hη' => ?_⟩
  · have := key 1 (by simp)
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    have e : ∑ i ∈ range n, a (i + 1) * twistedMoment 1 (i + 1) W = 0 := sum_eq_zero fun i hi => by
      rw [m1 (i + 1) (by omega) (by simpa using hi), mul_zero]
    rw [sum_range_succ', e, m0, h0] at this
    simp only [one_pow, mul_one, zero_add] at this
    refine this.trans ?_
    have : c * d ≤ c * d * ((n + 1 : ℕ) + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    gcongr
  · have h3 := key z hz
    set X := 1 / (L * η) + L * h with hX
    have hX1 : 1 / (L * η) ≤ X := le_add_of_nonneg_right (by positivity)
    have hX2 : L * h ≤ X := le_add_of_nonneg_left (by positivity)
    have h4 : ∀ i ∈ range K, ‖a i * twistedMoment z i W‖ ≤ c * d * X ^ K * B := by
      intro i hi
      have hi' := mem_range.1 hi
      have e1 : min 1 (2 / (L * η)) ≤ 2 * K ^ 2 * X := (min_le_right _ _).trans (by
        have : 2 / (L * η) = 2 * 1 * (1 / (L * η)) := by ring
        rw [this]; gcongr)
      calc _ ≤ (h ^ i * B) * (c * (2 * K ^ 2 * L) ^ i * (min 1 (2 / (L * η))) ^ (K - i)) := by
            rw [norm_mul]; gcongr
            · exact h1 i hi'
            · exact m2 z η hz hη hη' i
        _ = c * B * ((2 * K ^ 2 * (L * h)) ^ i * (min 1 (2 / (L * η))) ^ (K - i)) := by ring
        _ ≤ c * B * ((2 * K ^ 2 * X) ^ i * (2 * K ^ 2 * X) ^ (K - i)) := by gcongr
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi'.le, mul_pow, hd]; ring
    have h5 := (norm_sum_le _ _).trans (sum_le_sum h4)
    simp only [sum_const, card_range, nsmul_eq_mul] at h5
    have h6 : c * d * (L * h) ^ K * B ≤ c * d * X ^ K * B := by gcongr
    have := norm_le_insert' (∑ k : Fin (K ^ 2 * L + 1), W.coeff k * z ^ (k : ℕ) *
      G (x + ((k : ℕ) : ℝ) • v)) (∑ i ∈ range K, a i * twistedMoment z i W)
    nlinarith

theorem interp_line {K : ℕ} (hK : 1 ≤ K) {G : V → ℂ} (hG : ContDiff ℝ K G) (x v : V) {h B ε t : ℝ}
    (hv : ‖v‖ ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i ≤ K, ∀ y ∈ Metric.closedBall x (K * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B)
    (hε : ∀ k < K, ‖G (x + (k : ℝ) • v)‖ ≤ ε) :
    ‖G (x + t • v)‖ ≤ K ^ (K + 1) * ε + (K ^ (K + 1) + 1) * ((K * h) ^ K * B) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨a, -, -, h2⟩ := line_weights hK hG x v (by linarith : (0 : ℝ) < K) hv hB
  set lam : ℕ → ℝ := fun k => (Lagrange.basis (range K) (fun k : ℕ => (k : ℝ)) k).eval t with hlam
  have hm : ∀ i < K, ∑ k ∈ range K, (lam k : ℂ) * ((k : ℝ) : ℂ) ^ i = (t : ℂ) ^ i := by
    intro i hi
    have := Lagrange.eq_interpolate (s := range K) (v := fun k : ℕ => (k : ℝ)) (f := X ^ i)
      (fun _ _ _ _ h => Nat.cast_injective h) (by simpa using hi)
    have := congrArg (eval t) this
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at this
    rw [← Complex.ofReal_pow, this]
    push_cast
    exact sum_congr rfl fun _ _ => by simp [hlam, mul_comm]
  have hl : ∀ k ∈ range K, ‖(lam k : ℂ)‖ ≤ K ^ K := by
    intro k hk
    rw [Complex.norm_real, hlam]
    simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
      norm_prod]
    refine (prod_le_prod₀ (g := fun _ => (K : ℝ)) (fun _ _ => norm_nonneg _) fun j hj => ?_).trans
      (by rw [prod_const]; exact pow_le_pow_right₀ hK' ((card_erase_le).trans (by simp)))
    have hj' : (j : ℝ) ≤ K := by exact_mod_cast (mem_range.1 (mem_of_mem_erase hj)).le
    have : (1 : ℝ) ≤ |(k : ℝ) - j| := by
      have : (k : ℤ) - j ≠ 0 := by have := ne_of_mem_erase hj; omega
      exact_mod_cast Int.one_le_abs this
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul (inv_le_one_of_one_le₀ this) (d := (K : ℝ)) ?_ (abs_nonneg _)
      zero_le_one).trans (by rw [one_mul])
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hs : ∑ k ∈ range K, ‖(lam k : ℂ)‖ ≤ K ^ (K + 1) :=
    (sum_le_sum hl).trans (by simp [pow_succ'])
  have A := h2 ℕ (range K) (fun k => lam k) (fun k => k) fun k hk =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast (mem_range.1 hk).le⟩
  have A' := h2 Unit univ (fun _ => 1) (fun _ => t) fun _ _ => ⟨ht.1, ht.2.trans hK'⟩
  have e : ∑ i ∈ range K, a i * ∑ k ∈ range K, (lam k : ℂ) * ((k : ℝ) : ℂ) ^ i =
      ∑ i ∈ range K, a i * (t : ℂ) ^ i := sum_congr rfl fun i hi => by rw [hm i (mem_range.1 hi)]
  rw [e] at A
  simp only [univ_unique, sum_singleton, one_mul, norm_one] at A'
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 hK)
  have hR : 0 ≤ (K * h) ^ K * B := (norm_nonneg _).trans A'
  have A'' : ‖∑ k ∈ range K, (lam k : ℂ) * G (x + (k : ℝ) • v)‖ ≤ K ^ (K + 1) * ε := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hε k (mem_range.1 hk)) (norm_nonneg _))).trans ?_)
    rw [← sum_mul]; gcongr
  have e1 := norm_le_insert' (G (x + t • v)) (∑ i ∈ range K, a i * (t : ℂ) ^ i)
  have e2 := norm_le_insert (∑ k ∈ range K, (lam k : ℂ) * G (x + (k : ℝ) • v))
    (∑ i ∈ range K, a i * (t : ℂ) ^ i)
  nlinarith [mul_le_mul_of_nonneg_right hs hR]
end CellEstimates
end
end
section
namespace CellEstimates

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem avg_point_le {m N : ℕ}
    (v : Fin m → V) {h : ℝ} (hv : ∀ j, ‖v j‖ ≤ h) (k : Fin m → Fin (N + 1)) :
    ‖∑ j, ((k j : ℕ) : ℝ) • v j‖ ≤ m * N * h := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j, ‖((k j : ℕ) : ℝ) • v j‖ ≤ N * h := fun j => by
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 (k j).2) (hv j) (norm_nonneg _)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun j _ => this j).trans ?_
  simp [mul_assoc]

theorem sum_prod_norm_le {N : ℕ} (ω : Fin (N + 1) → ℂ) {C : ℝ} (hC : ∑ k, ‖ω k‖ ≤ C) (m : ℕ) :
    ∑ k : Fin m → Fin (N + 1), ‖∏ j, ω (k j)‖ ≤ C ^ m := by
  simp only [norm_prod]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun _ k => ‖ω k‖)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hC _

omit [NormedSpace ℝ V] in
theorem ball_shift {Q : V → Prop} {x w : V} {r s : ℝ} (hQ : ∀ y ∈ Metric.closedBall x (r + s), Q y)
    (hw : ‖w‖ ≤ r) : ∀ y ∈ Metric.closedBall (x + w) s, Q y := fun y hy =>
  hQ y (Metric.closedBall_subset_closedBall' (by rw [dist_self_add_left]; linarith) hy)

theorem multi_b {N m : ℕ} (ω : Fin (N + 1) → ℂ) {C E h : ℝ} (hC : ∑ k, ‖ω k‖ ≤ C) (hE : 0 ≤ E)
    (G : V → ℂ) (Q : V → Prop) (v : Fin (m + 1) → V) (hv : ∀ j, ‖v j‖ ≤ h) (z : Fin (m + 1) → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) (j : Fin (m + 1))
    (H : ∀ x, (∀ y ∈ Metric.closedBall x (N * h), Q y) →
      ‖∑ k, ω k * z j ^ (k : ℕ) * G (x + ((k : ℕ) : ℝ) • v j)‖ ≤ E)
    (x : V) (hQ : ∀ y ∈ Metric.closedBall x ((m + 1 : ℕ) * N * h), Q y) :
    ‖∑ k : Fin (m + 1) → Fin (N + 1), (∏ j, ω (k j)) * (∏ j, z j ^ (k j : ℕ)) *
      G (x + ∑ j, ((k j : ℕ) : ℝ) • v j)‖ ≤ C ^ m * E := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin (N + 1)) j).sum_comp, Fintype.sum_prod_type_right]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_prod_norm_le ω hC m) hE))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have := H (x + ∑ i, ((k i : ℕ) : ℝ) • v (j.succAbove i)) (ball_shift (r := m * N * h)
    (fun y hy => hQ y (by convert hy using 2; push_cast; ring)) (avg_point_le _ (fun i => hv _) k))
  have e : ‖∏ i, z (j.succAbove i) ^ (k i : ℕ)‖ = 1 := by simp [hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (norm_nonneg _))
  rw [← mul_one ‖∏ j, ω (k j)‖, ← e, ← norm_mul, ← norm_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_succAbove _ j, Fin.sum_univ_succAbove _ j, Fin.insertNthEquiv_apply,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [add_comm (_ • v j), ← add_assoc]
  ring

theorem multi_a {N : ℕ} (ω : Fin (N + 1) → ℂ) {C E h : ℝ} (hC : ∑ k, ‖ω k‖ ≤ C) (hC1 : 1 ≤ C)
    (hE : 0 ≤ E) (hh : 0 ≤ h) (G : V → ℂ) (Q : V → Prop)
    (H : ∀ x v, ‖v‖ ≤ h → (∀ y ∈ Metric.closedBall x (N * h), Q y) →
      ‖∑ k, ω k * G (x + ((k : ℕ) : ℝ) • v) - G x‖ ≤ E) (m : ℕ) :
    ∀ (v : Fin m → V), (∀ j, ‖v j‖ ≤ h) → ∀ x, (∀ y ∈ Metric.closedBall x (m * N * h), Q y) →
    ‖∑ k : Fin m → Fin (N + 1), (∏ j, ω (k j)) * G (x + ∑ j, ((k j : ℕ) : ℝ) • v j) - G x‖ ≤
      m * C ^ m * E := by
  induction m with
  | zero => intro v _ x _; simp
  | succ m ih =>
    intro v hv x hQ
    rw [← (Fin.consEquiv (fun _ => Fin (N + 1))).sum_comp, Fintype.sum_prod_type]
    have h1 := H x (v 0) (hv 0) fun y hy => hQ y (Metric.closedBall_subset_closedBall (by
      push_cast; nlinarith [mul_nonneg (mul_nonneg m.cast_nonneg N.cast_nonneg) hh]) hy)
    have h2 : ∀ a : Fin (N + 1), ‖∑ k : Fin m → Fin (N + 1), (∏ j, ω (k j)) *
        G (x + ((a : ℕ) : ℝ) • v 0 + ∑ j, ((k j : ℕ) : ℝ) • v j.succ) - G (x + ((a : ℕ) : ℝ) • v 0)‖ ≤
        m * C ^ m * E := fun a => by
      refine ih _ (fun j => hv _) _ (ball_shift (r := N * h)
        (fun y hy => hQ y (by convert hy using 2; push_cast; ring)) ?_)
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 a.2) (hv 0) (norm_nonneg _)
        (Nat.cast_nonneg _)
    have h3 : ‖∑ a, ω a * (∑ k : Fin m → Fin (N + 1), (∏ j, ω (k j)) *
        G (x + ((a : ℕ) : ℝ) • v 0 + ∑ j, ((k j : ℕ) : ℝ) • v j.succ) - G (x + ((a : ℕ) : ℝ) • v 0))‖ ≤
        C * (m * C ^ m * E) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (h2 a) (norm_nonneg _))).trans ?_)
      rw [← Finset.sum_mul]; gcongr
    have h4 := (norm_add_le _ _).trans (add_le_add h3 h1)
    refine le_trans (le_of_eq ?_) (h4.trans ?_)
    · congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Fin.prod_univ_succ,
        Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, add_assoc, mul_assoc]
      ring
    · have : 1 ≤ C ^ (m + 1) := one_le_pow₀ hC1
      push_cast
      rw [pow_succ] at this ⊢
      nlinarith

theorem interp {K : ℕ} (hK : 1 ≤ K) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : V → ℂ) (b : Fin m → V) (x : V)
      (h B ε : ℝ) (t : Fin m → ℝ), ContDiff ℝ K G → 0 ≤ h → (∀ j, ‖b j‖ ≤ h) →
      (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x (m * K * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      (∀ k : Fin m → Fin (K + 1), ‖G (x + ∑ j, ((k j : ℕ) : ℝ) • b j)‖ ≤ ε) →
      ‖G (x + ∑ j, t j • b j)‖ ≤ C * (ε + h ^ K * B) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  induction m with
  | zero =>
    refine ⟨1, one_pos, fun V _ _ G b x h B ε t _ hh _ _ hB hε => ?_⟩
    have h1 := hε default
    have h2 := (norm_nonneg _).trans (hB 0 (by omega) x (by simp))
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1 ⊢
    nlinarith [mul_nonneg (pow_nonneg hh K) h2]
  | succ m ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨K ^ (K + 1) * C + (K ^ (K + 1) + 1) * K ^ K, by positivity,
      fun V _ _ G b x h B ε t hG hh hb ht hB hε => ?_⟩
    have hB0 := (norm_nonneg _).trans (hB 0 (by omega) x (Metric.mem_closedBall_self (by positivity)))
    have hε0 := (norm_nonneg _).trans (hε default)
    have hB' : ∀ y ∈ Metric.closedBall x ((m + 1 : ℕ) * K * h), ∀ i ≤ K,
      ‖iteratedFDeriv ℝ i G y‖ ≤ B := fun y hy i hi => hB i hi y hy
    have hw : ‖∑ j : Fin m, t j.succ • b j.succ‖ ≤ m * K * h := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => K * h) fun j _ => ?_).trans
        (by simp [mul_assoc]))
      rw [norm_smul, Real.norm_of_nonneg (ht _).1]
      exact mul_le_mul ((ht _).2.trans hK') (hb _) (norm_nonneg _) (by positivity)
    have := interp_line hK hG (x + ∑ j : Fin m, t j.succ • b j.succ) (b 0) (B := B)
      (ε := C * (ε + h ^ K * B)) (hb 0) (ht 0)
      (fun i hi y hy => ball_shift (Q := fun y => ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ B)
        (fun y hy => hB' y (by convert hy using 2; push_cast; ring)) hw y hy i hi)
      fun k hk => by
        rw [add_right_comm]
        refine ih V G _ _ h B ε _ hG hh (fun j => hb _) (fun j => ht _)
          (fun i hi y hy => ball_shift (r := K * h) (Q := fun y => ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ B)
            (fun y hy => hB' y (by convert hy using 2; push_cast; ring)) ?_ y hy i hi) fun k' => ?_
        · rw [norm_smul, Real.norm_natCast]
          exact mul_le_mul (by exact_mod_cast hk.le) (hb 0) (norm_nonneg _) (by positivity)
        · simpa [Fin.sum_univ_succ, add_assoc] using hε (Fin.cons ⟨k, by omega⟩ k')
    rw [Fin.sum_univ_succ, add_comm (t 0 • b 0), ← add_assoc]
    refine this.trans ?_
    have : (0 : ℝ) ≤ (K ^ (K + 1) + 1) * K ^ K * ε := by positivity
    rw [mul_pow]
    nlinarith
end

theorem avg_calc (K m : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ ω : (Fin m → Fin (K ^ 2 * L + 1)) → ℂ, ∑ k, ‖ω k‖ ≤ C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v : Fin m → V) (h B : ℝ) (x : V)
      (G : V → ℂ), 0 ≤ h → (∀ j, ‖v j‖ ≤ h) → ContDiff ℝ K G →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x (m * K ^ 2 * L * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      ‖∑ k, ω k * G (x + ∑ j, ((k j : ℕ) : ℝ) • v j) - G x‖ ≤ C * (L * h) ^ K * B ∧
      ∀ (z : Fin m → ℂ) (η : ℝ), (∀ j, ‖z j‖ = 1) → 0 < η → (∃ j, η ≤ ‖z j - 1‖) →
        ‖∑ k, ω k * (∏ j, z j ^ (k j : ℕ)) * G (x + ∑ j, ((k j : ℕ) : ℝ) • v j)‖ ≤
          C * (1 / (L * η) + L * h) ^ K * B := by
  obtain ⟨C, hC, H⟩ := avg_line K hK
  refine ⟨(m + 1) * C ^ (m + 1), by positivity, fun L hL => ?_⟩
  obtain ⟨ω, hω, H⟩ := H L hL
  have hCm : C ^ m ≤ C ^ (m + 1) := pow_le_pow_right₀ hC (by omega)
  have hCp : 0 ≤ C ^ (m + 1) := by positivity
  refine ⟨fun k => ∏ j, ω (k j), (sum_prod_norm_le ω hω m).trans (by
    nlinarith [mul_nonneg m.cast_nonneg hCp]), fun V _ _ v h B x G hh hv hG hB => ?_⟩
  have hB0 := (norm_nonneg _).trans (hB 0 (by omega) x (Metric.mem_closedBall_self (by positivity)))
  have hQ : ∀ y ∈ Metric.closedBall x (m * (K ^ 2 * L : ℕ) * h), ∀ i ≤ K,
      ‖iteratedFDeriv ℝ i G y‖ ≤ B := fun y hy i hi =>
    hB i hi y (by convert hy using 2; push_cast; ring)
  refine ⟨?_, fun z η hz hη ⟨j, hj⟩ => ?_⟩
  · refine (multi_a ω hω hC (E := C * (L * h) ^ K * B) (by positivity) hh G
      (fun y => ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ B)
      (fun x v hv hQ => (H V v h B x G hv hG fun i hi y hy => hQ y hy i hi).1) m v hv x hQ).trans ?_
    have : 0 ≤ C ^ (m + 1) * ((L * h) ^ K * B) := by positivity
    rw [pow_succ] at this ⊢
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := j.2; omega⟩
    refine (multi_b ω hω (E := C * (1 / (L * η) + L * h) ^ K * B) (by positivity) G
      (fun y => ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ B) v hv z hz j
      (fun x hQ => (H V _ h B x G (hv j) hG fun i hi y hy => hQ y hy i hi).2 _ η (hz j) hη hj)
      x hQ).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← pow_succ]
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg (m + 1)) hCp]

theorem avg_calc_group (K m : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ ω : (Fin m → Fin (K ^ 2 * L + 1)) → ℂ, ∑ k, ‖ω k‖ ≤ C ∧
    ∀ (V A : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup A] (ι : A →+ V)
      (e : Fin m → A) (h B : ℝ) (x : V)
      (G : V → ℂ), 0 ≤ h → (∀ j, ‖ι (e j)‖ ≤ h) → ContDiff ℝ K G →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x (m * K ^ 2 * L * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      ‖∑ k, ω k * G (x + ι (∑ j, (k j : ℕ) • e j)) - G x‖ ≤ C * (L * h) ^ K * B ∧
      ∀ (χ : AddChar A ℂ) (η : ℝ), (∀ a, ‖χ a‖ = 1) → 0 < η → (∃ j, η ≤ ‖χ (e j) - 1‖) →
        ‖∑ k, ω k * χ (∑ j, (k j : ℕ) • e j) * G (x + ι (∑ j, (k j : ℕ) • e j))‖ ≤
          C * (1 / (L * η) + L * h) ^ K * B := by
  obtain ⟨C, hC, H⟩ := avg_calc K m hK
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨ω, hω, H⟩ := H L hL
  refine ⟨ω, hω, fun V A _ _ _ ι e h B x G hh he hG hB => ?_⟩
  obtain ⟨H1, H2⟩ := H V (fun j => ι (e j)) h B x G hh he hG hB
  have hι : ∀ k : Fin m → Fin (K ^ 2 * L + 1),
      ι (∑ j, (k j : ℕ) • e j) = ∑ j, ((k j : ℕ) : ℝ) • ι (e j) := fun k => by
    simp [map_sum, Nat.cast_smul_eq_nsmul]
  refine ⟨by simpa only [hι] using H1, fun χ η hχ hη hj => ?_⟩
  have hc : ∀ k : Fin m → Fin (K ^ 2 * L + 1),
      χ (∑ j, (k j : ℕ) • e j) = ∏ j, χ (e j) ^ (k j : ℕ) := fun k => by
    have : ∀ s : Finset (Fin m), χ (∑ j ∈ s, (k j : ℕ) • e j) = ∏ j ∈ s, χ (e j) ^ (k j : ℕ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih,
          AddChar.map_nsmul_eq_pow]
    exact this _
  simpa only [hι, hc] using H2 (fun j => χ (e j)) η (fun j => hχ _) hη hj

theorem avg_point_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m N : ℕ}
    (v : Fin m → V) {h : ℝ} (hv : ∀ j, ‖v j‖ ≤ h) (k : Fin m → Fin (N + 1)) :
    ‖∑ j, ((k j : ℕ) : ℝ) • v j‖ ≤ m * N * h := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j, ‖((k j : ℕ) : ℝ) • v j‖ ≤ N * h := fun j => by
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 (k j).2) (hv j) (norm_nonneg _)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun j _ => this j).trans ?_
  simp [mul_assoc]
end CellEstimates
end
section
noncomputable section
namespace CellEstimates

theorem inv_le_norm_sub_one {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) (h1 : z ≠ 1) :
    (m : ℝ)⁻¹ ≤ ‖z - 1‖ := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hm
  have h0 : ∑ k ∈ Finset.range m, z ^ k = 0 := by rw [geom_sum_eq h1, hz, sub_self, zero_div]
  have hk : ∀ k : ℕ, ‖z ^ k - 1‖ ≤ k * ‖z - 1‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : z ^ (k + 1) - 1 = z * (z ^ k - 1) + (z - 1) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hn]; push_cast; linarith
  have h2 : ‖∑ k ∈ Finset.range m, (z ^ k - 1)‖ ≤ ∑ k ∈ Finset.range m, (m : ℝ) * ‖z - 1‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk' => (hk k).trans (by
      gcongr; exact (Finset.mem_range.1 hk').le))
  rw [Finset.sum_sub_distrib, h0] at h2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg,
    Complex.norm_natCast] at h2
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  rw [inv_le_iff_one_le_mul₀' hm']
  exact le_of_mul_le_mul_left (by linarith) hm'

open Classical in
theorem avg_family (K m : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ ω : (Fin m → Fin (K ^ 2 * L + 1)) → ℂ,
    ∀ (V A : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup A] (ι : A →+ V)
      (e : Fin m → A) (h η E : ℝ) (x : V) (ζ : A) (cc : A → ℂ) (θ₀ : AddChar A ℂ)
      (Θ : Finset (AddChar A ℂ)) (g : AddChar A ℂ → V → ℂ) (B : AddChar A ℂ → ℝ),
      0 ≤ h → 0 < η → (∀ j, ‖ι (e j)‖ ≤ h) → (∀ θ ∈ Θ, ContDiff ℝ K (g θ)) →
      (∀ θ ∈ Θ, ∀ i ≤ K, ∀ y ∈ Metric.closedBall x (m * K ^ 2 * L * h),
        ‖iteratedFDeriv ℝ i (g θ) y‖ ≤ B θ) →
      (∀ a, ‖θ₀ a‖ = 1) → (∀ θ ∈ Θ, ∀ a, ‖θ a‖ = 1) →
      (∀ θ ∈ Θ, θ ≠ θ₀ → ∃ j, η ≤ ‖(θ / θ₀) (e j) - 1‖) →
      (∀ k : Fin m → Fin (K ^ 2 * L + 1), ‖cc (∑ j, (k j : ℕ) • e j) -
        ∑ θ ∈ Θ, θ (ζ + ∑ j, (k j : ℕ) • e j) * g θ (x + ι (∑ j, (k j : ℕ) • e j))‖ ≤ E) →
      ‖∑ k, ω k * (θ₀ (∑ j, (k j : ℕ) • e j))⁻¹ * cc (∑ j, (k j : ℕ) • e j) -
        (if θ₀ ∈ Θ then θ₀ ζ * g θ₀ x else 0)‖ ≤
        C * (E + (1 / (L * η) + L * h) ^ K * ∑ θ ∈ Θ, B θ) := by
  obtain ⟨C, hC, H⟩ := avg_calc_group K m hK
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨ω, hω, H⟩ := H L hL
  refine ⟨ω, fun V A _ _ _ ι e h η E x ζ cc θ₀ Θ g B hh hη he hg hB h₀ hΘ hsep ha => ?_⟩
  set lam : (Fin m → Fin (K ^ 2 * L + 1)) → A := fun k => ∑ j, (k j : ℕ) • e j with hlam
  have hE : 0 ≤ E := (norm_nonneg _).trans (ha fun _ => 0)
  have key : ∑ k, ω k * (θ₀ (lam k))⁻¹ * cc (lam k) - (if θ₀ ∈ Θ then θ₀ ζ * g θ₀ x else 0) =
      ∑ k, ω k * (θ₀ (lam k))⁻¹ * (cc (lam k) - ∑ θ ∈ Θ, θ (ζ + lam k) * g θ (x + ι (lam k))) +
      ∑ θ ∈ Θ, θ ζ * (∑ k, ω k * (θ / θ₀) (lam k) * g θ (x + ι (lam k)) -
        if θ = θ₀ then g θ x else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    rw [Finset.sum_comm (s := Θ)]
    have : ∀ k θ, θ ζ * (ω k * (θ / θ₀) (lam k) * g θ (x + ι (lam k))) =
        ω k * (θ₀ (lam k))⁻¹ * (θ (ζ + lam k) * g θ (x + ι (lam k))) := fun k θ => by
      rw [AddChar.div_apply', AddChar.map_add_eq_mul, div_eq_mul_inv]; ring
    simp only [this]
    ring
  change ‖∑ k, ω k * (θ₀ (lam k))⁻¹ * cc (lam k) - _‖ ≤ _
  rw [key, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => ‖ω k‖ * E) fun k _ => ?_).trans ?_
    · rw [norm_mul, norm_mul, norm_inv, h₀, inv_one, mul_one]
      exact mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)
    · rw [← Finset.sum_mul]; gcongr
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ => ?_)
    obtain ⟨H1, H2⟩ := H V A ι e h (B θ) x (g θ) hh he (hg θ hθ) (hB θ hθ)
    have hB0 : 0 ≤ B θ := (norm_nonneg _).trans
      (hB θ hθ 0 (Nat.zero_le _) x (Metric.mem_closedBall_self (by positivity)))
    rw [norm_mul, hΘ θ hθ, one_mul, ← mul_assoc]
    by_cases hθ0 : θ = θ₀
    · subst hθ0
      simp only [div_self', AddChar.one_apply, mul_one, if_true]
      refine H1.trans ?_
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    · rw [if_neg hθ0, sub_zero]
      exact H2 _ η (fun a => by rw [AddChar.div_apply', norm_div, hΘ θ hθ, h₀, div_one]) hη
        (hsep θ hθ hθ0)
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

structure Fam (D : 𝓞 F) (c : (Fin n → F) → ℂ) (i₀ K : ℕ) (Λ E Bt X η₀ : ℝ)
    (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ) : Prop where
  smooth : ∀ θ ∈ Θ, ∀ x₂, ContDiff ℝ K fun x₁ => G θ (x₁, x₂)
  approx : ∀ ζ : Fin n → SIntegerRing₂ S, emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
    ‖c (fun i => (ζ i : F) / D) - ∑ θ ∈ Θ, θ ζ * G θ (emb S fun i => (ζ i : F) / D)‖ ≤ E
  deriv : ∃ B : AddChar (Fin n → SIntegerRing₂ S) ℂ → ℝ, (∀ θ ∈ Θ, ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
    ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2)) x.1‖ ≤ B θ) ∧ ∑ θ ∈ Θ, B θ ≤ Bt
  cnd : ∀ θ ∈ Θ, cond θ ≠ ⊥ ∧ (Ideal.absNorm (cond θ) : ℝ) ≤ X
  inv : ∀ θ ∈ Θ, ∀ x₁, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
    (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ η₀) → G θ (x₁, x₂) = G θ (x₁, x₂')

def archEmbeddingDiv (S : Finset (FinitePrime F)) (n : ℕ) (D : 𝓞 F) : (Fin n → SIntegerRing₂ S) →+ Arch F n where
  toFun ζ := (emb S fun i => (ζ i : F) / D).1
  map_zero' := by ext i σ; simp [emb]
  map_add' x y := by ext i σ; simp [emb, add_div]

theorem norm_char {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} (h : cond θ ≠ ⊥) (x : Fin n → SIntegerRing₂ S) :
    ‖θ x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (pow_absNorm_cond θ x)
      fun h0 => h (Ideal.absNorm_eq_zero_iff.1 h0)

theorem sep_char {θ θ₀ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {X : ℝ} {a : 𝓞 F} (ha : SU S a)
    (h : cond θ ≠ ⊥ ∧ (Ideal.absNorm (cond θ) : ℝ) ≤ X)
    (h₀ : cond θ₀ ≠ ⊥ ∧ (Ideal.absNorm (cond θ₀) : ℝ) ≤ X) (hne : θ ≠ θ₀) :
    ∃ k, (X ^ 2)⁻¹ ≤ ‖(θ / θ₀) (gen S a k) - 1‖ := by
  have h1 := cond_div_ne_bot h.1 h₀.1
  have h2 : ∃ k, (θ / θ₀) (gen S a k) ≠ 1 := by
    by_contra h3
    push Not at h3
    exact hne (div_eq_one.1 (eq_one_of_gen h1 ha h3))
  obtain ⟨k, hk⟩ := h2
  have h4 : Ideal.absNorm (cond (θ / θ₀)) ≠ 0 := fun h0 => h1 (Ideal.absNorm_eq_zero_iff.1 h0)
  refine ⟨k, le_trans ?_ (inv_le_norm_sub_one h4 (pow_absNorm_cond _ _) hk)⟩
  refine inv_anti₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero h4)) ?_
  have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => mul_ne_zero h.1 h₀.1
    (Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le (cond_mul_le θ θ₀))
  rw [map_mul] at h5
  have h6 : (Ideal.absNorm (cond (θ / θ₀)) : ℝ) ≤
    Ideal.absNorm (cond θ) * Ideal.absNorm (cond θ₀) := by exact_mod_cast h5
  rw [sq]
  exact h6.trans (mul_le_mul h.2 h₀.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.2))

theorem absv_sum_nsmul_le {m : ℕ} (e : Fin m → Fin n → SIntegerRing₂ S) {η₀ : ℝ} (h0 : 0 ≤ η₀) (v : FinitePrime F)
    (he : ∀ j i, finitePlaceAbs₂ v (e j i : F) ≤ η₀) (k : Fin m → ℕ) (i : Fin n) :
    finitePlaceAbs₂ v ((∑ j, k j • e j) i : F) ≤ η₀ := by
  simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum]
  refine finitePlaceAbs₂_sum_le v _ _ h0 fun j _ => ?_
  rw [nsmul_eq_mul, MulMemClass.coe_mul, finitePlaceAbs₂_mul]
  have : finitePlaceAbs₂ v (((k j : ℕ) : SIntegerRing₂ S) : F) ≤ 1 := by simpa using finitePlaceAbs₂_int_le_one v (k j : 𝓞 F)
  exact (mul_le_of_le_one_left (finitePlaceAbs₂_nonneg _ _) this).trans (he j i)

theorem absv_gen_le {a : 𝓞 F} {η₀ : ℝ} (h0 : 0 ≤ η₀) (v : FinitePrime F) (ha : finitePlaceAbs₂ v (a : F) ≤ η₀)
    (k : GenIx F n) (i : Fin n) : finitePlaceAbs₂ v (gen S a k i : F) ≤ η₀ := by
  by_cases hi : i = k.1
  · subst hi
    simp only [gen, Pi.single_eq_same, Subalgebra.coe_algebraMap, map_mul (algebraMap (𝓞 F) F),
      ← RingOfIntegers.coe_eq_algebraMap, finitePlaceAbs₂_mul]
    exact (mul_le_of_le_one_right (finitePlaceAbs₂_nonneg _ _) (finitePlaceAbs₂_int_le_one _ _)).trans ha
  · simpa [gen, Pi.single_eq_of_ne hi, finitePlaceAbs₂_zero] using h0

theorem norm_iota_gen {a D : 𝓞 F} {h : ℝ} (h0 : 0 ≤ h)
    (ha : ∀ (σ : RPl F) k, |σ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F) / D)| ≤ h)
    (k : GenIx F n) : ‖archEmbeddingDiv S n D (gen S a k)‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun σ => ?_
  change |σ ((gen S a k i : F) / D)| ≤ h
  by_cases hi : i = k.1
  · subst hi
    simpa only [gen, Pi.single_eq_same, Subalgebra.coe_algebraMap, map_mul (algebraMap (𝓞 F) F),
      ← RingOfIntegers.coe_eq_algebraMap] using ha σ k.2
  · simpa [gen, Pi.single_eq_of_ne hi] using h0

theorem Fam.shift {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (hF : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hD : PrimeTo S D) (hη1 : η₀ ≤ 1) (ζ l : Fin n → SIntegerRing₂ S)
    (hζ : (emb S fun i => (ζ i : F) / D).2 ∈ Omega S n i₀)
    (hl : ∀ i, ∀ v ∈ S, finitePlaceAbs₂ v (l i : F) ≤ η₀)
    (hΛ : ‖(emb S fun i => (ζ i : F) / D).1 + archEmbeddingDiv S n D l‖ ≤ Λ) :
    ‖c (fun i => ((ζ + l) i : F) / D) - ∑ θ ∈ Θ, θ (ζ + l) *
      G θ ((emb S fun i => (ζ i : F) / D).1 + archEmbeddingDiv S n D l, (emb S fun i => (ζ i : F) / D).2)‖ ≤ E := by
  have h1 : (emb S fun i => ((ζ + l) i : F) / D).1 =
      (emb S fun i => (ζ i : F) / D).1 + archEmbeddingDiv S n D l := (archEmbeddingDiv S n D).map_add ζ l
  have h0 : ∀ i (v : S), finitePlaceAbs₂ v.1 (((ζ + l) i : F) / D - (ζ i : F) / D) ≤ η₀ := by
    intro i v
    rw [← sub_div, finitePlaceAbs₂_div, hD.absValue_eq_one_of_primeTo v.2, div_one]
    simpa using hl i v.1 v.2
  have h3 : ∀ i (v : S), ‖(emb S fun i => ((ζ + l) i : F) / D).2 i v -
      (emb S fun i => (ζ i : F) / D).2 i v‖ ≤ η₀ := by
    intro i v
    have := h0 i v
    rw [finitePlaceAbs_eq_norm_embedding, map_sub] at this
    exact this
  have h4 : (emb S fun i => ((ζ + l) i : F) / D).2 ∈ Omega S n i₀ := by
    intro i v
    have h5 : finitePlaceAbs₂ v.1 ((ζ i : F) / D) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ := by
      rw [finitePlaceAbs_eq_norm_embedding]; exact hζ i v
    have h6 : finitePlaceAbs₂ v.1 (((ζ + l) i : F) / D) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ := by
      rw [← sub_add_cancel (((ζ + l) i : F) / D) ((ζ i : F) / D)]
      refine (finitePlaceAbs₂_add_le _ _ _).trans (max_le ((h0 i v).trans (hη1.trans ?_)) h5)
      exact one_le_pow₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.1).le)
    rw [finitePlaceAbs_eq_norm_embedding] at h6
    exact h6
  have h7 := hF.approx (ζ + l) ⟨by rw [h1]; exact hΛ, h4⟩
  have h8 : ∀ θ ∈ Θ, θ (ζ + l) * G θ (emb S fun i => ((ζ + l) i : F) / D) = θ (ζ + l) *
      G θ ((emb S fun i => (ζ i : F) / D).1 + archEmbeddingDiv S n D l, (emb S fun i => (ζ i : F) / D).2) :=
    fun θ hθ => by rw [← h1, ← hF.inv θ hθ _ _ h4 _ hζ h3]
  rwa [Finset.sum_congr rfl h8] at h7

theorem step1_core (S : Finset (FinitePrime F)) (n K : ℕ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (D a : 𝓞 F) (c : (Fin n → F) → ℂ) (i₀ : ℕ) (Λ Λ' E Bt X η₀ h : ℝ)
      (Θ Θ' : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ))
      (G G' : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ) (θ₀ : AddChar (Fin n → SIntegerRing₂ S) ℂ)
      (ζ : Fin n → SIntegerRing₂ S), 1 ≤ L → PrimeTo S D → SU S a → (∀ v ∈ S, finitePlaceAbs₂ v (a : F) ≤ η₀) →
      0 ≤ η₀ → η₀ ≤ 1 → 0 ≤ h → 0 < X →
      (∀ (σ : RPl F) k, |σ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F) / D)| ≤ h) →
      Λ + (n * Module.finrank ℚ F : ℕ) * K ^ 2 * L * h ≤ Λ' →
      Fam D c i₀ K Λ' E Bt X η₀ Θ G → Fam D c i₀ K Λ' E Bt X η₀ Θ' G' → θ₀ ∈ Θ → θ₀ ∉ Θ' →
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖G θ₀ (emb S fun i => (ζ i : F) / D)‖ ≤ C * (E + (X ^ 2 / L + L * h) ^ K * Bt) := by
  classical
  obtain ⟨C, hC, H⟩ := avg_family K (n * Module.finrank ℚ F) hK
  refine ⟨2 * C, by positivity, fun L D a c i₀ Λ Λ' E Bt X η₀ h Θ Θ' G G' θ₀ ζ hL hD ha ha1 hη0 hη1
    hh hX ha2 hΛ hF hF' hθ hθ' hζ => ?_⟩
  obtain ⟨ω, H⟩ := H L hL
  let q : Fin (n * Module.finrank ℚ F) ≃ GenIx F n :=
    (Fintype.equivFinOfCardEq card_genIx).symm
  let e : Fin (n * Module.finrank ℚ F) → Fin n → SIntegerRing₂ S := fun j => gen S a (q j)
  have he : ∀ j, ‖archEmbeddingDiv S n D (e j)‖ ≤ h := fun j => norm_iota_gen hh ha2 _
  set x := emb S (fun i => (ζ i : F) / D) with hx
  have h₀ := hF.cnd θ₀ hθ
  have key : ∀ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) G, Fam D c i₀ K Λ' E Bt X η₀ Θ G →
      ‖∑ k, ω k * (θ₀ (∑ j, (k j : ℕ) • e j))⁻¹ *
        c (fun i => ((ζ + ∑ j, (k j : ℕ) • e j) i : F) / D) -
        (if θ₀ ∈ Θ then θ₀ ζ * G θ₀ x else 0)‖ ≤ C * (E + (X ^ 2 / L + L * h) ^ K * Bt) := by
    intro Θ G hF
    obtain ⟨B, hB, hBt⟩ := hF.deriv
    refine (H (Arch F n) _ (archEmbeddingDiv S n D) e h (X ^ 2)⁻¹ E x.1 ζ
      (fun l => c (fun i => ((ζ + l) i : F) / D)) θ₀ Θ (fun θ y => G θ (y, x.2)) B hh
      (by positivity) he (fun θ hθ => hF.smooth θ hθ _) (fun θ hθ i hi y hy => ?_)
      (norm_char h₀.1) (fun θ hθ => norm_char (hF.cnd θ hθ).1) (fun θ hθ hne => ?_)
      (fun k => ?_)).trans ?_
    · refine hB θ hθ i hi (y, x.2) ⟨?_, hζ.2⟩
      have h1 := norm_le_norm_add_norm_sub' y x.1
      have h2 := mem_closedBall_iff_norm.1 hy
      have h3 : ‖x.1‖ ≤ Λ := hζ.1
      change ‖y‖ ≤ Λ'
      linarith
    · obtain ⟨k, hk⟩ := sep_char ha (hF.cnd θ hθ) h₀ hne
      exact ⟨q.symm k, by simpa [e] using hk⟩
    · set l := ∑ j, (k j : ℕ) • e j with hl
      have h2 : ‖archEmbeddingDiv S n D l‖ ≤ (n * Module.finrank ℚ F : ℕ) * (K ^ 2 * L : ℕ) * h := by
        have := avg_point_mem (fun j => archEmbeddingDiv S n D (e j)) he k
        simpa only [hl, map_sum, map_nsmul, Nat.cast_smul_eq_nsmul] using this
      refine hF.shift hD hη1 ζ l hζ.2 (fun i v hv => absv_sum_nsmul_le e hη0 v
        (fun j i => absv_gen_le hη0 v (ha1 v hv) _ i) _ i) ?_
      have h3 : ‖x.1‖ ≤ Λ := hζ.1
      have := norm_add_le x.1 (archEmbeddingDiv S n D l)
      rw [Nat.cast_mul (K ^ 2), Nat.cast_pow, ← mul_assoc] at h2
      linarith
    · have : 1 / (L * (X ^ 2)⁻¹) = X ^ 2 / L := by field_simp
      rw [this]
      gcongr
  have k1 := key Θ G hF
  have k2 := key Θ' G' hF'
  rw [if_pos hθ] at k1
  rw [if_neg hθ', sub_zero] at k2
  have k3 := norm_sub_norm_le (θ₀ ζ * G θ₀ x) (∑ k, ω k * (θ₀ (∑ j, (k j : ℕ) • e j))⁻¹ *
        c (fun i => ((ζ + ∑ j, (k j : ℕ) • e j) i : F) / D))
  rw [norm_sub_rev, norm_mul, norm_char h₀.1, one_mul] at k3
  linarith
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem rpow_mul_rpow_neg_add_le_two_mul_inv_sq {N ε b ς : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) (hb : 0 ≤ b)
    (hς : 2 * (b + 2) / ε + (b + 2) ≤ ς) :
    N ^ b * ((N ^ ε) ^ (-ς / 2) + N ^ (-ς)) ≤ 2 * (N ^ 2)⁻¹ := by
  have h0 : 0 < N := by linarith
  have h1 : 0 ≤ 2 * (b + 2) / ε := by positivity
  have h2 : 2 * (b + 2) ≤ ς * ε := (div_le_iff₀ hε).1 (by linarith)
  have h3 : (N ^ 2)⁻¹ = N ^ (-2 : ℝ) := by rw [Real.rpow_neg h0.le]; norm_cast
  rw [← Real.rpow_mul h0.le, mul_add, ← Real.rpow_add h0, ← Real.rpow_add h0, h3, two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith))

theorem ceil_sq_mul_div_pow_four_le_and_sq_div_ceil_le {s Y c₂ ch : ℝ} {n₀ : ℕ} (hs : 1 ≤ s) (hY : 1 ≤ Y) (hch : 0 ≤ ch)
    (h : Y ^ (n₀ + 2) ≤ s) :
    (⌈s ^ 2⌉₊ : ℝ) * (ch * Y ^ n₀ / s ^ 4) ≤ 2 * ch / s ∧
      (c₂ * Y) ^ 2 / (⌈s ^ 2⌉₊ : ℝ) ≤ c₂ ^ 2 / s := by
  have h0 : 0 < s := by linarith
  have h1 : Y ^ n₀ ≤ s := (pow_le_pow_right₀ hY (by omega)).trans h
  have h2 : Y ^ 2 ≤ s := (pow_le_pow_right₀ hY (by omega)).trans h
  have h3 := Nat.le_ceil (s ^ 2)
  have h4 := (Nat.ceil_lt_add_one (sq_nonneg s)).le
  have h5 : (⌈s ^ 2⌉₊ : ℝ) ≤ 2 * s ^ 2 := by nlinarith
  constructor
  · calc _ ≤ (2 * s ^ 2) * (ch * s / s ^ 4) := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ c₂ ^ 2 * s / s ^ 2 := by rw [mul_pow]; gcongr
      _ = _ := by field_simp

theorem exists_sUnit_finitePlaceAbs_le_and_realPlace_le [IsTotallyReal F] (hD : StDirichlet) (S : Finset (FinitePrime F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ a : 𝓞 F, SU S a ∧ (∀ v ∈ S, finitePlaceAbs₂ v (a : F) ≤ Y⁻¹) ∧
      ∀ (σ : RPl F) k, |σ ((a : F) * (RingOfIntegers.basis F k : 𝓞 F))| ≤ C * Y ^ S.card := by
  obtain ⟨C₀, hC₀, hD⟩ := hD F
  obtain ⟨C, hC, hu⟩ := exists_small_unit S
  obtain ⟨Cb, hCb⟩ := Finite.exists_le fun x : RPl F × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
    |x.1 ((RingOfIntegers.basis F x.2 : 𝓞 F) : F)|
  refine ⟨C₀ * C * |Cb|, by positivity, fun Y hY => ?_⟩
  obtain ⟨a, ha, ha1, ha2⟩ := hu Y hY
  obtain ⟨u, hb⟩ := hD a ha.1
  refine ⟨u * a, (SU.unit u).mul ha, fun v hv => ?_, fun σ k => ?_⟩
  · push_cast
    rw [finitePlaceAbs₂_mul]
    exact (mul_le_of_le_one_left (finitePlaceAbs₂_nonneg _ _) (finitePlaceAbs₂_int_le_one _ _)).trans (ha1 v hv)
  · have h1 := (hb σ).2
    rw [nrm_mul, nrm_unit, one_mul] at h1
    have h2 : nrm a ^ ((Module.finrank ℚ F : ℝ)⁻¹) ≤ nrm a := by
      refine Real.rpow_le_self_of_one_le (one_le_nrm ha.1) (inv_le_one_of_one_le₀ ?_)
      exact_mod_cast finrank_pos'
    rw [map_mul, abs_mul]
    calc _ ≤ (C₀ * (C * Y ^ S.card)) * |Cb| :=
          mul_le_mul (h1.trans (by gcongr; exact h2.trans ha2)) ((hCb (σ, k)).trans (le_abs_self _))
            (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem Fam.mono {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E E' Bt Bt' X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hE : E ≤ E') (hB : Bt ≤ Bt') :
    Fam D c i₀ K Λ E' Bt' X η₀ Θ G :=
  ⟨h.smooth, fun ζ hζ => (h.approx ζ hζ).trans hE,
    h.deriv.imp fun _ hB' => ⟨hB'.1, hB'.2.trans hB⟩, h.cnd, h.inv⟩

open Classical in
theorem Fam.split {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (ζ : Fin n → SIntegerRing₂ S)
    (hζ : emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ) :
    ‖c (fun i => (ζ i : F) / D) - if 1 ∈ Θ then G 1 (emb S fun i => (ζ i : F) / D) else 0‖ ≤
      E + ∑ θ ∈ Θ.erase 1, ‖G θ (emb S fun i => (ζ i : F) / D)‖ := by
  have h1 := h.approx ζ hζ
  set x := emb S fun i => (ζ i : F) / D
  have h2 : ∑ θ ∈ Θ, θ ζ * G θ x = (if 1 ∈ Θ then G 1 x else 0) + ∑ θ ∈ Θ.erase 1, θ ζ * G θ x := by
    split_ifs with h3
    · rw [← Finset.add_sum_erase _ _ h3]; simp
    · rw [Finset.erase_eq_of_notMem h3, zero_add]
  have h3 : ‖∑ θ ∈ Θ.erase 1, θ ζ * G θ x‖ ≤ ∑ θ ∈ Θ.erase 1, ‖G θ x‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ => by
      rw [norm_mul, norm_char (h.cnd θ (Finset.mem_of_mem_erase hθ)).1, one_mul])
  rw [h2, ← sub_sub] at h1
  have := norm_le_norm_add_norm_sub' (c (fun i => (ζ i : F) / D) - if 1 ∈ Θ then G 1 x else 0)
    (∑ θ ∈ Θ.erase 1, θ ζ * G θ x)
  linarith

open Classical in
theorem Fam.sum_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) {x : Rn S n} (hx : x ∈ box S n i₀ Λ) :
    ∑ θ ∈ Θ.erase 1, ‖G θ x‖ ≤ Bt := by
  obtain ⟨B, hB, hBt⟩ := h.deriv
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun _ _ _ => norm_nonneg _).trans ((Finset.sum_le_sum fun θ hθ => ?_).trans hBt)
  simpa using hB θ hθ 0 (Nat.zero_le _) x hx

theorem Fam.deriv_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) {x : Rn S n} (hx : x ∈ box S n i₀ Λ) {θ} (hθ : θ ∈ Θ)
    {k : ℕ} (hk : k ≤ K) : ‖iteratedFDeriv ℝ k (fun x₁ => G θ (x₁, x.2)) x.1‖ ≤ Bt := by
  obtain ⟨B, hB, hBt⟩ := h.deriv
  exact (hB θ hθ k hk x hx).trans ((Finset.single_le_sum
    (fun θ hθ => le_trans (by positivity) (hB θ hθ k hk x hx)) hθ).trans hBt)

theorem Fam.card_le {D : 𝓞 F} {c : (Fin n → F) → ℂ} {i₀ K : ℕ} {Λ E Bt X η₀ : ℝ}
    {Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)} {G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ}
    (h : Fam D c i₀ K Λ E Bt X η₀ Θ G) (hX : 0 ≤ X) :
    (Θ.card : ℝ) ≤ X ^ (2 * (n * Module.finrank ℚ F)) := by
  obtain ⟨T, hT, hc⟩ := exists_chars_finset S n ⌊X⌋₊
  have h1 : Θ ⊆ T := fun θ hθ => (hT θ).2 ⟨(h.cnd θ hθ).1, Nat.le_floor (h.cnd θ hθ).2⟩
  have h2 : (Θ.card : ℝ) ≤ (⌊X⌋₊ : ℝ) ^ (2 * (n * Module.finrank ℚ F)) := by
    exact_mod_cast (Finset.card_le_card h1).trans hc
  exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hX) _)

theorem Prop44.fam {P : Type} [TopologicalSpace P] {sz : P → ℝ} {c : (Fin n → F) → P → ℂ}
    {C₀ C₂ C₃ : ℝ} {i₀ K : ℕ} {ε ς b'' C M : ℝ} (h : Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M)
    (hε : 0 < ε) (hb : 0 ≤ b'') (hς : 2 * (b'' + 2) / ε + (b'' + 2) ≤ ς)
    {D ν : 𝓞 F} (hD : PrimeTo S D) (hB : Balanced C₀ D) (hν : PrimeTo S ν) (hn : nrm ν ≤ nrm D) :
    ∃ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → P → ℂ),
      (∀ θ ∈ Θ, Continuous (Function.uncurry (G θ))) ∧
      (∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ ∧
        (Ideal.absNorm (den S β) : ℝ) ≤ max 1 C₂ * nrm D ^ ε) ∧
      ∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → Fam D (fun r => c r p) i₀ K Λ (|C| * Λ ^ M * (2 * (nrm D ^ 2)⁻¹))
        (|C| * Λ ^ M * nrm D ^ b'') (max 1 C₂ * nrm D ^ ε) (C₃ * nrm D ^ ε)⁻¹ Θ
        fun θ x => G θ x p := by
  have hN := one_le_nrm hD.1
  have hY := Real.one_le_rpow hN hε.le
  obtain ⟨Θ, G, -, h1, h2, h3, h4, h5, h6⟩ := h D ν _ hD hB hν hn hY
  have h7 : ∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ ∧
      (Ideal.absNorm (den S β) : ℝ) ≤ max 1 C₂ * nrm D ^ ε := fun θ hθ => by
    obtain ⟨β, -, h7, h8⟩ := h5 θ hθ
    exact ⟨β, h7, h8.trans (by gcongr; exact le_max_right _ _)⟩
  refine ⟨Θ, G, h1, h7, fun Λ p hΛ hp => ⟨fun θ hθ x₂ => h2 θ hθ x₂ p, fun ζ hζ => ?_, ?_,
    fun θ hθ => ?_, fun θ hθ x₁ => h6 θ hθ x₁ p⟩⟩
  · refine (h3 Λ p hΛ hp ζ hζ).trans ?_
    have : 0 ≤ Λ ^ M := by positivity
    exact mul_le_mul (by gcongr; exact le_abs_self _) (rpow_mul_rpow_neg_add_le_two_mul_inv_sq hN hε hb hς) (by positivity)
      (by positivity)
  · obtain ⟨B, hB1, hB2⟩ := h4 Λ p hΛ hp
    exact ⟨B, hB1, hB2.trans (by gcongr; exact le_abs_self _)⟩
  · obtain ⟨β, h8, h9⟩ := h7 θ hθ
    exact ⟨(cond_of_den h8).1, (cond_of_den h8).2.trans h9⟩
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

set_option maxHeartbeats 800000 in
theorem step1_small [IsTotallyReal F] (hDir : StDirichlet) {P : Type} [TopologicalSpace P]
    {sz : P → ℝ} {c : (Fin n → F) → P → ℂ} {C₀ C₂ C₃ : ℝ} {i₀ K : ℕ} {ε ς b'' C M : ℝ}
    (h : Prop44 S n sz c C₀ C₂ C₃ i₀ K ς b'' C M) (hε : 0 < ε) (hb : 0 ≤ b'') (hM : 0 ≤ M)
    (hς : 2 * (b'' + 2) / ε + (b'' + 2) ≤ ς) (hK1 : 1 ≤ K)
    (hK : 4 * (Module.finrank ℚ F : ℝ) * (b'' + 2) ≤ K)
    (hε1 : ε * (4 * (Module.finrank ℚ F : ℝ) * (S.card + 2)) ≤ 1) (hC₀ : 1 ≤ C₀) (hC₃ : 1 ≤ C₃) :
    ∃ N₀ W R : ℝ, 1 ≤ N₀ ∧ 0 ≤ W ∧ 0 ≤ R ∧ ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D → N₀ ≤ nrm D →
      ∀ (Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ)) (G : AddChar (Fin n → SIntegerRing₂ S) ℂ → Rn S n → ℂ) Λ p,
      2 ≤ Λ → sz p ≤ Λ →
      Fam D (fun r => c r p) i₀ K (Λ + R) (|C| * (Λ + R) ^ M * (2 * (nrm D ^ 2)⁻¹))
        (|C| * (Λ + R) ^ M * nrm D ^ b'') (max 1 C₂ * nrm D ^ ε) (C₃ * nrm D ^ ε)⁻¹ Θ G →
      ∀ θ₀ ∈ Θ, θ₀ ≠ 1 → ∀ ζ : Fin n → SIntegerRing₂ S, emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
        ‖G θ₀ (emb S fun i => (ζ i : F) / D)‖ ≤ W * Λ ^ M * (nrm D ^ 2)⁻¹ := by
  obtain ⟨Cc, hCc, hcore⟩ := step1_core S n K hK1
  obtain ⟨Cν, hCν, hν⟩ := exists_nu S n
  obtain ⟨Cu, hCu, hu⟩ := exists_sUnit_finitePlaceAbs_le_and_realPlace_le hDir S
  set d := Module.finrank ℚ F with hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast finrank_pos'
  set c₂ := max 1 C₂ with hc₂
  have hc₂1 : 1 ≤ c₂ := le_max_left _ _
  set ch := Cu * C₃ ^ S.card * C₀ with hch
  have hch0 : 0 ≤ ch := by positivity
  set R : ℝ := (n * d : ℕ) * K ^ 2 * (2 * ch) with hR
  have hR0 : 0 ≤ R := by positivity
  have hN₀ : 1 ≤ Cν * c₂ ^ d := one_le_mul_of_one_le_of_one_le hCν (one_le_pow₀ hc₂1)
  refine ⟨(Cν * c₂ ^ d) ^ 2, Cc * (|C| * (1 + R) ^ M * (2 + (c₂ ^ 2 + 2 * ch) ^ K)), R,
    one_le_pow₀ hN₀, by positivity, hR0, fun D hD hB hN Θ G Λ p hΛ hp hF θ₀ hθ₀ hne ζ hζ => ?_⟩
  have hN1 := one_le_nrm hD.1
  have hN0 : 0 < nrm D := by linarith
  set Y := nrm D ^ ε with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hN1 hε.le
  have hn₀ : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  obtain ⟨ν, hν1, hν2, hν3⟩ := hν θ₀ hne (hF.cnd θ₀ hθ₀).1 (c₂ * Y)
    (one_le_mul_of_one_le_of_one_le hc₂1 hY1)
  have hνD : nrm ν ≤ nrm D := by
    have h1 : (Y ^ d) ^ 2 ≤ nrm D := by
      rw [hY, ← pow_mul, ← Real.rpow_mul_natCast hN0.le]
      refine Real.rpow_le_self_of_one_le hN1 ?_
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hε.le (zero_le_one.trans hd1)) hn₀, mul_pos hε (zero_lt_one.trans_le hd1)]
    refine hν2.trans (le_of_sq_le_sq ?_ hN0.le)
    calc _ = (Cν * c₂ ^ d) ^ 2 * (Y ^ d) ^ 2 := by rw [mul_pow c₂]; ring
      _ ≤ nrm D * nrm D := by gcongr
      _ = _ := by ring
  obtain ⟨Θ', G', -, h5, hF'⟩ := h.fam hε hb hς hD hB hν1 hνD
  have hθ' : θ₀ ∉ Θ' := fun hh => by
    obtain ⟨β, h6, h7⟩ := h5 θ₀ hh
    exact absurd (hν3 β h6) (not_lt.2 h7)
  have hY3 : 1 ≤ C₃ * Y := one_le_mul_of_one_le_of_one_le hC₃ hY1
  obtain ⟨a, ha, ha1, ha2⟩ := hu (C₃ * Y) hY3
  set s := nrm D ^ (4 * (d : ℝ))⁻¹ with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have hs4 : s ^ 4 = nrm D ^ (d : ℝ)⁻¹ := by
    rw [hs, ← Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; field_simp
  have hYs : Y ^ (S.card + 2) ≤ s := by
    rw [hY, ← Real.rpow_mul_natCast hN0.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    push_cast; linarith
  have hsK : nrm D ^ b'' * nrm D ^ 2 ≤ s ^ K := by
    rw [hs, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add_natCast hN0.ne']
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast; linarith
  obtain ⟨n1, n2⟩ := ceil_sq_mul_div_pow_four_le_and_sq_div_ceil_le (c₂ := c₂) hs1 hY1 hch0 hYs
  have hL : 1 ≤ ⌈s ^ 2⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have key := hcore ⌈s ^ 2⌉₊ D a _ i₀ Λ (Λ + R) _ _ _ _ (ch * Y ^ S.card / s ^ 4) Θ Θ' G _ θ₀ ζ hL hD
    ha ha1 (by positivity) (inv_le_one_of_one_le₀ hY3) (by positivity) (by positivity)
    (fun σ k => ?_) ?_ hF (hF' (Λ + R) p (by linarith) (by linarith)) hθ₀ hθ' hζ
  · refine key.trans ?_
    have h1 : (Λ + R) ^ M ≤ (1 + R) ^ M * Λ ^ M := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hM
    have h2 : ((c₂ * Y) ^ 2 / ⌈s ^ 2⌉₊ + ⌈s ^ 2⌉₊ * (ch * Y ^ S.card / s ^ 4)) ^ K * nrm D ^ b'' ≤
        (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ 2)⁻¹ := by
      calc _ ≤ ((c₂ ^ 2 + 2 * ch) / s) ^ K * nrm D ^ b'' := by
            gcongr; rw [add_div]; exact add_le_add n2 n1
        _ = (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ b'' / s ^ K) := by rw [div_pow]; ring
        _ ≤ _ := by
            gcongr
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc _ = Cc * (|C| * (Λ + R) ^ M * (2 * (nrm D ^ 2)⁻¹ +
          ((c₂ * Y) ^ 2 / ⌈s ^ 2⌉₊ + ⌈s ^ 2⌉₊ * (ch * Y ^ S.card / s ^ 4)) ^ K * nrm D ^ b'')) := by ring
      _ ≤ Cc * (|C| * ((1 + R) ^ M * Λ ^ M) * (2 * (nrm D ^ 2)⁻¹ +
          (c₂ ^ 2 + 2 * ch) ^ K * (nrm D ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  · have h1 := (hB σ).1
    rw [← hd, ← hs4] at h1
    rw [map_div₀, abs_div]
    calc _ ≤ Cu * (C₃ * Y) ^ S.card / (C₀⁻¹ * s ^ 4) := by gcongr; exact ha2 σ k
      _ = _ := by rw [hch, mul_pow]; field_simp
  · rw [mul_assoc, hR]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (n1.trans (div_le_self (by positivity) hs1)) (by positivity))

theorem step1 (hDir : StDirichlet) : StStep1 := by
  classical
  intro n d n₀ b'' hn hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(4 * (d + 1) * (n₀ + 2) * n : ℝ)⁻¹, by positivity, fun ε hε hε0 => ?_⟩
  refine ⟨⌈4 * (d : ℝ) * (b'' + 2)⌉₊ + 1, 2 * (b'' + 2) / ε + (b'' + 2), ?_⟩
  intro K hK ς hς M hM F _ _ _ S hd hS P _ sz c C₀ C₂ C₃ i₀ C hC₀ hC₃ h
  subst hd hS
  set d := Module.finrank ℚ F with hd
  have hε1 : ε * (4 * (d + 1) * (S.card + 2) * n) ≤ 1 := by
    rwa [inv_eq_one_div, le_div_iff₀ (by positivity)] at hε0
  have hε2 : ε * (4 * (d : ℝ) * (S.card + 2)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hε1
    calc _ = 4 * (d : ℝ) * (S.card + 2) * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hε3 : ε * (2 * (n * d) : ℕ) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hε1
    push_cast
    calc _ = 2 * (d : ℝ) * 1 * n := by ring
      _ ≤ _ := by
        have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        gcongr <;> linarith
  obtain ⟨N₀, W, R, hN₀, hW, hR, hsm⟩ := step1_small hDir h hε hb hM hς (by omega)
    ((Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_succ _).trans hK))) hε2 hC₀ hC₃
  set C₁ := |C| * N₀ ^ (b'' + 1) + max 1 C₂ ^ (2 * (n * d)) * W with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 * |C| + C₁, fun D hD hB => ?_⟩
  have hN1 := one_le_nrm hD.1
  have hN0 : 0 < nrm D := by linarith
  obtain ⟨Θ, G, h1, -, hF⟩ := h.fam hε hb hς hD hB primeTo_one (by rwa [nrm_one])
  refine ⟨fun x p => if 1 ∈ Θ then G 1 x p else 0, ?_, fun x₂ p => ?_, fun Λ p hΛ hp ζ hζ => ?_,
    fun Λ p hΛ hp k hk x hx => ?_, fun x₁ p x₂ h₂ x₂' h₂' hh => ?_⟩
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using h1 1 h0
    · simp only [if_neg h0]; exact continuous_const
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using (hF _ p (le_max_left _ _) (le_max_right _ _)).smooth 1 h0 x₂
    · simp only [if_neg h0]; exact contDiff_const
  · refine ((hF Λ p hΛ hp).split ζ hζ).trans ?_
    have hΛM : 0 ≤ Λ ^ M := by positivity
    rw [add_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc _ = 2 * |C| * Λ ^ M * (nrm D ^ 2)⁻¹ := by ring
        _ ≤ _ := by gcongr; nlinarith
    rw [hC₁, add_mul, add_mul]
    rcases le_total N₀ (nrm D) with hN | hN
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      refine (Finset.sum_le_card_nsmul _ _ _ fun θ hθ => hsm D hD hB hN Θ _ Λ p hΛ hp
        (hF (Λ + R) p (by linarith) (by linarith)) θ (Finset.mem_of_mem_erase hθ)
        (Finset.ne_of_mem_erase hθ) ζ hζ).trans ?_
      have h2 := (hF Λ p hΛ hp).card_le (by positivity)
      have h3 : ((Θ.erase 1).card : ℝ) ≤ Θ.card := by exact_mod_cast Finset.card_erase_le
      have h4 : (nrm D ^ ε) ^ (2 * (n * d)) ≤ nrm D := by
        rw [← Real.rpow_mul_natCast hN0.le]
        exact Real.rpow_le_self_of_one_le hN1 hε3
      rw [mul_pow] at h2
      rw [nsmul_eq_mul]
      calc _ ≤ (max 1 C₂ ^ (2 * (n * d)) * nrm D) * (W * Λ ^ M * (nrm D ^ 2)⁻¹) := by
            gcongr; exact h3.trans (h2.trans (by gcongr))
        _ = _ := by field_simp
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine ((hF Λ p hΛ hp).sum_le hζ).trans ?_
      have h2 : nrm D ^ b'' ≤ N₀ ^ (b'' + 1) * (nrm D)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hN0, ← Real.rpow_add_one hN0.ne']
        gcongr
      calc _ ≤ |C| * Λ ^ M * (N₀ ^ (b'' + 1) * (nrm D)⁻¹) := by gcongr
        _ = _ := by ring
  · by_cases h0 : 1 ∈ Θ
    · simp only [if_pos h0]
      refine ((hF Λ p hΛ hp).deriv_le hx h0 hk).trans ?_
      gcongr
      linarith [abs_nonneg C]
    · simp only [if_neg h0, iteratedFDeriv_fun_zero, Pi.zero_apply]
      exact le_trans (le_of_eq (ContinuousMultilinearMap.opNorm_zero)) (by positivity)
  · by_cases h0 : 1 ∈ Θ
    · simpa only [if_pos h0] using
        (hF _ p (le_max_left _ _) (le_max_right _ _)).inv 1 h0 x₁ x₂ h₂ x₂' h₂' hh
    · simp only [if_neg h0]

theorem step1' : StStep1 := step1 dirichlet
end CellEstimates
end
end
