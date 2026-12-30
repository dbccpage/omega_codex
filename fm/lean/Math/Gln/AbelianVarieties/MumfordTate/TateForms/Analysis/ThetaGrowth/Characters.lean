import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.QuadraticGrowth
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Tail
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}

section lmLv06
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem foldr_partialDeriv_const_one_eq_zero (l : List σ) (hl : l ≠ []) :
    l.foldr partialDerivAt (fun _ : σ → ℂ => (1 : ℂ)) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    funext w
    rcases eq_or_ne t [] with rfl | ht
    · simp [partialDerivAt]
    · rw [List.foldr_cons, ih ht]
      simp [partialDerivAt, Pi.zero_def]

theorem taylorSeries_const_one : tc (fun _ : σ → ℂ => (1 : ℂ)) = 1 := by
  ext d
  rw [coeff_taylorSeries_apply, MvPowerSeries.coeff_one]
  split_ifs with hd
  · subst hd; simp
  · have hl : d.toMultiset.toList ≠ [] := by
      rw [Ne, Multiset.toList_eq_nil]
      intro h2
      apply hd
      ext a
      rw [← Finsupp.count_toMultiset, h2]
      simp
    rw [foldr_partialDeriv_const_one_eq_zero _ hl]
    simp

theorem taylorSeries_fun_pow {F : (σ → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (m : ℕ) :
    tc (fun b => F b ^ m) = tc F ^ m := by
  induction m with
  | zero => simpa using taylorSeries_const_one
  | succ k ih =>
    rw [pow_succ, ← ih, ← taylorSeries_mul₄ (F := fun b => F b ^ k) (hF.pow k) hF]
    congr 1

theorem totalDegree_coeff_pow_le_mul_degree {κ : Type} {R : Type} [CommRing R] (S : MvPowerSeries σ (MvPolynomial κ R)) (C₁ : ℕ)
    (hS : ∀ α, (MvPowerSeries.coeff α S).totalDegree ≤ C₁ * α.degree) (m : ℕ) (β : σ →₀ ℕ) :
    (MvPowerSeries.coeff β (S ^ m)).totalDegree ≤ C₁ * β.degree := by
  induction m generalizing β with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← hp, map_add, mul_add]
    exact add_le_add (ih _) (hS _)

end lmLv06

theorem totalDegree_map_ringHom_le {κ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial κ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

theorem pow_mul_exp_pow_mul_third_pow_le_exp {B A : ℝ} (hB : 0 ≤ B) (C : ℕ) (hC : Real.log (B + 1) + A ≤ C) (m J : ℕ) :
    B ^ m * (Real.exp A ^ m * (1 / 3) ^ J) ≤ Real.exp (C * m - J) := by
  have h1 : B ^ m ≤ Real.exp (Real.log (B + 1)) ^ m := by
    rw [Real.exp_log (by linarith)]
    exact pow_le_pow_left₀ hB (by linarith) m
  have h3 : ((1 : ℝ) / 3) ^ J ≤ Real.exp (-1) ^ J := by
    apply pow_le_pow_left₀ (by norm_num)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  calc B ^ m * (Real.exp A ^ m * (1 / 3) ^ J)
        ≤ Real.exp (Real.log (B + 1)) ^ m * (Real.exp A ^ m * Real.exp (-1) ^ J) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
    _ = Real.exp ((Real.log (B + 1) + A) * m - J) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (C * m - J) := by
        apply Real.exp_le_exp.mpr
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [mul_le_mul_of_nonneg_right hC hm]

def analyticOnBallSubring (n : ℕ) (r : ℝ) : Subring (Fn n) where
  carrier := {f | AnalyticOnNhd ℂ f (ball 0 r)}
  mul_mem' := fun {a b} ha hb => AnalyticOnNhd.mul (𝕜 := ℂ) ha hb
  one_mem' := analyticOnNhd_const
  add_mem' := fun {a b} ha hb => AnalyticOnNhd.add (𝕜 := ℂ) ha hb
  zero_mem' := analyticOnNhd_const
  neg_mem' := fun {a} ha => AnalyticOnNhd.neg (𝕜 := ℂ) ha

theorem mem_analyticOnBallSubring_iff {n : ℕ} {r : ℝ} {f : Fn n} : f ∈ analyticOnBallSubring n r ↔ AnalyticOnNhd ℂ f (ball 0 r) := Iff.rfl

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

def basePointOverChart (Φ : Raw K₀ n g) (z : Fin n → ℂ) (hz : z ∈ Φ.T) (ξ : Fin n → ℂ) : Φ.T := by
  classical exact if h : Φ.sec z ξ ∈ Φ.T then ⟨_, h⟩ else ⟨z, hz⟩

def chartPullback₂ (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (z : Fin n → ℂ) (hz : z ∈ Φ.T) : RegK Φ K →+* Fn n :=
  (Pi.ringHom fun ξ => Pi.evalRingHom (fun _ : Φ.T => ℂ) (basePointOverChart Φ z hz ξ)).comp (RegK Φ K).subtype

theorem chartPullback_apply₂ {K : IntermediateField ℚ ℂ} {z : Fin n → ℂ} {hz : z ∈ Φ.T} (c : RegK Φ K) {ξ : Fin n → ℂ}
    (h : Φ.sec z ξ ∈ Φ.T) : chartPullback₂ Φ K z hz c ξ = c.1 ⟨_, h⟩ := by
  show c.1 (basePointOverChart Φ z hz ξ) = c.1 ⟨_, h⟩
  simp only [basePointOverChart, dif_pos h]

theorem charactersPolynomialInGenerators_holds : CharactersPolynomialInGenerators := by
  intro K₀ n g l _ Φ K h _ _ _ Z G z hz
  obtain ⟨r, C₂, hr, hC₂, hsec, hgrow⟩ := psi_grow h hz
  have hT : ∀ ξ ∈ closedBall (0 : Fin n → ℂ) r, Φ.sec z ξ ∈ Φ.T := fun ξ hξ => (hgrow ξ hξ).1
  have hcomp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : (Fin n → ℂ) → E},
      AnalyticOnNhd ℂ F Φ.T → AnalyticOnNhd ℂ (fun ξ => F (Φ.sec z ξ)) (closedBall 0 r) :=
    fun hF ξ hξ => (hF _ (hT ξ hξ)).comp (hsec ξ hξ)
  choose v κf hv hκ hshift using fun s => psi_shift h Φ.o s
  have hcont : ContinuousOn (fun ξ => ∑ s, (‖κf s (Φ.sec z ξ)‖ + ‖v s (Φ.sec z ξ)‖)) (closedBall (0 : Fin n → ℂ) r) :=
    continuousOn_finset_sum _ fun s _ => ((hcomp (hκ s)).continuousOn.norm).add ((hcomp (hv s)).continuousOn.norm)
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Fin n → ℂ) r).exists_bound_of_continuousOn hcont
  obtain ⟨B, hB0, hBB⟩ : ∃ B : ℝ, 0 ≤ B ∧ B₀ ≤ B := ⟨max B₀ 0, le_max_right _ _, le_max_left _ _⟩
  have hB : ∀ ξ ∈ closedBall (0 : Fin n → ℂ) r, ∀ s, ‖κf s (Φ.sec z ξ)‖ ≤ B ∧ ‖v s (Φ.sec z ξ)‖ ≤ B := by
    intro ξ hξ s
    have h1 := (Real.le_norm_self _).trans (hB₀ ξ hξ)
    have h2 : ‖κf s (Φ.sec z ξ)‖ + ‖v s (Φ.sec z ξ)‖ ≤ ∑ s, (‖κf s (Φ.sec z ξ)‖ + ‖v s (Φ.sec z ξ)‖) :=
      Finset.single_le_sum (f := fun s => ‖κf s (Φ.sec z ξ)‖ + ‖v s (Φ.sec z ξ)‖) (fun i _ => by positivity)
        (Finset.mem_univ s)
    constructor <;> linarith [norm_nonneg (κf s (Φ.sec z ξ)), norm_nonneg (v s (Φ.sec z ξ))]
  obtain ⟨C₁, hspan⟩ := G.span
  choose Pα hPdeg hPeq using hspan
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 * B + 1 := ⟨_, rfl⟩
  refine ⟨max C₁ ⌈Real.log (B + 1) + C₂ * (5 + R ^ 2)⌉₊, r, hr, fun s m J => ?_⟩
  have hρ : ∀ c : RegK Φ K, chartPullback₂ Φ K z hz c ∈ analyticOnBallSubring n r := by
    intro c
    refine mem_analyticOnBallSubring_iff.2 fun ξ hξ => ?_
    have hξ' : ξ ∈ closedBall (0 : Fin n → ℂ) r := ball_subset_closedBall hξ
    refine ((analyticOnNhd_of_regular h K c _ (hT ξ hξ')).comp (hsec ξ hξ')).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
    have hη' := hT η (ball_subset_closedBall hη)
    rw [chartPullback_apply₂ c hη']
    exact Subtype.val_injective.extend_apply c.1 0 ⟨_, hη'⟩
  let ρA : RegK Φ K →+* analyticOnBallSubring n r := (chartPullback₂ Φ K z hz).codRestrict _ hρ
  let cst : ℂ → analyticOnBallSubring n r := fun a => ⟨fun _ => a, analyticOnNhd_const⟩
  let Q : (Fin g →₀ ℕ) → MvPolynomial (Fin G.κ) (analyticOnBallSubring n r) := fun α =>
    MvPolynomial.C (cst (((∏ i, (α i).factorial : ℕ) : ℂ))⁻¹) * MvPolynomial.map ρA (Pα α)
  let S : MvPowerSeries (Fin g) (MvPolynomial (Fin G.κ) (analyticOnBallSubring n r)) := fun α => Q α
  have hSQ : ∀ α, MvPowerSeries.coeff α S = Q α := fun α => rfl
  have hQdeg : ∀ α, (MvPowerSeries.coeff α S).totalDegree ≤ C₁ * α.degree := by
    intro α
    rw [hSQ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_map_ringHom_le _ _).trans (hPdeg α)
  have hvk : ∀ k : Fin g, (fun ξ => v s (Φ.sec z ξ) k) ∈ analyticOnBallSubring n r := fun k =>
    mem_analyticOnBallSubring_iff.2 fun ξ hξ =>
      ((ContinuousLinearMap.proj k : (Fin g → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hcomp (hv s) ξ (ball_subset_closedBall hξ))
  have hκs : (fun ξ => κf s (Φ.sec z ξ)) ∈ analyticOnBallSubring n r :=
    mem_analyticOnBallSubring_iff.2 fun ξ hξ => hcomp (hκ s) ξ (ball_subset_closedBall hξ)
  let vb : (Fin g →₀ ℕ) → analyticOnBallSubring n r := fun β => ∏ k, (⟨_, hvk k⟩ : analyticOnBallSubring n r) ^ β k
  let Sd : Finset (Fin g →₀ ℕ) := (Finset.range (J + 1)).biUnion multiIndicesOfDegree₂
  have hSd : ∀ d, d ∈ Sd ↔ d.degree ≤ J := by
    intro d
    simp only [Sd, Finset.mem_biUnion, Finset.mem_range, mem_multiIndicesOfDegree]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro hd; exact ⟨_, by omega, rfl⟩
  let PA : MvPolynomial (Fin G.κ) (analyticOnBallSubring n r) := MvPolynomial.C ((⟨_, hκs⟩ : analyticOnBallSubring n r) ^ m) *
    ∑ β ∈ Sd, MvPolynomial.C (vb β) * MvPowerSeries.coeff β (S ^ m)
  refine ⟨MvPolynomial.map (analyticOnBallSubring n r).subtype PA, ?_, ?_, ?_⟩
  · refine (totalDegree_map_ringHom_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun β hβ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_coeff_pow_le_mul_degree S C₁ hQdeg m β).trans ?_
    calc C₁ * β.degree ≤ C₁ * J := Nat.mul_le_mul_left _ ((hSd β).1 hβ)
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  · intro μ
    rw [MvPolynomial.coeff_map]
    exact (PA.coeff μ).2
  · intro ξ hξ x hx hΨ
    have hξ' := ball_subset_closedBall hξ
    obtain ⟨hτT, hbd⟩ := hgrow ξ hξ'
    have hBξ := hB ξ hξ' s
    set τ := Φ.sec z ξ with hτ
    let τ' : Φ.T := ⟨τ, hτT⟩
    let φ : MvPolynomial (Fin G.κ) (analyticOnBallSubring n r) →+* ℂ :=
      MvPolynomial.eval₂Hom ((Pi.evalRingHom _ ξ).comp (analyticOnBallSubring n r).subtype) fun k => G.fn k x τ
    have hφρ : ((Pi.evalRingHom _ ξ).comp (analyticOnBallSubring n r).subtype).comp ρA = at' Φ K τ' := by
      ext c
      exact chartPullback_apply₂ c hτT
    have hser : MvPowerSeries.C (Φ.Ψ Φ.o x τ 0) * MvPowerSeries.map φ S = tc (Φ.Ψ Φ.o x τ) := by
      ext α
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, hSQ]
      have hne : ((∏ i, (α i).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
      have e1 : φ (Q α) = (((∏ i, (α i).factorial : ℕ) : ℂ))⁻¹ * (Pα α).eval₂ (at' Φ K τ') fun k => G.fn k x τ := by
        simp only [Q, map_mul, φ, MvPolynomial.eval₂Hom_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, hφρ]
        rfl
      have hP : ((∏ i, (α i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff α (tc (Φ.Ψ Φ.o x τ)) =
          Φ.Ψ Φ.o x τ 0 * (Pα α).eval₂ (at' Φ K τ') fun k => G.fn k x τ := hPeq α τ' x hΨ
      rw [e1, ← mul_assoc, mul_comm (Φ.Ψ Φ.o x τ 0), mul_assoc, ← hP, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hΨent : ∀ b, AnalyticAt ℂ (Φ.Ψ Φ.o x τ) b := fun b =>
      (analyticOnNhd_theta_jointly h Φ.o (τ, x, b) ⟨hτT, Set.mem_univ _⟩).comp (f := fun b : Fin g → ℂ => (τ, x, b))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have hH : ∀ β, MvPowerSeries.coeff β (tc fun b => Φ.Ψ Φ.o x τ b ^ m) =
        Φ.Ψ Φ.o x τ 0 ^ m * φ (MvPowerSeries.coeff β (S ^ m)) := by
      intro β
      rw [taylorSeries_fun_pow (hΨent 0), ← hser, mul_pow, ← map_pow, ← map_pow, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_map]
    have hshm : exp (2 * Real.pi * I * m * x s) * Φ.Ψ Φ.o x τ 0 ^ m = κf s τ ^ m * Φ.Ψ Φ.o x τ (v s τ) ^ m := by
      rw [show (2 * Real.pi * I * m * x s : ℂ) = m * (2 * Real.pi * I * x s) by ring, Complex.exp_nat_mul,
        ← mul_pow, ← mul_pow, hshift s τ hτT x]
    have hPA : φ PA = κf s τ ^ m * ∑ β ∈ Sd, (∏ k, v s τ k ^ β k) * φ (MvPowerSeries.coeff β (S ^ m)) := by
      simp only [PA, vb, map_mul, map_sum, φ, MvPolynomial.eval₂Hom_C, map_prod, map_pow]
      rfl
    have hsum : ∑ β ∈ Sd, (∏ k, v s τ k ^ β k) * MvPowerSeries.coeff β (tc fun b => Φ.Ψ Φ.o x τ b ^ m) =
        Φ.Ψ Φ.o x τ 0 ^ m * ∑ β ∈ Sd, (∏ k, v s τ k ^ β k) * φ (MvPowerSeries.coeff β (S ^ m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hH]
      ring
    have hev : (MvPolynomial.map (analyticOnBallSubring n r).subtype PA).eval₂ (Pi.evalRingHom _ ξ) (fun k => G.fn k x τ) = φ PA :=
      MvPolynomial.eval₂_map _ _ _ _
    have hRpos : 0 < R := by rw [hR]; linarith
    have hvR : ‖v s τ‖ ≤ 1 / 3 * R := by rw [hR]; linarith [hBξ.2]
    have hMb : ∀ b : Fin g → ℂ, ‖b‖ ≤ R → ‖Φ.Ψ Φ.o x τ b ^ m‖ ≤ Real.exp (C₂ * (5 + R ^ 2)) ^ m := by
      intro b hb
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine ((hbd Φ.o x).1 b).trans (Real.exp_le_exp.mpr ?_)
      have h1 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
      have h2 : ‖b‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg b]
      exact mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have htail := norm_sub_taylorSeries_partialSum_le (F := fun b => Φ.Ψ Φ.o x τ b ^ m) hRpos (fun b _ => (hΨent b).pow m) hMb
      (by norm_num) (by norm_num) hvR J Sd hSd
    have hCge : Real.log (B + 1) + C₂ * (5 + R ^ 2) ≤ ((max C₁ ⌈Real.log (B + 1) + C₂ * (5 + R ^ 2)⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [hev, hPA]
    calc ‖Φ.Ψ Φ.o x τ 0 ^ m * (κf s τ ^ m * ∑ β ∈ Sd, (∏ k, v s τ k ^ β k) * φ (MvPowerSeries.coeff β (S ^ m)) -
          exp (2 * Real.pi * I * m * x s))‖
        = ‖κf s τ‖ ^ m * ‖∑ β ∈ Sd, (∏ k, v s τ k ^ β k) * MvPowerSeries.coeff β (tc fun b => Φ.Ψ Φ.o x τ b ^ m) -
          Φ.Ψ Φ.o x τ (v s τ) ^ m‖ := by
          rw [← norm_pow, ← norm_mul, hsum]
          congr 1
          linear_combination (-1 : ℂ) * hshm
      _ ≤ B ^ m * (Real.exp (C₂ * (5 + R ^ 2)) ^ m * (1 / 3) ^ J) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hBξ.1 m) ((norm_sub_rev _ _).trans_le htail) (norm_nonneg _)
            (by positivity)
      _ ≤ _ := pow_mul_exp_pow_mul_third_pow_le_exp hB0 _ hCge m J

end MumfordTateTateForms.LG
