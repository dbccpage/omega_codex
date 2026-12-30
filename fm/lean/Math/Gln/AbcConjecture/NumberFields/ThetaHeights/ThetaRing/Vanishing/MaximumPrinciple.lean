module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Expansion
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Growth.Dominant
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def linePoint (t : SiegelIndex g → ℂ) (s : ℂ) : BaseIndex g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * coeffBase g p

private theorem sum_coeffBase_mul (f : SiegelIndex g → ℝ) :
    ∑ p, coeffBase g p * f p = ∑ j, f (diagIndex j) / 2 := by
  symm
  refine Fintype.sum_of_injective diagIndex (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [diagIndex] using congrArg (fun p : SiegelIndex g => p.1.1) h
  · have hne : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [coeffBase, hne]
  · simp [coeffBase, diagIndex]
    ring

private theorem sum_mul_coeffBase (m : SiegelIndex g → ℤ) :
    ∑ p, (m p : ℂ) * (coeffBase g p : ℂ) = (exponentTrace m : ℂ) / 2 := by
  have h : ∑ p, coeffBase g p * (m p : ℝ) = (exponentTrace m : ℝ) / 2 := by
    rw [sum_coeffBase_mul, exponentTrace, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem sq_mul_sum_sq_le_of_siegelSet {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelSet c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem quad_linePoint (t : SiegelIndex g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (baseMatrix (linePoint t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (siegelMatrix t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : baseMatrix (linePoint t s) = siegelMatrix fun p => t p + s * coeffBase g p := rfl
  rw [hb, dotProduct_map_im_siegelMatrix_mulVec, dotProduct_map_im_siegelMatrix_mulVec]
  have h1 : ∀ p, (t p + s * coeffBase g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (coeffBase g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coeffBase_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagIndex]
  ring

private theorem linePoint_mem {c : ℝ} (hc : 0 < c) {t : SiegelIndex g → ℂ} (ht : SiegelSet c (siegelMatrix t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : linePoint t s ∈ baseOpen g := by
  change Siegel (siegelMatrix fun p => t p + s * coeffBase g p)
  refine (siegel_siegelMatrix_iff _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (baseMatrix (linePoint t s)).map Complex.im *ᵥ x := by
    rw [quad_linePoint]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := sq_mul_sum_sq_le_of_siegelSet hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (dotProduct_map_im_siegelMatrix_mulVec _ x)
  exact key

private theorem seriesTerm_linePoint (M d : ℕ) (m : SiegelIndex g → ℤ) (t : SiegelIndex g → ℂ) (s : ℂ) :
    seriesTerm M d m (linePoint t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((exponentTrace m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (coeffBase g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (coeffBase g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [seriesTerm, linePoint, Option.elim, one_pow, one_mul]
  rw [hsum, sum_mul_coeffBase, ← exp_add]
  congr 1
  ring

private theorem norm_thetaConstant_le {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : Characteristic g M) :
    ‖thetaConstant M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (summable_prod_abs_mul_exp 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := summable_norm_thetaMoment 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖monomialWeight 0 (fun j => n j + b j) * thetaTerm τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : monomialWeight (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [monomialWeight]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, norm_thetaTerm, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [thetaConstant, thetaFunction_eq_levelMoment, levelMoment, thetaMoment]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem hasSum_two_sided_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem exp_neg_mul_sq_le {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem tsum_exp_neg_mul_sum_sq_le {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := hasSum_two_sided_geometric hr0 hr1
  have hterm : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [hterm]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => exp_neg_mul_sq_le ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem two_mul_inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem tsum_exp_characteristic_le {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : Characteristic g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (tsum_exp_neg_mul_sum_sq_le ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (two_mul_inv_one_sub_exp_neg_le ha).trans ?_
  have hc2 : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hc2 h
  linarith

private theorem le_of_nearMax_line {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : AnalyticGood g c M)
    (H : BaseRing g) (B e : ℕ) (S : ℝ) (x₀ : baseOpen g) (hH : IsThetaSeries ⊤ M H)
    (hB : ∀ d m, exponentTrace m < B → seriesCoeff M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : SiegelSet c (baseMatrix x₀.1)) (hne : H.1 x₀ ≠ 0)
    (hlow : S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (hup : ∀ (s : ℂ) (hs : linePoint (fun p => x₀.1 (some p)) s ∈ baseOpen g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaNull M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with hc₀def
  have hc₀ : 0 < c₀ := by rw [hc₀def]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ∃ a : Characteristic g M, c₀ ≤ ‖thetaConstant M τ a‖ :=
    exists_le_norm_thetaConstant_of_analyticGood hM hA
  have hMR : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hMC : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have hAone : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set t₀ : SiegelIndex g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : SiegelSet c (siegelMatrix t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → linePoint t₀ s ∈ baseOpen g := fun s hs => linePoint_mem hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (SiegelIndex g → ℤ) → ℕ, ∀ q, k q = (exponentTrace q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (SiegelIndex g → ℤ) → ℂ, ∀ q, u q =
      seriesCoeff M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have hQnorm : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have hterm : ∀ s q, seriesCoeff M q.1 q.2 H * seriesTerm M q.1 q.2 (linePoint t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [seriesTerm_linePoint, hu, hQ]
    by_cases hq : seriesCoeff M q.1 q.2 H = 0
    · simp [hq]
    have htr : (B : ℤ) ≤ exponentTrace q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : exponentTrace q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (exponentTrace q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have hsumAt : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.hasSum_seriesCoeff hM ⟨linePoint t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (hterm s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (hterm s q).symm
  have hval : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (hsumAt s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have hs₁im : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [hs₁im]; linarith
  have hρ0 : 0 < ‖Q s₁‖ := by rw [hQnorm]; exact Real.exp_pos _
  have hrρ : Real.exp ℓ < ‖Q s₁‖ := by
    rw [hQnorm, hs₁im, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hsu : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((hsumAt s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos hρ0 B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm hsu (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have hcoeffZeroEq : (⟨linePoint t₀ 0, hmem 0 hm0⟩ : baseOpen g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [linePoint, ht₀]
  have hQ0 : Q 0 = 1 := by rw [hQ]; simp
  have hval0 : H.1 x₀ = f 1 := by
    have h := hval 0 hm0
    rwa [hcoeffZeroEq, hQ0, one_pow, one_mul] at h
  have hup0 : ‖H.1 x₀‖ ≤ S * ‖fun a => (thetaNull M a).1 x₀‖ ^ e := by
    have h := hup 0 (hmem 0 hm0)
    rwa [hcoeffZeroEq] at h
  have hSpos : 0 < S := by
    have hHpos : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 hne
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (thetaNull M a).1 x₀)) e]
  have hc0le : c₀ ≤ ‖fun a => (thetaNull M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (baseMatrix x₀.1) hS
    calc c₀ ≤ ‖thetaConstant M (baseMatrix x₀.1) a‖ := ha
      _ = ‖(thetaNull M a).1 x₀‖ := by rw [thetaNull_apply, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (thetaNull M a).1 x₀) a
  have hθline : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (thetaNull M a).1 ⟨linePoint t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs hs2
    have hA0 : 0 ≤ A := zero_le_one.trans hAone
    refine (pi_norm_le_iff_of_nonneg hA0).2 fun a => ?_
    rw [thetaNull_apply, show (⟨linePoint t₀ s, hmem s hs⟩ : baseOpen g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (baseMatrix (linePoint t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [quad_linePoint]
      have h1 := sq_mul_sum_sq_le_of_siegelSet hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (norm_thetaConstant_le hδ (hmem s hs) hY a).trans ?_
    exact tsum_exp_characteristic_le hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 hℓ0
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball hrρ
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with hsdef
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, hsdef]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self hMC]; ring
      rw [h, exp_log hw0]
    have hsim : s.im = -(c ^ 2 / 2) := by
      rw [hsdef]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [hsim]; linarith
    have hv := hval s hs
    rw [hQs] at hv
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨linePoint t₀ s, hmem s hs⟩‖ := by
          rw [hv, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (thetaNull M a).1 ⟨linePoint t₀ s, hmem s hs⟩‖ ^ e := hup s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hθline s hs hsim.ge) e) hSpos.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hc0le e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := hlow
      _ = ‖f 1‖ := by rw [hval0]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have key2 : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos hAone
  have hlog := Real.log_le_log (by positivity) key2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ0]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have habs0 := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg habs0 he]

theorem exists_le_of_nearMax_line_of_analyticGood {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : AnalyticGood g c M) : ∃ C : ℝ,
    ∀ (H : BaseRing g) (B e : ℕ) (S : ℝ) (x₀ : baseOpen g), IsThetaSeries ⊤ M H →
      (∀ d m, exponentTrace m < B → seriesCoeff M d m H = 0) → x₀.1 none = 1 →
      SiegelSet c (baseMatrix x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : linePoint (fun p => x₀.1 (some p)) s ∈ baseOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaNull M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS hne hlow hup =>
    le_of_nearMax_line hc hM hA H B e S x₀ hH hB hx₀ hS hne hlow hup⟩

def vanishingSlope (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * siegelDenom g ^ 2) ^ g) * M ^ 2 * siegelDenom g ^ 2 + 1

private theorem nearMaxConst_le_vanishingSlope (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (siegelDenom g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (siegelDenom g : ℝ)) ^ 2 / 2)) ≤ (vanishingSlope g M : ℝ) := by
  have hD : (0 : ℝ) < siegelDenom g := Nat.cast_pos.2 (siegelDenom_pos g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (siegelDenom g : ℝ)) ^ 2 = 2 * (siegelDenom g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (siegelDenom g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (siegelDenom g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (siegelDenom g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (siegelDenom g : ℝ) ^ 2) ^ g with hA
  have hX0 : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (siegelDenom g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have h2A : A / (1 / 2) = 2 * A := by ring
  have hlog0 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hlogA : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h2A, abs_of_nonneg hlog0]
  have hv : (vanishingSlope g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [vanishingSlope, hA, hX]
    push_cast
    ring
  rw [hv]
  have hPA : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) hX0.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right hPA hX0.le]

theorem le_vanishingSlope_of_nearMax_line {g M : ℕ} (hM : 0 < M) (hA : AnalyticGood g (1 / siegelDenom g) M) :
    ∀ (H : BaseRing g) (B e : ℕ) (S : ℝ) (x₀ : baseOpen g), IsThetaSeries ⊤ M H →
      (∀ d m, exponentTrace m < B → seriesCoeff M d m H = 0) → x₀.1 none = 1 →
      SiegelSet (1 / siegelDenom g) (baseMatrix x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : linePoint (fun p => x₀.1 (some p)) s ∈ baseOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaNull M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ vanishingSlope g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS hne hlow hup =>
    (le_of_nearMax_line (one_div_pos.2 (Nat.cast_pos.2 (siegelDenom_pos g))) hM hA H B e S x₀ hH hB hx₀ hS hne
      hlow hup).trans (mul_le_mul_of_nonneg_right (nearMaxConst_le_vanishingSlope g hM) (by positivity))

theorem exists_le_of_nearMax_line (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : BaseRing g) (B e : ℕ) (S : ℝ) (x₀ : baseOpen g), IsThetaSeries ⊤ M H →
      (∀ d m, exponentTrace m < B → seriesCoeff M d m H = 0) → x₀.1 none = 1 →
      SiegelSet c (baseMatrix x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : linePoint (fun p => x₀.1 (some p)) s ∈ baseOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaNull M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, hM₀⟩ := exists_analyticGood g hc
  exact ⟨M₀, fun M hM hM0 => exists_le_of_nearMax_line_of_analyticGood hc hM0 (hM₀ M hM)⟩

end AbcNumberFields.ThetaHeights
