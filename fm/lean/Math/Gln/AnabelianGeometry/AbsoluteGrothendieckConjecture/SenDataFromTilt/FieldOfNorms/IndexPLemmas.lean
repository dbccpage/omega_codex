import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.ArtinSchreierElement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1 Filter Topology

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_le_pow_prime_pow {X : ℝ} (hX : 1 < X) (V : ℝ) : ∃ n : ℕ, V ≤ X ^ (p ^ n) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (V / (X - 1)) hp1
  refine ⟨n, ?_⟩
  have h1 := one_add_mul_le_pow (a := X - 1) (by linarith) (p ^ n)
  have hX1 : 0 < X - 1 := by linarith
  push_cast at h1
  have : V ≤ (p : ℝ) ^ n * (X - 1) := by
    rw [div_lt_iff₀ hX1] at hn; linarith
  calc V ≤ (p : ℝ) ^ n * (X - 1) := this
    _ ≤ 1 + (p : ℝ) ^ n * (X - 1) := by linarith
    _ ≤ (1 + (X - 1)) ^ (p ^ n) := h1
    _ = X ^ (p ^ n) := by ring_nf

theorem one_lt_and_pow_eight_mul_sq_lt_three {X : ℝ} (hX : X = 1 + 1 / (8 * (p : ℝ) ^ 2)) : 1 < X ∧ X ^ (8 * p ^ 2) < 3 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h8 : (0 : ℝ) < 8 * (p : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hX]
    have : 0 < 1 / (8 * (p : ℝ) ^ 2) := by positivity
    linarith
  have h1 : X ≤ Real.exp (1 / (8 * (p : ℝ) ^ 2)) := by
    rw [hX, add_comm]; exact Real.add_one_le_exp _
  have h2 : X ^ (8 * p ^ 2) ≤ Real.exp (1 / (8 * (p : ℝ) ^ 2)) ^ (8 * p ^ 2) :=
    pow_le_pow_left₀ (by rw [hX]; positivity) h1 _
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((8 * p ^ 2 : ℕ) : ℝ) * (1 / (8 * (p : ℝ) ^ 2)) = 1 := by
    push_cast; field_simp
  rw [h3] at h2
  have := Real.exp_one_lt_d9
  linarith

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem eps_pow_k (TP : PreTiltData p Cb) (k : ℕ) : TP.eps k ^ (p ^ k) = TP.eps 0 := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih => rw [pow_succ', pow_mul, TP.eps_pow k, ih]

theorem norm_eps_sub_one_pow_and_bounds (TP : PreTiltData p Cb) (k : ℕ) :
    ‖TP.eps k - 1‖ ^ (p ^ k) = ‖TP.eps 0 - 1‖ ∧ 0 < ‖TP.eps k - 1‖ ∧ ‖TP.eps k - 1‖ < 1 := by
  have hq : ‖TP.eps k - 1‖ ^ (p ^ k) = ‖TP.eps 0 - 1‖ := by
    rw [← norm_pow, sub_pow_char_pow, one_pow, eps_pow_k]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hρ0 : 0 < ‖TP.eps 0 - 1‖ := by rw [TP.norm_eps_sub_one]; positivity
  have hρ1 : ‖TP.eps 0 - 1‖ < 1 := by
    rw [TP.norm_eps_sub_one]
    apply Real.rpow_lt_one_of_one_lt_of_neg hp1
    have : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
    linarith
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  refine ⟨hq, ?_, ?_⟩
  · by_contra h
    have h0 : ‖TP.eps k - 1‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_pow hpk] at hq; linarith
  · by_contra h
    push Not at h
    have : (1 : ℝ) ≤ ‖TP.eps k - 1‖ ^ (p ^ k) := one_le_pow₀ h
    linarith

def invNormEpsSubOne (TP : PreTiltData p Cb) (k : ℕ) : ℝ := ‖TP.eps k - 1‖⁻¹

theorem invNormEpsSubOne_spec (TP : PreTiltData p Cb) (k : ℕ) :
    1 < invNormEpsSubOne TP k ∧ invNormEpsSubOne TP k ^ (p ^ k) = ‖TP.eps 0 - 1‖⁻¹ := by
  obtain ⟨hq, h0, h1⟩ := norm_eps_sub_one_pow_and_bounds TP k
  exact ⟨one_lt_inv₀ h0 |>.2 h1, by rw [invNormEpsSubOne, inv_pow, hq]⟩

theorem invNormEpsSubOne_small (TP : PreTiltData p Cb) {X : ℝ} (hX : 1 < X) :
    ∃ k, invNormEpsSubOne TP k ≤ X := by
  obtain ⟨k, hk⟩ := exists_le_pow_prime_pow (p := p) hX ‖TP.eps 0 - 1‖⁻¹
  refine ⟨k, ?_⟩
  obtain ⟨h1, h2⟩ := invNormEpsSubOne_spec TP k
  rw [← pow_le_pow_iff_left₀ (by linarith) (by linarith) (pow_ne_zero k hp.out.ne_zero), h2]
  exact hk

theorem exists_fixed_norm_between_invNormEpsSubOne_mul (TP : PreTiltData p Cb) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ z : Cb, isFixedBySubgroup p (cyclotomicCharKer p) z ∧ r ≤ ‖z‖ ∧ ‖z‖ ≤ invNormEpsSubOne TP k * r := by
  obtain ⟨-, hq0, -⟩ := norm_eps_sub_one_pow_and_bounds TP k
  obtain ⟨hb1, -⟩ := invNormEpsSubOne_spec TP k
  set e := TP.eps k - 1 with hedef
  set b := invNormEpsSubOne TP k with hb
  have hbe : b = ‖e‖⁻¹ := rfl
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (K := ℝ) hr hb1
  refine ⟨e ^ (-(n + 1)), ?_, ?_, ?_⟩
  · intro σ hσ
    have h := isFixedBySubgroup_eps_sub_one TP k σ hσ
    show (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ) (e ^ (-(n + 1))) = _
    rw [map_zpow₀]
    exact congrArg (· ^ (-(n + 1))) h
  · rw [norm_zpow, zpow_neg, ← inv_zpow, ← hbe]
    exact hn.2.le
  · rw [norm_zpow, zpow_neg, ← inv_zpow, ← hbe, zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hn.1 (by positivity)

def hasRelSharpApproxWith (TP : PreTiltData p Cb) (H : Subgroup (baseGaloisGroup p)) (B : ℝ) : Prop :=
  ∀ y : ℂ_[p], isFixedBySubgroup p H y → ∃ x : Cb, isFixedBySubgroup p H x ∧ ‖TP.sharp x - y‖ ≤ B / p * ‖y‖

theorem relB_of_P (TP : PreTiltData p Cb) (k : ℕ) {H : Subgroup (baseGaloisGroup p)}
    (hH : H ≤ cyclotomicCharKer p) (hP : hasSharpApproxModP TP H) : hasRelSharpApproxWith TP H (invNormEpsSubOne TP k) := by
  intro y hy
  by_cases hy0 : y = 0
  · refine ⟨0, fun σ _ => smul_zero σ, ?_⟩
    rw [preTiltData_sharp_zero, hy0, sub_zero, norm_zero, mul_zero]
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨z, hz, hz1, hz2⟩ := exists_fixed_norm_between_invNormEpsSubOne_mul TP k hr
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith
  have hsz : ‖TP.sharp z‖ = ‖z‖ := TP.sharp_norm z
  have hsz0 : TP.sharp z ≠ 0 := by
    intro h; rw [h, norm_zero] at hsz; exact hz0 (norm_eq_zero.1 hsz.symm)
  have hfy : isFixedBySubgroup p H (y / TP.sharp z) := by
    intro σ hσ
    have h1 := sharp_fix TP hz σ (hH hσ)
    rw [smul_div₀', hy σ hσ, h1]
  obtain ⟨x', hx', -, hx'2⟩ := hP (y / TP.sharp z) hfy (by
    rw [norm_div, hsz, div_le_one (norm_pos_iff.2 hz0)]; exact hz1)
  refine ⟨x' * z, fun σ hσ => by rw [smul_mul', hx' σ hσ, hz σ (hH hσ)], ?_⟩
  have e : TP.sharp (x' * z) - y = -((y / TP.sharp z - TP.sharp x') * TP.sharp z) := by
    rw [map_mul]; field_simp; ring
  rw [e, norm_neg, norm_mul, hsz]
  calc ‖y / TP.sharp z - TP.sharp x'‖ * ‖z‖ ≤ (p : ℝ)⁻¹ * (invNormEpsSubOne TP k * ‖y‖) :=
        mul_le_mul hx'2 hz2 (norm_nonneg _) (by positivity)
    _ = invNormEpsSubOne TP k / p * ‖y‖ := by ring

theorem as_series {r : Cb} (hr : ‖r‖ < 1) : ∃ v : Cb, v ^ p - v = r ∧ ‖v‖ ≤ ‖r‖ := by
  set s : ℕ → Cb := fun N => ∑ n ∈ Finset.range N, r ^ (p ^ n) with hs
  have hr0 : 0 ≤ ‖r‖ := norm_nonneg _
  have hterm : ∀ n, ‖r ^ (p ^ n)‖ ≤ ‖r‖ * ‖r‖ ^ n := by
    intro n
    rw [norm_pow, ← pow_succ']
    exact pow_le_pow_of_le_one hr0 hr.le (Nat.lt_pow_self hp.out.one_lt)
  have hstep : ∀ N, dist (s N) (s (N + 1)) ≤ ‖r‖ * ‖r‖ ^ N := by
    intro N
    rw [dist_eq_norm, hs]
    simp only [Finset.sum_range_succ, sub_add_cancel_left, norm_neg]
    exact hterm N
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hstep)
  have hsp : ∀ N, s N ^ p - s N = r ^ (p ^ N) - r := by
    intro N
    rw [hs]
    simp only
    rw [sum_pow_char]
    induction N with
    | zero => simp
    | succ N ih =>
      have e : (r ^ (p ^ N)) ^ p = r ^ (p ^ (N + 1)) := by rw [← pow_mul, ← pow_succ]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, e]
      linear_combination ih
  have t1 : Tendsto (fun N => s N ^ p - s N) atTop (𝓝 (S ^ p - S)) :=
    ((continuous_pow p).tendsto S |>.comp hS).sub hS
  have t2 : Tendsto (fun N => s N ^ p - s N) atTop (𝓝 (0 - r)) := by
    simp only [hsp]
    refine Tendsto.sub ?_ tendsto_const_nhds
    apply squeeze_zero_norm (fun N => hterm N)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul ‖r‖
  have hSr : S ^ p - S = -r := by rw [tendsto_nhds_unique t1 t2, zero_sub]
  refine ⟨-S, ?_, ?_⟩
  · rw [neg_pow, neg_one_pow_char Cb p]
    linear_combination -hSr
  · have hcl : IsClosed {x : Cb | ‖x‖ ≤ ‖r‖} := isClosed_le continuous_norm continuous_const
    have : ‖S‖ ≤ ‖r‖ := hcl.mem_of_tendsto hS (Eventually.of_forall fun N =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 (fun n _ => by
        rw [norm_pow]; exact pow_le_of_le_one hr0 hr.le (pow_ne_zero _ hp.out.ne_zero)))
    rwa [norm_neg]

theorem sharp_add_sc (TP : PreTiltData p Cb) {x y s : Cb} (hx : ‖x‖ ≤ max 1 ‖s‖)
    (hy : ‖y‖ ≤ max 1 ‖s‖) :
    ‖TP.sharp (x + y) - TP.sharp x - TP.sharp y‖ ≤ max 1 ‖s‖ * (p : ℝ)⁻¹ := by
  by_cases hs : ‖s‖ ≤ 1
  · rw [max_eq_left hs] at hx hy ⊢
    rw [one_mul]; exact TP.sharp_add x y hx hy
  push Not at hs
  rw [max_eq_right hs.le] at hx hy ⊢
  have hs0 : s ≠ 0 := by intro h; rw [h, norm_zero] at hs; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have ex : x = s * (x / s) := by field_simp
  have ey : y = s * (y / s) := by field_simp
  have exy : x + y = s * (x / s + y / s) := by field_simp
  have h := TP.sharp_add (x / s) (y / s) (by rw [norm_div, div_le_one hsn]; exact hx)
    (by rw [norm_div, div_le_one hsn]; exact hy)
  have hxy' : TP.sharp (x + y) = TP.sharp s * TP.sharp (x / s + y / s) := by
    rw [← map_mul, ← exy]
  have hx' : TP.sharp x = TP.sharp s * TP.sharp (x / s) := by rw [← map_mul, ← ex]
  have hy' : TP.sharp y = TP.sharp s * TP.sharp (y / s) := by rw [← map_mul, ← ey]
  have e : TP.sharp (x + y) - TP.sharp x - TP.sharp y =
      TP.sharp s * (TP.sharp (x / s + y / s) - TP.sharp (x / s) - TP.sharp (y / s)) := by
    rw [hxy', hx', hy']; ring
  rw [e, norm_mul, TP.sharp_norm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
