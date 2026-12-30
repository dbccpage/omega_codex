import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.PowerSeriesInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.PadicNormLemmas


noncomputable section

namespace AbsoluteGrothendieck.Q2

section
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology
variable (p : ℕ) [Fact p.Prime]

def TateSenCyclotomicDecomposition : Prop :=
  ∀ (l : ℕ) (γ : baseGaloisGroup p), 2 ≤ l → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) → ∃ R : ℂ_[p] →+ ℂ_[p], (∀ x ∈ cyclotomicTowerClosure p, R x ∈ cyclotomicLevelClosure p (l + 1)) ∧
    (∀ x ∈ cyclotomicTowerClosure p, ‖R x‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * ‖x‖) ∧ ∀ x ∈ cyclotomicTowerClosure p, ∃ V ∈ cyclotomicTowerClosure p, x - R x = V - γ • V ∧
      ‖V‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * ((p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1)))) * ‖x‖

def SEAtEveryPrime : Prop :=
  (∀ (I : Type) [Nonempty I] (d : ℕ) (H : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p]) (g0 : baseGaloisGroup p) (l : ℕ) (g : (Fin d × I) → I → ℂ_[p]) (Y : (Fin d × I) → (Fin d × I) → ℂ_[p]),
    isIntegralContinuousCocycle p H V → g0 ∈ H → 2 ≤ l → ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)) → (∀ j i, ‖g j i‖ ≤ 1) → (∀ j, Tendsto (g j) cofinite (𝓝 0)) → isNullColMatrix Y →
    matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) → (∀ j j', Y j j' ∈ cyclotomicLevelClosure p (l + 1)) → (∀ j, semilinearMatrixAction p V g0 (g j) = fun i => ∑' j', Y j' j * g j' i) →
    ∃ Z : (Fin d × I) → (Fin d × I) → ℂ_[p], isNullColMatrix Z ∧ matrixSupNorm (Z - infiniteIdentityMatrix) ≤ (p : ℝ)⁻¹ ∧ (∀ j j', Z j j' ∈ cyclotomicLevelClosure p (l + 2)) ∧ ∀ j, semilinearMatrixAction p V (g0 ^ p ^ 2) (g j) = fun i => ∑' j', Z j' j * g j' i) ∧
  ∀ (J : Type) [Nonempty J] (Y : nullColMatrix ℂ_[p] J), ‖Y - 1‖ ≤ (p : ℝ)⁻¹ → ‖Y ^ p - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹

end

section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂ AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
variable {p : ℕ} [hp : Fact p.Prime]

theorem inv_norm_primitiveRoot_prime_sq_sub_one {lam : ℂ_[p]} (h : IsPrimitiveRoot lam (p ^ 2)) : ‖lam - 1‖⁻¹ = (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hn := normRootOfUnitySubOne_holds p 2 one_le_two lam h
  have e : ((Nat.totient (p ^ 2) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp.out two_pos, Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le]; simp
  have t0 : Nat.totient (p ^ 2) ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.out.pos 2)).ne'
  rw [← e, one_div, ← inv_inv (p : ℝ), ← hn, ← inv_pow, Real.pow_rpow_inv_natCast (by positivity) t0]

def IsBoundedCyclotomicCoboundary (γ : baseGaloisGroup p) (B : ℝ) (y : ℂ_[p]) : Prop := ∃ V ∈ cyclotomicTowerClosure p, y = V - γ • V ∧ ‖V‖ ≤ B

theorem isBoundedCyclotomicCoboundary_zero (γ : baseGaloisGroup p) {B : ℝ} (h : 0 ≤ B) : IsBoundedCyclotomicCoboundary γ B 0 :=
  ⟨0, (cyclotomicClosureSubfield (p := p)).zero_mem, by rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_zero₄, sub_zero], by rwa [norm_zero]⟩

theorem isBoundedCyclotomicCoboundary_add {γ : baseGaloisGroup p} {B : ℝ} (y y' : ℂ_[p]) : IsBoundedCyclotomicCoboundary γ B y → IsBoundedCyclotomicCoboundary γ B y' → IsBoundedCyclotomicCoboundary γ B (y + y') := by
  rintro ⟨V, hV, rfl, hVn⟩ ⟨V', hV', rfl, hV'n⟩
  refine ⟨V + V', (cyclotomicClosureSubfield (p := p)).add_mem hV hV', ?_, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hVn hV'n)⟩
  rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_add_padicComplex]; ring
variable {ζ : ℕ → ℂ_[p]} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) (hc : ∀ j, ζ (j + 1) ^ p = ζ j)

include hζ in
theorem isBoundedCyclotomicCoboundary_rootOfUnity_mul {l n : ℕ} (hl : 2 ≤ l) (γ : baseGaloisGroup p) (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) {M : ℝ} {z : ℂ_[p]} (hzn : z ^ p ^ n = 1)
    (hzl : z ^ p ^ (l + 1) ≠ 1) {a : ℂ_[p]} (ha : a ∈ cyclotomicLayer p (ζ l)) (haM : ‖a‖ ≤ M) : IsBoundedCyclotomicCoboundary γ ((p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * M) (z * a) := by
  have hp1 : (1 : ℝ) < p := one_lt_cast_prime_real
  obtain ⟨j, hjn, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hzn)
  have hzp : IsPrimitiveRoot z (p ^ j) := by rw [← hj]; exact IsPrimitiveRoot.orderOf z
  have hlj : l + 1 < j := by
    by_contra hc'
    apply hzl
    have e : p ^ (l + 1) = p ^ j * p ^ (l + 1 - j) := by rw [← pow_add, Nat.add_sub_cancel' (not_lt.1 hc')]
    rw [e, pow_mul, hzp.pow_eq_one, one_pow]
  set t := j - l - 2 with ht
  set σ : baseGaloisGroup p := γ ^ (p ^ t) with hσ
  have hχσ : ‖cyclotomicCharValue p σ - 1‖ = (p : ℝ) ^ (-((j - 2 : ℕ) : ℤ)) := by
    have e1 : cyclotomicCharValue p σ = cyclotomicCharValue p γ ^ (p ^ t) := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertiaCyclotomicChar_pow γ (p ^ t)
    rw [e1, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime (Fact.out : p.Prime).two_le hl hγ t]
    congr 3; omega
  have pr : ∀ i ≤ j, IsPrimitiveRoot (z ^ p ^ i) (p ^ (j - i)) := fun i hi => by
    have := isPrimitiveRoot_pow_prime_pow_sub (p := p) (Nat.sub_le j i) hzp
    rwa [Nat.sub_sub_self hi] at this
  have hfix : σ • (z ^ p ^ 2) = z ^ p ^ 2 := ((AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p)) (j - 2) _ (pr 2 (by omega)) σ).2 hχσ.le
  have hmove : σ • z ^ p ^ 1 ≠ z ^ p ^ 1 := by
    intro hf
    have h2 := ((AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p)) (j - 1) _ (pr 1 (by omega)) σ).1 hf
    rw [hχσ] at h2
    have h3 := (zpow_le_zpow_iff_right₀ hp1).1 h2
    omega
  have hz0 : z ≠ 0 := hzp.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  set lam := σ • z * z⁻¹ with hlam
  have hlam2 : lam ^ p ^ 2 = 1 := by
    rw [hlam, mul_pow, ← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_pow, hfix, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
  have hsz : σ • z = lam * z := by rw [hlam, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  have hlamp : lam ^ p ^ 1 ≠ 1 := fun h1 => hmove (by rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertia_smul_pow, hsz, mul_pow, h1, one_mul])
  have hprim : IsPrimitiveRoot lam (p ^ 2) := by
    rw [← orderOf_eq_prime_pow hlamp hlam2]; exact IsPrimitiveRoot.orderOf lam
  have hlam1 : lam ≠ 1 := fun h1 => hlamp (by rw [h1, one_pow])
  have hlam_l : lam ^ p ^ l = 1 := by
    rw [show p ^ l = p ^ 2 * p ^ (l - 2) by rw [← pow_add, Nat.add_sub_cancel' hl], pow_mul, hlam2, one_pow]
  have hlamK : lam ∈ cyclotomicLayer p (ζ l) := mem_cyclotomicLayer_of_pow_eq_one₂ hζ hlam_l
  have h1l : 1 - lam ≠ 0 := sub_ne_zero.2 (Ne.symm hlam1)
  set b := a * (1 - lam)⁻¹ with hb
  have hbK : b ∈ cyclotomicLayer p (ζ l) := mul_mem ha (inv_mem (sub_mem (one_mem _) hlamK))
  have hγb : γ • b = b := smul_eq_of_mem_cyclotomicLayer_of_level hζ γ (le_of_eq hγ) hbK
  have hσb : σ • b = b := galois_pow_smul_eq_of_smul_eq γ hγb _
  have hz1 : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one₂ (pow_ne_zero n hp.out.ne_zero) hzn
  have hM0 : 0 ≤ M := (norm_nonneg a).trans haM
  have hbn : ‖z * b‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * M := by
    rw [norm_mul, hz1, one_mul, hb, norm_mul, norm_inv, norm_sub_rev 1 lam, inv_norm_primitiveRoot_prime_sq_sub_one hprim, mul_comm]
    exact mul_le_mul_of_nonneg_left haM (by positivity)
  refine ⟨∑ i ∈ Finset.range (p ^ t), (γ ^ i) • (z * b), ?_, ?_, ?_⟩
  · refine (cyclotomicClosureSubfield (p := p)).sum_mem (fun i _ => ?_)
    exact cyclotomicTowerClosure_smul_mem _ ((cyclotomicClosureSubfield (p := p)).mul_mem (rootOfUnity_mem_cyclotomicTowerClosure hzn)
      (cyclotomicLayer_zeta_mem_cyclotomicTowerClosure hζ hbK))
  · rw [baseGaloisGroup_smul_sum]
    simp_rw [galois_smul_pow_smul_eq_pow_succ]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => (γ ^ i) • (z * b)), pow_zero,
      AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_one_smul, ← hσ, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_smul_mul₂, hσb, hsz, hb]
    field_simp
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
    rw [norm_baseGaloisGroup_smul_padicComplex]
    exact hbn

include hζ hc in
theorem isBoundedCyclotomicCoboundary_of_isBoundedComponentSum {l n : ℕ} (hl : 2 ≤ l) (h : l + 1 ≤ n) (γ : baseGaloisGroup p) (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) {M : ℝ} {y : ℂ_[p]}
    (hy : IsBoundedComponentSum ζ (l + 1) n M y) : IsBoundedCyclotomicCoboundary γ ((p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (tateSenTraceConstant p l * M)) y := by
  obtain ⟨a, haK, ha0, haM, rfl⟩ := hy
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (haM 0)
  have hC := tateSenTraceConstant_ge1 (p := p) l
  have z0 := isBoundedCyclotomicCoboundary_zero γ (B := (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (tateSenTraceConstant p l * M)) (by positivity)
  refine Finset.sum_induction _ _ isBoundedCyclotomicCoboundary_add z0 fun k hk => ?_
  by_cases hk0 : k = 0
  · subst hk0; rwa [ha0, mul_zero]
  have u : ∀ i, (ζ n ^ k * ζ (l + 1) ^ i) ^ p ^ n = 1 ∧ (ζ n ^ k * ζ (l + 1) ^ i) ^ p ^ (l + 1) ≠ 1 := fun i => by
    have he : p ^ n = p ^ (n - (l + 1)) * p ^ (l + 1) := by rw [← pow_add, Nat.sub_add_cancel h]
    have e : (ζ (l + 1) ^ i) ^ p ^ (l + 1) = 1 := by rw [pow_right_comm, (hζ _).pow_eq_one, one_pow]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [mul_pow, pow_right_comm, (hζ n).pow_eq_one, one_pow, one_mul, he, mul_comm, pow_mul, e, one_pow]
    rw [mul_pow, e, mul_one, ← pow_mul, (hζ n).pow_eq_one_iff_dvd, he] at h1
    exact hk0 (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos _) h1) (Finset.mem_range.1 hk))
  obtain ⟨w, hw, wb, c, cK, -, cM, e⟩ := exists_isBoundedComponentSum_sub hζ hc (one_le_two.trans hl) l.le_succ (haK k)
  have le : tateSenTraceConstant p l * ‖a k‖ ≤ tateSenTraceConstant p l * M := mul_le_mul_of_nonneg_left (haM k) (by linarith)
  rw [eq_add_of_sub_eq' e, mul_add, Finset.mul_sum]
  refine isBoundedCyclotomicCoboundary_add _ _ (by simpa using isBoundedCyclotomicCoboundary_rootOfUnity_mul hζ hl γ hγ (u 0).1 (u 0).2 hw (wb.trans le)) (Finset.sum_induction _ _ isBoundedCyclotomicCoboundary_add z0 fun i _ => ?_)
  rw [← mul_assoc (ζ n ^ k)]
  exact isBoundedCyclotomicCoboundary_rootOfUnity_mul hζ hl γ hγ (u i).1 (u i).2 (cK i) ((cM i).trans le)

theorem tateSenCyclotomicDecomposition_holds : TateSenCyclotomicDecomposition p := by
  intro l γ hl hγ
  have hp1 : (1 : ℝ) < p := one_lt_cast_prime_real
  obtain ⟨ζ, hζ, hc⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.exists_compatible_roots_of_unity (p := p)
  obtain ⟨F, hF1, -, -, hF4, hF5⟩ := exists_additive_projection_cyclotomicLayer hζ hc (l := l + 1) (by omega) 1 (by simp [cyclotomicCharValue]; positivity)
  have hC := tateSenTraceConstant_ge1 (p := p) l
  have mo : tateSenTraceConstant p (l + 1) ≤ tateSenTraceConstant p l := Real.rpow_le_rpow_of_exponent_le hp1.le (one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le (by omega)) (by linarith)))
  refine ⟨F, hF1, fun x hx => (hF4 x hx).trans (mul_le_mul_of_nonneg_right mo (norm_nonneg _)), exists_sub_eq_sub_smul_of_telescoping γ F (B := tateSenTraceConstant p l * (tateSenTraceConstant p l * (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))))) (C := tateSenTraceConstant p (l + 1))
    (by positivity) (cyclotomicTowerUnion hc (l + 1)) (fun y hy => cyclotomicTowerUnion_le_closure hζ hc _ hy) (fun x hx ε hε => ?_) hF4 ?_⟩
  · obtain ⟨m, -, z, hz, hxz⟩ := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.ax_exists_cyclotomic_approx_of_fixed ζ (fun m _ => hζ m) x hx ε hε
    exact ⟨z, ⟨max m (l + 1), le_max_right _ _, cyclotomicLevel_mono hc (le_max_left m _) hz⟩, hxz⟩
  rintro d ⟨n, hn, hd⟩
  obtain ⟨V, hVK, he, hb⟩ := isBoundedCyclotomicCoboundary_of_isBoundedComponentSum hζ hc hl hn γ hγ (hF5 n hn d hd)
  refine ⟨V, hVK, he, hb.trans ?_⟩
  calc _ ≤ (p : ℝ) ^ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (tateSenTraceConstant p l * (tateSenTraceConstant p l * ‖d‖)) := by gcongr
    _ = _ := by ring

end

section
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem norm_nullColMatrix_pow_prime_sub_one_le {J : Type} [Nonempty J] (Y : nullColMatrix ℂ_[p] J)
    (hY : ‖Y - 1‖ ≤ (p : ℝ)⁻¹) : ‖Y ^ p - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set Z := Y - 1 with hZ
  have hZ1 : ‖Z‖ ≤ 1 := hY.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  have hYZ : Y = Z + 1 := by rw [hZ]; abel
  rw [hYZ, (Commute.one_right Z).add_pow, Finset.sum_range_succ', pow_zero, one_pow, one_mul,
    Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  rw [one_pow, mul_one]
  refine (norm_mul_le _ _).trans ?_
  have hpow : ‖Z ^ (m + 1)‖ ≤ ‖Z‖ ^ (m + 1) := norm_pow_le' Z (Nat.succ_pos m)
  rcases Nat.lt_or_ge (m + 1) p with hlt | hge
  · have hc := (norm_natCast_nullColMatrix_le (J := J) (p.choose (m + 1))).trans
      (norm_prime_choose_le_inv (m + 1) (by omega) hlt)
    have hZm : ‖Z ^ (m + 1)‖ ≤ (p : ℝ)⁻¹ := hpow.trans ((pow_le_of_le_one (norm_nonneg _) hZ1 m.succ_ne_zero).trans hY)
    calc ‖Z ^ (m + 1)‖ * ‖((p.choose (m + 1) : ℕ) : nullColMatrix ℂ_[p] J)‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
          gcongr
      _ = _ := by rw [sq, mul_inv]
  · have hm' : m + 1 = p := by omega
    rw [hm', Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    rw [hm'] at hpow
    refine hpow.trans ?_
    calc ‖Z‖ ^ p ≤ ‖Z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hZ1 hp2
      _ ≤ (p : ℝ)⁻¹ ^ 2 := by gcongr
      _ = _ := inv_pow _ _

theorem entries_mem_cyclotomicLevelClosure_iff_galois_fixed {J : Type} {L : ℕ} (Y : nullColMatrix ℂ_[p] J) : (∀ j j', Y.1 j j' ∈ cyclotomicLevelClosure p L) ↔ ∀ σ : baseGaloisGroup p, ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ)) → czeroMatrixGaloisHom σ Y = Y :=
  ⟨fun h σ hσ => Subtype.ext (funext fun i => funext fun j => by rw [czeroMatrixGaloisHom_val]; exact h i j σ hσ), fun h i j σ hσ => by
    have := congrFun (congrFun (congrArg Subtype.val (h σ hσ)) i) j
    rwa [czeroMatrixGaloisHom_val] at this⟩

theorem smul_mem_cyclotomicLevelClosure {L : ℕ} (τ : baseGaloisGroup p) {x : ℂ_[p]} (h : x ∈ cyclotomicLevelClosure p L) : τ • x ∈ cyclotomicLevelClosure p L := fun σ hσ => by
  have e : cyclotomicCharValue p (τ⁻¹ * σ * τ) = cyclotomicCharValue p σ := congrArg Units.val (by rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul] : inertiaCyclotomicChar p _ = inertiaCyclotomicChar p σ)
  have := h (τ⁻¹ * σ * τ) (e ▸ hσ)
  conv_rhs => rw [← this]
  rw [← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, ← AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.padicInertiaSubgroup_mul_smul, ← mul_assoc, mul_inv_cancel_left]

theorem se_of_atEveryPrime : SEAtEveryPrime p := by
  refine ⟨fun I _ d H V g0 l g Y hV hg0 hl hχ hg1 hgc hY hn hK h0 => ?_, fun J _ => norm_nullColMatrix_pow_prime_sub_one_le⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases isEmpty_or_nonempty (Fin d × I) with hJ | hJ
  · exact ⟨Y, hY, matrixSupNorm_le_of_forall_le (by positivity) fun j => isEmptyElim j, fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  have r1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)
  have k : ∀ n : ℕ, ∃ Z : nullColMatrix ℂ_[p] (Fin d × I), ‖Z - 1‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (∀ j j', Z.1 j j' ∈ cyclotomicLevelClosure p (l + 1)) ∧
      ∀ j, semilinearMatrixAction p V (g0 ^ (n + 1)) (g j) = fun i => ∑' j', Z.1 j' j * g j' i := fun n => by
    induction n with
    | zero => exact ⟨toCzeroMatrixRing Y hY, hn, hK, by rw [zero_add, pow_one]; exact h0⟩
    | succ n ih =>
      obtain ⟨Z, z1, z2, z3⟩ := ih
      have hgn : g0 ^ (n + 1) ∈ H := pow_mem hg0 _
      obtain ⟨W, hW⟩ : ∃ W, W = czeroMatrixGaloisHom (g0 ^ (n + 1)) (toCzeroMatrixRing Y hY) := ⟨_, rfl⟩
      have wv : ∀ a b, W.1 a b = (g0 ^ (n + 1)) • Y a b := fun a b => by rw [hW, czeroMatrixGaloisHom_val]; rfl
      have w1 : ‖W - 1‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hW, ← map_one (czeroMatrixGaloisHom (g0 ^ (n + 1))), ← map_sub]
        refine nullColMatrix_norm_le_of_forall_le _ _ (by positivity) fun a b => ?_
        rw [czeroMatrixGaloisHom_val, norm_baseGaloisGroup_smul]
        exact (norm_entry_le_matrixSupNorm (toCzeroMatrixRing Y hY - 1).2 a b).trans hn
      refine ⟨Z * W, ?_, (entries_mem_cyclotomicLevelClosure_iff_galois_fixed _).2 fun σ hσ => by rw [map_mul, (entries_mem_cyclotomicLevelClosure_iff_galois_fixed Z).1 z2 σ hσ, (entries_mem_cyclotomicLevelClosure_iff_galois_fixed W).1 (fun a b => wv a b ▸ smul_mem_cyclotomicLevelClosure _ (hK a b)) σ hσ], fun j => ?_⟩
      · rw [show Z * W - 1 = (Z - 1) * (W - 1) + ((Z - 1) + (W - 1)) by noncomm_ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (z1.trans r1)).trans w1))
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le z1 w1)))
      rw [pow_succ, semilinearMatrixAction_mul hV hgn hg0 (hgc j), h0 j, semilinearMatrixAction_tsum_mul hV hgn hg1 hgc (isNullColMatrix_tendsto_column hY j)]
      funext i
      calc _ = ∑' j', W.1 j' j * ∑' j'', Z.1 j'' j' * g j'' i := tsum_congr fun j' => by rw [wv, congrFun (z3 j') i]
        _ = ∑' j'', (∑' j', Z.1 j'' j' * W.1 j' j) * g j'' i := tsum_mul_tsum_mul_eq_tsum_tsum_mul hg1 Z.2 (isNullColMatrix_tendsto_column W.2 j) i
        _ = _ := tsum_congr fun j'' => by rw [nullColMatrix_val_mul]; rfl
  obtain ⟨Z, z1, z2, z3⟩ := k (p - 1)
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at z3
  have lv : ‖cyclotomicCharValue p (g0 ^ p) - 1‖ = (p : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) := by
    have := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime (Fact.out : p.Prime).two_le hl hχ 1
    rwa [pow_one, ← show cyclotomicCharValue p (g0 ^ p) = _ from AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertiaCyclotomicChar_pow g0 p] at this
  refine ⟨(Z ^ p).1, (Z ^ p).2, nullColMatrix_norm_pow_prime_sub_one_le Z z1, (entries_mem_cyclotomicLevelClosure_iff_galois_fixed _).2 fun σ hσ => ?_, fun j => ?_⟩
  · rw [map_pow, (entries_mem_cyclotomicLevelClosure_iff_galois_fixed Z).1 z2 σ (hσ.trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))]
  · rw [sq, pow_mul]
    exact semilinearMatrixAction_pow_frame hV (pow_mem hg0 p) lv hg1 hgc Z.2 z2 z3 p (Fact.out : p.Prime).one_le j

theorem norm_cyclotomicCharValue_pow_prime_pow_sub_one₂ (γ : baseGaloisGroup p) (m v : ℕ) (hm : 2 ≤ m) (hγ : ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ))) : ‖cyclotomicCharValue p (γ ^ (p ^ v)) - 1‖ = (p : ℝ) ^ (-((m + v : ℕ) : ℤ)) := by
  rw [show cyclotomicCharValue p (γ ^ p ^ v) = _ from AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.inertiaCyclotomicChar_pow γ (p ^ v)]; exact AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower.lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime (Fact.out : p.Prime).two_le hm hγ v

end

end AbsoluteGrothendieck.Q2
