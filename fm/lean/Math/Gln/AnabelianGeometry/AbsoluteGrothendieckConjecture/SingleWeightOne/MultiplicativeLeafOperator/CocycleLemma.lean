import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SubstitutionNearIdentity

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

section Gen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]

theorem norm_pow_sub_one_le_of_norm_one {t : K} (ht : ‖t‖ = 1) (k : ℕ) : ‖t ^ k - 1‖ ≤ ‖t - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : t ^ (k + 1) - 1 = t * (t ^ k - 1) + (t - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul, ht, one_mul]
    exact ih

theorem twistedSubstMatrix_cont (ι : ℤ_[p] →+* K) (hι : ∀ z, ‖ι z‖ ≤ ‖z‖)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (H : Subgroup (padicInertiaSubgroup p)) (v : K)
    (hv : v ≠ 0) (hv1 : ‖v‖ < 1) (hsv : ∀ σ : padicInertiaSubgroup p, ‖σ • v‖ = ‖v‖)
    (hvc : Tendsto (fun σ : padicInertiaSubgroup p => σ • v) (𝓝 1) (𝓝 v))
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (hUC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k) :
    Tendsto (fun σ => matrixSupNorm (twistedSubstMatrix ι a U v σ - infiniteIdentityMatrix)) (𝓝[(H : Set (padicInertiaSubgroup p))] 1)
      (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hv1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N', hN'⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  set Kk := N + N' with hKk
  have hvc' : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖σ • v - v‖ < ε * ‖v‖ := by
    have := (Metric.tendsto_nhds.1 hvc) (ε * ‖v‖) (mul_pos hε hv0)
    filter_upwards [this] with σ hσ
    rwa [dist_eq_norm] at hσ
  have hev : ∀ᶠ σ in 𝓝[(H : Set (padicInertiaSubgroup p))] 1,
      (∀ i j, (p : ℤ_[p]) ^ Kk ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) ∧
      (∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ Kk) ∧
      ‖σ • v - v‖ < ε * ‖v‖ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [haC Kk, hUC Kk, hvc'] with σ h1 h2 h3 hσ
    exact ⟨h1 hσ, h2 hσ, h3⟩
  filter_upwards [hev] with σ ⟨ha, hU, hvσ⟩
  set m : ℝ := max (max (‖v‖ ^ N) ((p : ℝ)⁻¹ ^ N')) (‖σ • v - v‖ / ‖v‖) with hm
  have hmε : m < ε := by
    refine max_lt (max_lt hN hN') ?_
    rwa [div_lt_iff₀ hv0]
  have hm0 : 0 ≤ m := le_trans (pow_nonneg (norm_nonneg _) N) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hS : ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ smallSeriesIdeal p Kk 0 :=
    fun i j => maxIdeal_pow_le_smallSeriesIdeal Kk (hU i j)
  have hP : ∀ k, galoisSubstSeries p a σ k - X k ∈ smallSeriesIdeal p Kk 1 := fun k =>
    galoisSubstSeries_sub_X_mem_smallSeriesIdeal a σ Kk k (ha k)
  have hpN : (p : ℝ) ^ (-(N' : ℤ)) ≤ (p : ℝ)⁻¹ ^ N' := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have hentry : ∀ x y, ‖twistedSubstMatrix ι a U v σ x y -
      (infiniteIdentityMatrix : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → K) x y‖ ≤ m := by
    intro x y
    have hca := twistedSubstEntryCoeff_near a U σ Kk hS hP x y
    have hσv0 : σ • v ≠ 0 := fun hh => hv (by simpa using congrArg (σ⁻¹ • ·) hh)
    simp only [infiniteIdentityMatrix]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl] at hca ⊢
      set u : K := v * (σ • v)⁻¹ with hu
      have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, norm_inv, hsv, mul_inv_cancel₀ hv0.ne']
      have e : twistedSubstMatrix ι a U v σ x x - 1 =
          u ^ x.2.degree * ι (twistedSubstEntryCoeff p a U σ x.1 x.1 x.2 x.2 - 1) + (u ^ x.2.degree - 1) := by
        unfold twistedSubstMatrix
        rw [hu, mul_pow, inv_pow, map_sub, map_one]
        ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_pow, hu1, one_pow, one_mul]
        refine (hι _).trans (hca.trans ?_)
        refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
        refine le_trans (zpow_mono ?_) hpN
        omega
      · refine (norm_pow_sub_one_le_of_norm_one hu1 _).trans ?_
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        rw [hu, show v * (σ • v)⁻¹ - 1 = (v - σ • v) * (σ • v)⁻¹ by field_simp, norm_mul,
          norm_inv, hsv, ← norm_neg, neg_sub, div_eq_mul_inv]
    · rw [if_neg hxy, sub_zero]
      rw [if_neg hxy, sub_zero] at hca
      rcases lt_or_ge x.2.degree y.2.degree with hlt | hge
      · rw [twistedSubstMatrix_lt ι a U v σ hlt, norm_zero]; exact hm0
      · unfold twistedSubstMatrix
        rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hsv]
        have e : ‖v‖ ^ x.2.degree = ‖v‖ ^ (x.2.degree - y.2.degree) * ‖v‖ ^ y.2.degree := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [e, mul_inv_cancel_right₀ (pow_pos hv0 _).ne']
        rcases lt_or_ge (x.2.degree - y.2.degree) N with hd | hd
        · refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv1.le)).trans ?_
          refine (hι _).trans (hca.trans ?_)
          refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
          refine le_trans (zpow_mono ?_) hpN
          omega
        · refine (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
            ((hι _).trans (PadicInt.norm_le_one _))).trans ?_
          refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
          exact pow_le_pow_of_le_one (norm_nonneg _) hv1.le hd
  have hle : matrixSupNorm (twistedSubstMatrix ι a U v σ - infiniteIdentityMatrix) ≤ m :=
    Real.iSup_le (fun x => Real.iSup_le (fun y => by simpa only [Pi.sub_apply] using hentry x y) hm0) hm0
  have hnn : 0 ≤ matrixSupNorm (twistedSubstMatrix ι a U v σ - infiniteIdentityMatrix) :=
    Real.iSup_nonneg fun x => Real.iSup_nonneg fun y => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_le_of_lt hle hmε

end Gen

theorem norm_padicIntReduction_le (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CharP Cb p]
    (z : ℤ_[p]) : ‖padicIntReduction p Cb z‖ ≤ ‖z‖ := by
  rcases lt_or_eq_of_le (PadicInt.norm_le_one z) with hz | hz
  · have hmem : z ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hz
    rw [RingHom.mem_ker] at hmem
    unfold padicIntReduction
    rw [RingHom.comp_apply, hmem, map_zero, norm_zero]
    exact norm_nonneg _
  · rw [hz]
    exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_padicIntReduction_le_one Cb z

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem untiltCocycleMatrix_cocycle_bounds (TD : CyclotomicTiltData p Cb) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (vb : Cb)
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (hU : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    (hUC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    isIntegralContinuousCocycle p H (tiltCocycleMatrix p a U vb) ∧ (∀ n, isIntegralContinuousCocycle p H (untiltCocycleMatrix p TD a U vb n)) ∧
      ∀ n, ∀ σ ∈ H, ∀ x y, ‖untiltCocycleMatrix p TD a U vb n σ x y -
        TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (tiltCocycleMatrix p a U vb σ x y))‖ ≤
          (p : ℝ)⁻¹ := by
  obtain ⟨hcb, hcn⟩ := cocycleMatrix_mul TD a U H ha hU vb h0 h1
  refine ⟨⟨fun σ _ => (tilt_untilt_cocycleMatrix_integral TD a U vb h0 h1 σ).1, hcb, ?_⟩,
    fun n => ⟨fun σ _ => (tilt_untilt_cocycleMatrix_integral TD a U vb h0 h1 σ).2 n, hcn n, ?_⟩,
    fun n σ _ x y => untiltCocycleMatrix_sub_sharp_le TD a U vb h0 h1 n σ x y⟩
  · have hvc : Tendsto (fun σ : padicInertiaSubgroup p => σ • vb) (𝓝 1) (𝓝 vb) := by
      have := (TD.orbit_cont vb).tendsto 1
      simpa using this
    exact twistedSubstMatrix_cont (padicIntReduction p Cb) (norm_padicIntReduction_le Cb) a U H vb (norm_pos_iff.1 h0) h1
      (TD.isom · vb) hvc haC hUC
  · obtain ⟨hc0, hc1⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
    have hvc : Tendsto (fun σ : padicInertiaSubgroup p => σ • sharpRadiusElement p TD vb n) (𝓝 1)
        (𝓝 (sharpRadiusElement p TD vb n)) := by
      have := ((rankOneBaseCp p).orbit_cont (sharpRadiusElement p TD vb n)).tendsto 1
      rw [one_smul] at this
      exact this
    exact twistedSubstMatrix_cont (rankOneBaseCp p).ι (fun z => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm z).le) a U H _
      (norm_pos_iff.1 hc0) hc1 (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_smul_sharpRadiusElement TD vb n) hvc haC hUC

theorem untiltCocycleMatrix_cocycle_bounds_one (TD : CyclotomicTiltData p Cb) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (vb : Cb)
    (ha : ∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ)
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    isIntegralContinuousCocycle p H (tiltCocycleMatrix p a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb) ∧
      (∀ n, isIntegralContinuousCocycle p H (untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n)) ∧
      ∀ n, ∀ σ ∈ H, ∀ x y,
        ‖untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n σ x y -
          TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm
            (tiltCocycleMatrix p a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb σ x y))‖ ≤
          (p : ℝ)⁻¹ := by
  refine untiltCocycleMatrix_cocycle_bounds TD H a _ vb ha haC (fun σ _ τ _ => ?_) (fun k => ?_) h0 h1
  · funext i j
    rw [Matrix.one_mul, Matrix.map_apply]
    unfold galoisSubst
    rw [Matrix.one_apply]
    split_ifs
    · exact (mvPowerSeries_subst_one (galoisSubstSeries_hasSubst a σ)).symm
    · rw [← coe_substAlgHom (galoisSubstSeries_hasSubst a σ), map_zero]
  · exact Filter.Eventually.of_forall fun σ _ i j => by simp

end Tilt

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
