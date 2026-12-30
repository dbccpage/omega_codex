import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.KirillovKernel
open AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem mv_meas [NeZero n] : Measurable (mv : G K n → ℝ) := by
  refine measurable_of_Iio fun c => ?_
  have e : (mv : G K n → ℝ) ⁻¹' Iio c = ⋃ ξ : {ξ : Fin n → K // ξ ≠ 0}, ⋃ t : I1 K,
      {g : G K n | Lev 1 (act (rv ξ.1) (scA t.1 * g)) ∧ ‖inf (act (rv ξ.1) (scA t.1 * g))‖ < c} := by
    ext g
    simp only [mem_preimage, mem_Iio, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨_, ⟨ξ, h0, t, ht, hl, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (minimalVectorSet_nonempty g) h
      exact ⟨⟨ξ, h0⟩, ⟨t, ht⟩, hl, hr⟩
    · rintro ⟨ξ, t, hl, hr⟩
      exact (mv_le ξ.2 t.2 hl).trans_lt hr
  rw [e]
  refine (isOpen_iUnion fun ξ => isOpen_iUnion fun t => ?_).measurableSet
  have c1 : Continuous fun g : G K n => act (rv ξ.1) (scA t.1 * g) := act_cont continuous_const (continuous_const.mul continuous_id)
  exact ((lev_open 1).preimage c1).inter (isOpen_lt (EqualRankIntegral.inf_cont.comp c1).norm continuous_const)
theorem measurable_dd [NeZero n] : Measurable (dd : G K n → ℝ) :=
  mv_meas.comp (continuous_subtype_val.comp continuous_normOneProj).measurable
theorem dd'_meas [NeZero n] : Measurable (dd' : G K n → ℝ) := measurable_dd.comp continuous_adelicInvTranspose.measurable
theorem m1_meas [NeZero n] : Measurable (CMBaseChange.m1 : G K n → ℝ) :=
  measurable_const.min (measurable_dd.min dd'_meas)
theorem m1_pos [NeZero n] (g : G K n) : 0 < CMBaseChange.m1 g := lt_min one_pos (lt_min (normalizedMinimalVector_pos g) (dd'_pos g))
theorem dd_scA_aI_mul [NeZero n] (τ : ℝ) (g : G K n) : dd (scA (aI τ) * g) = dd g := by
  show mv (pj _).1 = mv (pj _).1; rw [normOneProjection_splitCentre_mul]
theorem dd'_a [NeZero n] (τ : ℝ) (g : G K n) : dd' (scA (aI τ) * g) = dd' g := by
  show mv (pj (iT _)).1 = mv (pj (iT _)).1; rw [pj_iT_fst, pj_iT_fst, normOneProjection_splitCentre_mul]
def mF (N : ℕ) (g : G K n) : ℂ := ((CMBaseChange.m1 g ^ N : ℝ) : ℂ)
theorem measurable_mF [NeZero n] (N : ℕ) : Measurable (mF N : G K n → ℂ) :=
  Complex.measurable_ofReal.comp (m1_meas.pow_const N)
theorem norm_mF_eq_pow [NeZero n] (N : ℕ) (g : G K n) : ‖mF N g‖ = CMBaseChange.m1 g ^ N := by
  rw [mF, Complex.norm_real, Real.norm_of_nonneg (pow_pos (m1_pos g) N).le]
theorem sml_mF_of_le [NeZero n] (N : ℕ) {r : ℝ} (r0 : 0 ≤ r) (rN : r ≤ N) : IsSmallAgainstPowers (mF N : G K n → ℂ) r 1 := by
  have := sml (φ := (mF N : G K n → ℂ)) (φ' := fun _ => (1 : ℂ)) (M := 1) (B' := 1) (N := N)
    (fun g => by rw [norm_mF_eq_pow, one_mul]; rfl) (by simp) r0 rN
  simpa only [mul_one] using this
theorem fin_int [NeZero n] {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP : Set (G K n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    {M : ℕ} (M0 : 0 < M) {σ : ℝ} (hσ : 1 < σ) : ∃ N : ℕ,
    ∫⁻ g in DP, ‖mF N g * (((wt M N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (σ : ℂ))‖ₑ ∂μ < ∞ := by
  let μ₁ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D₁, -, hD₁⟩ := L2.exists_fd (Γ1 K (Fin n))
  obtain ⟨c, c0, hc⟩ := split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ (hD₁ μ₁)
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance (hD₁ μ₁)).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have pε : 0 < nd K (Fin n) * (σ - 1) / 2 := by have := sub_pos.2 hσ; positivity
  set ε := nd K (Fin n) * (σ - 1) / 2 with hε
  obtain ⟨k0, hk0⟩ := exists_nat_ge (nd K (Fin n) * σ + ε + (nd K (Fin n) + ε))
  have q : 0 < nd K (Fin n) * σ := by positivity
  have := EqualRankIntegral.unfoldL hD hc fin hP (measurable_mF k0) (fun γ g => by simp only [mF, CMBaseChange.m1, dd_ratG_mul, dd'_rat]) (s := (σ : ℂ))
    (fun τ g => by simp only [mF, CMBaseChange.m1, dd_scA_aI_mul, dd'_a]) (Φ := fun x => ((wt M k0 x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (wt_cont M k0).measurable) M0 (bd_wt M k0) (by linarith) ((exp_abs_int pε).const_mul _)
    (theta_sum_le_exp_decay M0 (bd_wt M k0) (lt_add_of_pos_right _ pε) pε (by simp; nlinarith) (by simp; nlinarith)
      (sml_mF_of_le k0 (by positivity) (by linarith)) (sml_mF_of_le k0 k0.cast_nonneg le_rfl))
  exact ⟨k0, this.trans_lt ENNReal.ofReal_lt_top⟩
theorem measurable_mul_absDet_cpow {F : G K n → ℂ} (hF : Measurable F) (s : ℂ) : Measurable fun g => F g * (ad g : ℂ) ^ s :=
  hF.mul (EqualRankIntegral.ad_cpow_cont s).measurable
theorem int_sig [NeZero n] {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP : Set (G K n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    {F : G K n → ℂ} (hF : Measurable F) {M : ℕ} (M0 : 0 < M) (hb : ∀ N : ℕ, ∃ C, ∀ g, ‖F g‖ ≤ C * CMBaseChange.m1 g ^ N * wt M N (lr g))
    {σ : ℝ} (hσ : 1 < σ) : IntegrableOn (fun g => ‖F g‖ * ad g ^ σ) DP μ := by
  obtain ⟨N, hN⟩ := fin_int hP M0 hσ
  obtain ⟨C, hC⟩ := hb N
  have m : Measurable fun g : G K n => mF N g * (((wt M N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (σ : ℂ)) :=
    (measurable_mF N).mul ((Complex.measurable_ofReal.comp (C2.wt_meas M N)).mul (EqualRankIntegral.ad_cpow_cont _).measurable)
  have i : IntegrableOn (fun g : G K n => mF N g * (((wt M N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (σ : ℂ))) DP μ :=
    ⟨m.aestronglyMeasurable, hN⟩
  refine (i.norm.const_mul C).mono' ?_ (.of_forall fun g => ?_)
  · exact (hF.norm.mul ((RankinSelbergTheory.ad_cont.measurable).pow_const σ)).aestronglyMeasurable
  · have a0 : 0 ≤ ad g ^ σ := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos g) _).le
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) a0), norm_mul, norm_mul, norm_mF_eq_pow, Complex.norm_real,
      Real.norm_of_nonneg (wt_nonneg _ _ _), EqualRankIntegral.norm_cpow_ad, Complex.ofReal_re]
    calc _ ≤ C * CMBaseChange.m1 g ^ N * wt M N (lr g) * ad g ^ σ := mul_le_mul_of_nonneg_right (hC g) a0
      _ = _ := by ring
theorem hol : CMBaseChange.Hol := fun K _ _ n μ DP F M hn hμ hP hF M0 hb => by
  have : NeZero n := ⟨hn.ne'⟩
  have nrm : ∀ (s : ℂ) g, ‖F g * (ad g : ℂ) ^ s‖ = ‖F g‖ * ad g ^ s.re := fun s g => by rw [norm_mul, EqualRankIntegral.norm_cpow_ad]
  refine ⟨fun s hs => ?_, ?_⟩
  · refine (int_sig hP hF M0 hb hs).mono' (measurable_mul_absDet_cpow hF s).aestronglyMeasurable (.of_forall fun g => (nrm s g).le)
  · refine holo_int (isOpen_lt continuous_const Complex.continuous_re) (fun g => ?_) (fun s _ => (measurable_mul_absDet_cpow hF s).aestronglyMeasurable)
      fun s₀ hs₀ => ?_
    · have a0 : ((ad g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (RankinSelbergTheory.ad_pos g).ne'
      exact (differentiableOn_id.const_cpow (.inl a0)).const_mul _
    · have h1 : (1 : ℝ) < s₀.re := hs₀
      refine ⟨fun g => ‖F g‖ * ad g ^ ((1 + s₀.re) / 2) + ‖F g‖ * ad g ^ (s₀.re + 1),
        Integrable.add (int_sig hP hF M0 hb (σ := (1 + s₀.re) / 2) (by linarith)) (int_sig hP hF M0 hb (σ := s₀.re + 1) (by linarith)), {s | (1 + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1},
        ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
          ⟨show (1 + s₀.re) / 2 < s₀.re by linarith, show s₀.re < s₀.re + 1 by linarith⟩, .of_forall fun g s hs => ?_⟩
      rw [nrm]
      have p := RankinSelbergTheory.ad_pos g
      have f0 := norm_nonneg (F g)
      have b0 : 0 ≤ ad g ^ ((1 + s₀.re) / 2) := (Real.rpow_pos_of_pos p _).le
      have c0 : 0 ≤ ad g ^ (s₀.re + 1) := (Real.rpow_pos_of_pos p _).le
      rcases le_total 1 (ad g) with h | h
      · have := Real.rpow_le_rpow_of_exponent_le h hs.2.le
        nlinarith [mul_le_mul_of_nonneg_left this f0, mul_nonneg f0 b0]
      · have := Real.rpow_le_rpow_of_exponent_ge p h hs.1.le
        nlinarith [mul_le_mul_of_nonneg_left this f0, mul_nonneg f0 c0]
end RankinSelbergTheory.KirillovKernel
theorem CMBaseChange.hol : CMBaseChange.Hol := RankinSelbergTheory.KirillovKernel.hol
