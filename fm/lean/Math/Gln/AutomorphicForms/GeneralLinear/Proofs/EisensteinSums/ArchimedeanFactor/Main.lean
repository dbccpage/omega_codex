import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.ValueAtIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni su continuous_superdiagonalEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem continuous_section_integrand₂ (hc : St_cmp) (hψ : AdditiveCharacterProperties₂ k) (hC : BigCellSectionContinuous) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (hS : SecD S M b W W') :
    Continuous fun q : ℂ × (GL (Fin (i + l)) (EE k) × (Blk (i + l) l → Ad k)) => UnfoldedWhittakerIntegrand c S M b W W' q.1 (jE q.2.1) q.2.2 := by
  unfold UnfoldedWhittakerIntegrand
  refine ((hC k i l S M b W W' hS).comp (continuous_fst.prodMk ((continuous_const.mul (cont_uni.comp (continuous_snd.comp continuous_snd))).mul ((hc k _).cont.2.1.comp (continuous_fst.comp continuous_snd))))).mul ?_
  exact continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_superdiagonalEntry.comp (continuous_snd.comp continuous_snd))))
theorem norm_section_integrand (hψ : AdditiveCharacterProperties₂ k) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (g : G k (i + l)) (X : Blk (i + l) l → Ad k) :
    ‖UnfoldedWhittakerIntegrand c S M b W W' z g X‖ = ‖sec S M b W W' z (wb i l * uni X * g)‖ := by
  unfold UnfoldedWhittakerIntegrand; rw [norm_mul, RCLike.norm_conj, hψ.nrm, mul_one]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionContinuous → St_wf := by
  intro hb hbox hc hl hp _ ha hm _ hF hC k _ _ _ i l c S M b W W' hE hW hW'
  have hψ := ps_of hp k
  have hS := hE.toSecD
  have A := ha k (Blk (i + l) l)
  haveI := A.haar
  obtain ⟨ε₀, R₁, e0, e1, r1, hsup⟩ := supp hc hF S M b W W' hS
  refine ⟨ε₀, ?_⟩
  obtain ⟨KK, hKK⟩ : ∃ KK : Set (Blk (i + l) l → Ad k), KK = Set.univ.pi fun _ => box (k := k) R₁ := ⟨_, rfl⟩
  have cK : IsCompact KK := by rw [hKK]; exact isCompact_univ_pi fun _ => hbox k R₁
  have clV : IsClopen (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) := isClopen_VV_of_modulus hb S M hS.md
  have cA : IsCompact (AdelicBlockBox S M ∩ KK) := cK.inter_left clV.isClosed
  have mA : MeasurableSet (AdelicBlockBox S M ∩ KK) := cA.measurableSet
  haveI : IsFiniteMeasure ((muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK)) := ⟨by rw [Measure.restrict_apply_univ]; exact cA.measure_lt_top⟩
  have cf := continuous_section_integrand₂ hc hψ hC c S M b W W' hS
  have inK : ∀ (t : GL (Fin (i + l)) (EE k)) (z : ℂ) (X : Blk (i + l) l → Ad k), ‖t.val - 1‖ ≤ ε₀ → X ∈ AdelicBlockBox S M → UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ≠ 0 → X ∈ KK := by
    intro t z X ht hX hne
    have h1 : sec S M b W W' z (wb i l * uni X * jE t) ≠ 0 := fun h0 => hne (by unfold UnfoldedWhittakerIntegrand; rw [h0, zero_mul])
    rw [hKK]
    intro p _
    refine ⟨hsup t X z ht h1 p, fun v => (hX p v).trans ?_⟩
    split_ifs
    · exact hS.md.2.1 v
    · exact le_rfl
  have wI : ∀ (t : GL (Fin (i + l)) (EE k)) (z : ℂ), ‖t.val - 1‖ ≤ ε₀ → wF c S M b W W' z t = ∫ X, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK) := by
    intro t z ht
    unfold wF
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero clV.isClosed.measurableSet Set.inter_subset_left fun X hX => ?_
    by_contra hne
    exact hX.2 ⟨hX.1, inK t z X ht hX.1 hne⟩
  have cB := ball_cpt (k := k) (n := i + l) ε₀ e1
  have bnd : ∀ R : ℝ, ∃ B : ℝ, ∀ (z : ℂ) (t : GL (Fin (i + l)) (EE k)) (X : Blk (i + l) l → Ad k), |z.re| ≤ R → ‖t.val - 1‖ ≤ ε₀ → X ∈ KK → ‖UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X‖ ≤ B := by
    intro R
    obtain ⟨B₁, h1⟩ := (cB.prod cK).exists_bound_of_continuousOn (f := fun q : GL (Fin (i + l)) (EE k) × (Blk (i + l) l → Ad k) => UnfoldedWhittakerIntegrand c S M b W W' (R : ℂ) (jE q.1) q.2)
      (cf.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨B₂, h2⟩ := (cB.prod cK).exists_bound_of_continuousOn (f := fun q : GL (Fin (i + l)) (EE k) × (Blk (i + l) l → Ad k) => UnfoldedWhittakerIntegrand c S M b W W' (-R : ℂ) (jE q.1) q.2)
      (cf.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨B₁ + B₂, fun z t X hz ht hX => ?_⟩
    have q1 := h1 (t, X) ⟨ht, hX⟩
    have q2 := h2 (t, X) ⟨ht, hX⟩
    simp only [norm_section_integrand hψ] at q1 q2
    rw [norm_section_integrand hψ]
    exact (sec_mod S M b W W' _ R z hz).trans (add_le_add q1 q2)
  have aeK : ∀ P : (Blk (i + l) l → Ad k) → Prop, (∀ X ∈ KK, P X) → ∀ᵐ X ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK), P X := fun P h =>
    (ae_restrict_iff' mA).2 (Eventually.of_forall fun X hX => h X hX.2)
  refine ⟨e0, fun t ht => ?_, fun R => ?_, fun z => ?_, ?_⟩
  · have e : (fun z => wF c S M b W W' z t) = fun z => ∫ X, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK) := funext fun z => wI t z ht
    rw [e]
    intro z₀
    obtain ⟨B, hB⟩ := bnd (|z₀.re| + 1)
    have hU : IsOpen {z : ℂ | |z.re| < |z₀.re| + 1} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    have := GeneralLinearForms.Proofs₂.HolomorphicFourierStep.hol_int ((muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK)) _ hU (fun z X => UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X) B
      (fun z _ => (cf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (aeK _ fun X hX z hz => hB z t X (le_of_lt hz) ht hX)
      (fun X => by unfold UnfoldedWhittakerIntegrand; exact ((sec_diff S M b W W' _).mul_const _).differentiableOn)
    exact (this z₀ (by simp)).differentiableAt (hU.mem_nhds (by simp))
  · obtain ⟨B, hB⟩ := bnd R
    refine ⟨B * ((muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK)).real Set.univ, fun z t hz ht => ?_⟩
    rw [wI t z ht]
    exact norm_integral_le_of_norm_le_const (aeK _ fun X hX => hB z t X hz ht hX)
  · obtain ⟨B, hB⟩ := bnd |z.re|
    haveI : FirstCountableTopology (GL (Fin (i + l)) (EE k)) := (Units.isOpenEmbedding_val (R := Matrix (Fin (i + l)) (Fin (i + l)) (EE k))).isInducing.firstCountableTopology
    have : ContinuousOn (fun t : GL (Fin (i + l)) (EE k) => ∫ X, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK)) {t | ‖t.val - 1‖ ≤ ε₀} := by
      refine continuousOn_of_dominated (bound := fun _ => B) (fun t _ => (cf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (fun t ht => aeK _ fun X hX => hB z t X le_rfl ht hX) (integrable_const _) (Eventually.of_forall fun X => (cf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn)
    exact this.congr fun t ht => wI t z ht
  · have t1 : ‖((1 : GL (Fin (i + l)) (EE k))).val - 1‖ ≤ ε₀ := by simp [e0.le]
    have w0 : W 1 * W' 1 ≠ 0 := mul_ne_zero hW hW'
    obtain ⟨Q, hQ⟩ : ∃ Q : (Blk (i + l) l → Ad k) → ℂ, ∀ X, Q X = UnfoldedWhittakerIntegrand c S M b W W' 0 (jE 1) X / (W 1 * W' 1) := ⟨_, fun _ => rfl⟩
    have cQ : Continuous Q := by
      have : Q = fun X => UnfoldedWhittakerIntegrand c S M b W W' 0 (jE 1) X / (W 1 * W' 1) := funext hQ
      rw [this]; exact (cf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).div_const _
    have vQ : ∀ X ∈ AdelicBlockBox S M, Q X = b (pinf ∘ X) * conj (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni (pinf ∘ X) : GL (Fin (i + l)) (EE k))))) := by
      intro X hX
      rw [hQ, at_one hb hc hl hψ hm hF c S M b W W' hE X hX, mul_div_cancel_left₀ _ w0]
    have nQ : ∀ X ∈ AdelicBlockBox S M, 0 ≤ (Q X).re := by
      intro X hX
      rw [vQ X hX, Complex.re_ofReal_mul, Complex.conj_re]
      by_cases h0 : b (pinf ∘ X) = 0
      · rw [h0, zero_mul]
      · exact mul_nonneg (hS.pos _) (hE.sm _ h0).le
    have iQ : Integrable Q ((muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK)) := cQ.continuousOn.integrableOn_compact cA
    have z0 : (0 : Blk (i + l) l → Ad k) ∈ AdelicBlockBox S M := fun p v => by
      simp only [Pi.zero_apply, map_zero, norm_zero]; split_ifs <;> positivity
    have q0 : Q 0 = 1 := by
      rw [vQ 0 z0]
      have : pinf ∘ (0 : Blk (i + l) l → Ad k) = 0 := by funext p; simp
      rw [this, hE.b0, unipotentBlock_zero, GeneralLinearForms.Proofs₂.ReductionUnipotentMatrices.sup_one, map_zero, mul_zero, hψ.zero]; simp
    have pos : 0 < ∫ X, (Q X).re ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK) := by
      rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' mA).2 (Eventually.of_forall fun X hX => nQ X hX.1)) iQ.re]
      have oO : IsOpen ({X | 0 < (Q X).re} ∩ AdelicBlockBox S M) := (isOpen_lt continuous_const (Complex.continuous_re.comp cQ)).inter clV.isOpen
      have sO : {X | 0 < (Q X).re} ∩ AdelicBlockBox S M ⊆ Function.support (fun X => (Q X).re) ∩ (AdelicBlockBox S M ∩ KK) := by
        intro X hX
        refine ⟨ne_of_gt hX.1, hX.2, inK 1 0 X t1 hX.2 fun h0 => ?_⟩
        have : Q X = 0 := by rw [hQ, h0, zero_div]
        have h2 : 0 < (Q X).re := hX.1
        rw [this] at h2; simp at h2
      rw [Measure.restrict_apply' mA]
      exact lt_of_lt_of_le (oO.measure_pos _ ⟨0, by simp [q0], z0⟩) (measure_mono sO)
    intro h0
    rw [wI 1 0 t1] at h0
    have e2 : ∫ X, Q X ∂(muP k (Blk (i + l) l)).restrict (AdelicBlockBox S M ∩ KK) = 0 := by
      have : Q = fun X => UnfoldedWhittakerIntegrand c S M b W W' 0 (jE 1) X / (W 1 * W' 1) := funext hQ
      rw [this, integral_div, h0, zero_div]
    have e3 := Complex.reCLM.integral_comp_comm iQ
    rw [e2] at e3
    simp only [Complex.reCLM_apply, Complex.zero_re] at e3
    rw [e3] at pos
    exact lt_irrefl _ pos

end GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
