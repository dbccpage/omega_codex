import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CompactSupportEntire

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (haar)
open GeneralLinearForms.Proofs₂.GammaFactorGrowth (bump)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι]

theorem cpt_neg (β : Mx n 𝕜 → ℂ) (h : Cpt β) : Cpt fun x => β (-x) := by
  refine ⟨h.1.comp continuous_neg, h.2.1.comp_homeomorph (Homeomorph.neg _), ?_⟩
  have e : tsupport (fun x => β (-x)) = (Homeomorph.neg (Mx n 𝕜)) ⁻¹' tsupport β := tsupport_comp_eq_preimage β (Homeomorph.neg _)
  rw [e]
  intro x hx
  have h1 : IsUnit (of (-x)) := h.2.2 hx
  have h2 : of (-x) = -(of x) := rfl
  rw [h2] at h1
  exact (IsUnit.neg_iff _).1 h1

def vv (y : GL (Fin n) 𝕜) : Mx n 𝕜 := y.val
def e1 : Mx n 𝕜 := vv 1

theorem e1_unit : IsUnit (of (e1 : Mx n 𝕜)) := (1 : GL (Fin n) 𝕜).isUnit

theorem MM_empty_e1 (m : (ι → GL (Fin n) 𝕜) → ℂ) : MM m ∅ (fun _ : ι => (e1 : Mx n 𝕜)) = m 1 := by
  rw [MM, if_pos fun _ => e1_unit]
  congr 1
  funext i
  simp only [Finset.notMem_empty, if_false]
  rw [matrix_unit_eq_unit _ e1_unit]
  ext1; rfl

theorem ll_e1_eq_zero : ll (fun _ : ι => (e1 : Mx n 𝕜)) = 0 := by
  have : (of (e1 : Mx n 𝕜)).det = 1 := Matrix.det_one
  simp [ll, this, md]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem part2 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (h1 : m 1 ≠ 0) (s₀ : ℂ) :
    ∃ Ψ : ι → 𝓢(Mx n 𝕜, ℂ), (∀ i, Cpt (Ψ i)) ∧ (∀ i, Cpt fun x => Ψ i (-x)) ∧ ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s₀ ≠ 0 := by
  set z : ℂ := s₀ - ((n : ℂ) + 1) / 2 with hz
  set h : (ι → Mx n 𝕜) → ℂ := fun X => MM m ∅ X * exp (z * ll X) with hh
  set o : ι → Mx n 𝕜 := fun _ => e1 with ho
  have hoU : o ∈ (InvertibleMatrixTuples : Set (ι → Mx n 𝕜)) := fun _ => e1_unit
  have hho : h o = m 1 := by simp [hh, ho, MM_empty_e1, ll_e1_eq_zero]
  have hcon : ContinuousAt h o := by
    have : ContinuousOn h InvertibleMatrixTuples := (continuousOn_MM_empty m hm).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn continuousOn_ll)))
    exact this.continuousAt (isOpen_invertibleMatrixTuples.mem_nhds hoU)
  have hnb : {X | 1 / 2 < (h X / h o).re} ∈ 𝓝 o := by
    have hc2 : ContinuousAt (fun X => (h X / h o).re) o := Complex.continuous_re.continuousAt.comp (hcon.div_const _)
    refine hc2.preimage_mem_nhds (Ioi_mem_nhds ?_)
    rw [div_self (by rw [hho]; exact h1)]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnb
  have hval : Continuous (vv : GL (Fin n) 𝕜 → Mx n 𝕜) := by
    have : Continuous fun y : GL (Fin n) 𝕜 => (y.val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
    exact this
  set V : GL (Fin n) 𝕜 → ℂ := fun y => ((1 - dist (vv y) e1 / δ : ℝ) : ℂ) with hV
  have hVc : Continuous V := Complex.continuous_ofReal.comp (continuous_const.sub ((hval.dist continuous_const).div_const δ))
  have hV1 : V 1 = 1 := by
    have : dist (vv (1 : GL (Fin n) 𝕜)) e1 = 0 := dist_self _
    simp [hV, this]
  obtain ⟨β₀, hs, hc, h0, hI, hu, hVb⟩ := bump μ V hVc (by rw [hV1]; exact one_ne_zero)
  have hcs : HasCompactSupport fun X => (β₀ X : ℂ) := hc.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have hsm : ContDiff ℝ ∞ fun X => (β₀ X : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have hts : tsupport (fun X => (β₀ X : ℂ)) ⊆ tsupport β₀ := closure_mono fun X hX h => hX (by simp [h])
  have hcp : Cpt (fun X => (β₀ X : ℂ)) := ⟨hsm.continuous, hcs, hts.trans hu⟩
  refine ⟨fun _ => hcs.toSchwartzMap hsm, fun _ => hcp, fun _ => cpt_neg _ hcp, ?_⟩
  have hnear : ∀ X : ι → Mx n 𝕜, (∏ i, β₀ (X i)) ≠ 0 → 1 / 2 < (h X / h o).re := by
    intro X hX
    refine hball (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 fun i => ?_))
    have hi : β₀ (X i) ≠ 0 := fun h0 => hX (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hXu : IsUnit (of (X i)) := hu (subset_tsupport _ hi)
    have := (hVb hXu.unit hi).1
    rw [hV1, div_one] at this
    have e : (V hXu.unit).re = 1 - dist (X i) e1 / δ := Complex.ofReal_re _
    rw [e] at this
    have h3 : dist (X i) e1 / δ ≤ 1 / 2 := by linarith
    have h4 := (div_le_iff₀ hδ).1 h3
    show dist (X i) e1 < δ
    linarith
  have := haar (n := n) μ
  have hβi : Integrable β₀ (muM μ n n) := hs.continuous.integrable_of_hasCompactSupport hc
  have hPi : Integrable (fun X : ι → Mx n 𝕜 => ∏ i, β₀ (X i)) (Measure.pi fun _ : ι => muM μ n n) := Integrable.fintype_prod fun _ => hβi
  have hPpos : 0 < ∫ X : ι → Mx n 𝕜, ∏ i, β₀ (X i) ∂(Measure.pi fun _ : ι => muM μ n n) := by
    rw [integral_fintype_prod_eq_prod (fun _ : ι => β₀)]
    exact Finset.prod_pos fun _ _ => hI
  have hint := F_int μ (fun _ : ι => fun X => (β₀ X : ℂ)) (fun _ => hcp) m hm z
  have eZ : ArchimedeanZetaIntegral₃ μ (fun _ : ι => ⇑(hcs.toSchwartzMap hsm)) m s₀ = ∫ X : ι → Mx n 𝕜, (∏ i, (β₀ (X i) : ℂ)) * MM m ∅ X * exp (z * ll X) ∂(Measure.pi fun _ : ι => muM μ n n) := by
    unfold ArchimedeanZetaIntegral₃
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [zeta_integrand_eq_prod_mul_exp]
    rfl
  rw [eZ]
  intro hzero
  have h2 : ∫ X : ι → Mx n 𝕜, ((∏ i, (β₀ (X i) : ℂ)) * MM m ∅ X * exp (z * ll X) / h o).re ∂(Measure.pi fun _ : ι => muM μ n n) = 0 := by
    have t : ∫ X : ι → Mx n 𝕜, (∏ i, (β₀ (X i) : ℂ)) * MM m ∅ X * exp (z * ll X) / h o ∂(Measure.pi fun _ : ι => muM μ n n) = 0 := by
      rw [integral_div, hzero, zero_div]
    have h3 := integral_re (𝕜 := ℂ) (hint.div_const (h o))
    rw [t] at h3
    simpa using h3
  have h4 : ∫ X : ι → Mx n 𝕜, (∏ i, β₀ (X i)) / 2 ∂(Measure.pi fun _ : ι => muM μ n n) ≤
      ∫ X : ι → Mx n 𝕜, ((∏ i, (β₀ (X i) : ℂ)) * MM m ∅ X * exp (z * ll X) / h o).re ∂(Measure.pi fun _ : ι => muM μ n n) := by
    refine integral_mono (hPi.div_const 2) (hint.div_const (h o)).re fun X => ?_
    have e : (∏ i, (β₀ (X i) : ℂ)) * MM m ∅ X * exp (z * ll X) / h o = ((∏ i, β₀ (X i) : ℝ) : ℂ) * (h X / h o) := by
      simp only [hh]; push_cast; ring
    simp only
    rw [e, Complex.re_ofReal_mul]
    by_cases hX : (∏ i, β₀ (X i)) = 0
    · simp [hX]
    · have a1 := hnear X hX
      have a2 : 0 ≤ ∏ i, β₀ (X i) := Finset.prod_nonneg fun i _ => h0 _
      nlinarith
  rw [h2, integral_div] at h4
  linarith

end GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport
