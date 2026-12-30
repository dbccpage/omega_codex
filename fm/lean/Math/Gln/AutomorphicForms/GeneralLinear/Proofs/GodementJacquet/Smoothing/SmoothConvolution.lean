import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.InducedFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.ConvolutionIntegrands
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U uv vl mulL mulL_apply mem_U)
open GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral (iv contDiffOn_inverse_entry₂)
open GeneralLinearForms.GodementJacquet.SmoothingBound (Good kc cf dl k0 kw good_k0 good_iteratedKernelDerivative wd_kc_eq_kc_kw smo_kc_of_good measurable_kc_cf cov int_ind ex0_uv_val det_inv_abs)
open GeneralLinearForms.GodementJacquet.PolynomialVectorDensity (uf continuousAt_unitFun extendByZero_mul_eq_unitFun_mul)

variable {n : ℕ}

theorem box_cpt (C : ℝ) : IsCompact {M : Matrix (Fin n) (Fin n) ℝ | ∀ a b, ‖M a b‖ ≤ C} := by
  have h : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℝ) C) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have e : {M : Matrix (Fin n) (Fin n) ℝ | ∀ a b, ‖M a b‖ ≤ C} =
      (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℝ) C : Set (Fin n → Fin n → ℝ)) := by
    ext M
    constructor
    · intro h a _ b _
      exact mem_closedBall_zero_iff.2 (h a b)
    · intro h a b
      exact mem_closedBall_zero_iff.1 (h a trivial b trivial)
  rw [e]; exact h

theorem isCompact_setOf_bn (C : ℝ) : IsCompact {g : GL (Fin n) ℝ | HasEntriesBoundedBy C g} := by
  have hS := box_cpt (n := n) C
  have hT := (MulOpposite.opHomeomorph.isCompact_image).2 hS
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hS.prod hT)
  convert this using 1
  ext g
  constructor
  · intro h
    exact ⟨fun a b => (h a b).1, ⟨g.inv, fun a b => (h a b).2, rfl⟩⟩
  · rintro ⟨h1, ⟨M, hM, hM'⟩⟩ a b
    have e : M = g.inv := MulOpposite.op_injective hM'
    exact ⟨h1 a b, e ▸ hM a b⟩

theorem cont_joint {P : Type} [TopologicalSpace P] (Ψ : P → GL (Fin n) ℝ → ℂ) (hΨ : Continuous fun q : P × GL (Fin n) ℝ => Ψ q.1 q.2)
    {κ : Mx n ℝ → ℂ} (hκ : Cpt κ) : Continuous fun q : P × Mx n ℝ => ex0 (Ψ q.1) q.2 * κ q.2 := by
  have e : (fun q : P × Mx n ℝ => ex0 (Ψ q.1) q.2 * κ q.2) = fun q => (κ ∘ Prod.snd) q • Ψ q.1 (uf q.2) := by
    funext q; rw [extendByZero_mul_eq_unitFun_mul _ _ hκ, smul_eq_mul, mul_comm]; rfl
  rw [e]
  refine GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness.continuous_smul_of_tsupport_subset (hκ.1.comp continuous_snd) (U := Prod.snd ⁻¹' {y : Mx n ℝ | IsUnit (of y)})
    (GeneralLinearForms.Proofs₂.L_j35.unit_open.preimage continuous_snd)
    ((tsupport_comp_subset_preimage κ continuous_snd).trans (Set.preimage_mono hκ.2.2)) ?_
  intro q hq
  have h1 : ContinuousAt (fun q : P × Mx n ℝ => (q.1, uf q.2)) q :=
    continuousAt_fst.prodMk ((continuousAt_unitFun q.2 hq).comp continuousAt_snd)
  exact (hΨ.continuousAt.comp h1).continuousWithinAt

theorem bd {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) {κ : V n → ℂ} (hκ : Cpt κ) (C : ℝ) : ∃ M R : ℝ,
    ∀ x h, HasEntriesBoundedBy C h → ‖kc (cf f x) κ x h‖ ≤ M * Set.indicator (Metric.closedBall (0 : V n) R) (fun _ => (1 : ℝ)) x := by
  have hsub : tsupport κ ⊆ U n := fun y hy => ((Matrix.isUnit_iff_isUnit_det _).1 (hκ.2.2 hy)).ne_zero
  obtain ⟨R1, hR1⟩ := hκ.2.1.exists_bound_of_continuousOn (f := fun y : V n => y) continuous_id.continuousOn
  obtain ⟨R2, hR2⟩ := hκ.2.1.exists_bound_of_continuousOn (f := fun y : V n => (fun a b => iv y a b : V n))
    (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ((contDiffOn_inverse_entry₂ a b).continuousOn).mono hsub)
  obtain ⟨Mκ, hMκ⟩ := hκ.1.bounded_above_of_compact_support hκ.2.1
  set C1 : ℝ := max C 0 with hC1
  set R : ℝ := max (max R1 R2) 0 with hR
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hR0 : 0 ≤ R := le_max_right _ _
  set C' : ℝ := n * (C1 * R) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  obtain ⟨K, hK⟩ := (isCompact_setOf_bn (n := n) C').exists_bound_of_continuousOn hf.continuousOn
  set D : ℝ := n.factorial * C' ^ n with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max K 0 * D ^ n * max Mκ 0, C', fun x h hh => ?_⟩
  by_cases h0 : κ (uv (h.inv * of x)) = 0
  · rw [kc, h0, mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hy : uv (h.inv * of x) ∈ tsupport κ := subset_tsupport _ h0
  have hyU : IsUnit (h.inv * of x) := hκ.2.2 hy
  obtain ⟨Y, hY⟩ := hyU
  have hx : x = uv (h * Y).val := by
    show x = uv (h.val * Y.val)
    rw [hY, ← Matrix.mul_assoc, h.val_inv, Matrix.one_mul]; rfl
  have hYv : ∀ a b, ‖Y.val a b‖ ≤ R := fun a b => by
    rw [hY]
    exact ((GeneralLinearForms.GodementJacquet.ZetaIntegrability.ent_le (uv (h.inv * of x)) a b).trans (hR1 _ hy)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hYi : ∀ a b, ‖Y.inv a b‖ ≤ R := fun a b => by
    have e : Y.inv a b = iv (uv (h.inv * of x)) a b := by
      have := congrFun (congrFun (Matrix.coe_units_inv Y) a) b
      rw [hY] at this; exact this
    rw [e]
    exact ((GeneralLinearForms.GodementJacquet.ZetaIntegrability.ent_le (fun a b => iv (uv (h.inv * of x)) a b) a b).trans (hR2 _ hy)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hBn : HasEntriesBoundedBy C' (h * Y) := fun a b => by
    constructor
    · rw [Units.val_mul]
      exact GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ C1 R hC10 (fun a b => ((hh a b).1).trans (le_max_left _ _)) hYv a b
    · show ‖((h * Y)⁻¹).val a b‖ ≤ C'
      rw [_root_.mul_inv_rev, Units.val_mul]
      exact (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.norm_mul_apply_le_of_norm_apply_le _ _ R C1 hR0 hYi (fun a b => ((hh a b).2).trans (le_max_left _ _)) a b).trans
        (le_of_eq (by rw [hC']; ring))
  have e1 : cf f x = f (h * Y) * dl (h * Y) := by rw [GeneralLinearForms.GodementJacquet.SmoothingBound.cf, hx, ex0_uv_val]
  have b1 : ‖f (h * Y)‖ ≤ max K 0 := (hK _ hBn).trans (le_max_left _ _)
  have b2 : ‖dl (h * Y)‖ ≤ D ^ n := by
    rw [GeneralLinearForms.GodementJacquet.SmoothingBound.dl, Complex.norm_real, det_inv_abs, Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (GeneralLinearForms.GodementJacquet.ZetaIntegrability.det_bd fun a b => (hBn a b).2) n
  have b3 : x ∈ Metric.closedBall (0 : V n) C' := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hC'0).2 fun a => (pi_norm_le_iff_of_nonneg hC'0).2 fun b => ?_
    rw [hx]; exact (hBn a b).1
  rw [Set.indicator_of_mem b3, mul_one, kc, e1, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) ((hMκ _).trans (le_max_left _ _)) (norm_nonneg _)
    (by positivity)

theorem smooth_convolution_compact_support (hdui : DifferentiationUnderIntegralGL) (hl : ∀ g : GL (Fin n) ℝ, (muM (volume : Measure ℝ) n n).map (fun x => of.symm (g.val * of x)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM volume n n) {β : V n → ℂ} (hβ : Cpt β) (hβs : ContDiff ℝ ∞ β)
    {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) :
    IsSmoothOnRealGroup (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) ∧
    ∀ w h, wd w (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) h =
      ∫ x, kc (cf f x) (kw w (k0 β)) x h ∂muM volume n n := by
  have hG := good_k0 hβ hβs
  have e1 : (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) =
      fun h => ∫ x, kc (cf f x) (k0 β) x h ∂muM (volume : Measure ℝ) n n := funext fun h => cov hl hβ hβs hf h
  have key := hdui n (V n) (muM (volume : Measure ℝ) n n) (fun x => kc (cf f x) (k0 β) x) (fun x => smo_kc_of_good _ hG x)
    (fun w g => by
      simp only [wd_kc_eq_kc_kw _ hG]
      exact (measurable_kc_cf hf (good_iteratedKernelDerivative hG w).cpt.1 g).aestronglyMeasurable)
    (fun w C => by
      obtain ⟨M', R', hb⟩ := bd hf (good_iteratedKernelDerivative hG w).cpt C
      refine ⟨_, int_ind M' R', fun x g hg => ?_⟩
      rw [wd_kc_eq_kc_kw _ hG]
      exact hb x g hg)
  rw [e1]
  refine ⟨key.1, fun w h => ?_⟩
  rw [key.2 w h]
  simp only [wd_kc_eq_kc_kw _ hG]

end GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
