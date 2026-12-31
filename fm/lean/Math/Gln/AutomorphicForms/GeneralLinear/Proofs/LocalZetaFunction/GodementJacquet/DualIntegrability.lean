import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TestFunctionTransform

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.GodementJacquetMeasurability

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem PsW_mem_TsF (hik : CongruenceIndicatorIsTestFunction) (v : Pl k) (S T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n)
    (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (hS : ∀ u ∈ S, ‖pv u M.val‖ < 1) :
    ∀ u ∈ S ∪ T, PsW v T M N χ Ψ u ∈ TsF (u.adicCompletion k) n := by
  intro u hu
  by_cases h : u = v
  · subst h; rw [localTestFamily_self]; exact hΨ
  · rw [localTestFunction_of_ne _ _ _ _ _ _ h]
    by_cases h2 : u ∈ T
    · rw [if_pos h2]; exact hT u h2
    · rw [if_neg h2]
      haveI := hμ u
      exact (hik k u n (μ u) _ (M.isUnit.map (pv u)).ne_zero (hS u ((Finset.mem_union.1 hu).resolve_right h2))).1

theorem isLocallyConstant_localTestFunction₂ (hik : CongruenceIndicatorIsTestFunction) (v : Pl k) (S T : Finset (Pl k)) (M N : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (hμ : ∀ u, (μ u).IsAddHaarMeasure) (hΨ : IsLocallyConstant Ψ)
    (hT : ∀ l ∈ T, (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n) (hS : ∀ u ∈ S, ‖pv u M.val‖ < 1) :
    ∀ u ∈ S ∪ T, IsLocallyConstant (PsW v T M N χ Ψ u) := by
  intro u hu
  by_cases h : u = v
  · subst h; rw [localTestFamily_self]; exact hΨ
  · rw [localTestFunction_of_ne _ _ _ _ _ _ h]
    by_cases h2 : u ∈ T
    · rw [if_pos h2]; exact (hT u h2).1
    · rw [if_neg h2]
      haveI := hμ u
      exact (hik k u n (μ u) _ (M.isUnit.map (pv u)).ne_zero (hS u ((Finset.mem_union.1 hu).resolve_right h2))).1.1

theorem PsL_ball_eq_PsR (v : Pl k) (R : ℝ) : TruncatedTraceCharacter (fun x : v.adicCompletion k => psi (ev v x)) {x : Mx n (v.adicCompletion k) | ‖x‖ ≤ R} = TruncatedTraceCharacter₂ v n R := rfl

theorem bump_decay₂ (ε : ℝ) (b : (Fin (n * n) → EE k) → ℝ) (hb : MatrixZetaIntegrals.Bump (k := k) (n := n) ε b) (N : ℕ) : ∃ C, ∀ u, ‖(b u : ℂ)‖ * (1 + ‖u‖) ^ N ≤ C := by
  have hc : Continuous fun u : Fin (n * n) → EE k => ‖(b u : ℂ)‖ * (1 + ‖u‖) ^ N :=
    ((Complex.continuous_ofReal.comp hb.1.continuous).norm).mul ((continuous_const.add continuous_norm).pow N)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (MatrixZetaIntegrals.vec 1 : Fin (n * n) → EE k) ε).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun u => ?_⟩
  by_cases h : b u = 0
  · rw [h]; simp
  · have := hC u (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hb.2.2 u).2 h)
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)

theorem intg [AdeleTopologyProperties k] (hintg : AuxiliaryIntegralProperty) (hsbM : SchwartzBruhatProductMajorant) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ)
    (hΨ : ∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) (hb : ∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C) (hc : Continuous (AdelicProductTestFunction P Ψ b)) (σ : ℝ)
    (hσ : (n : ℝ) * n + 1 < σ) : Integrable (fun y : G k n => AdelicProductTestFunction P Ψ b (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar := by
  obtain ⟨N, hN⟩ := hintg k n σ hσ
  obtain ⟨C, c, hbd⟩ := hsbM k n P Ψ b hΨ hb N
  exact hN C c _ (hc.comp contVec).measurable fun y => hbd _

theorem gz_inv_mul_eq (N : ℕ) (c d : (Ad k)ˣ) (hd : pinf d.val = 1) (a : Ad k) : gz N c ((d⁻¹).val * a) = gz N (c * d⁻¹) a := by
  have hd' : pinf (d⁻¹).val = 1 := by
    have : pinf (d⁻¹).val * pinf d.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rwa [hd, mul_one] at this
  unfold gz
  rw [map_mul, hd', one_mul, Units.val_mul, mul_assoc]

theorem integrable_schwartzBruhat_transpose [AdeleTopologyProperties k] (hintg : AuxiliaryIntegralProperty) (hsbM : SchwartzBruhatProductMajorant) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ)
    (hΨ : ∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) (hb : ∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C) (hc : Continuous (AdelicProductTestFunction P Ψ b)) (σ : ℝ)
    (hσ : (n : ℝ) * n + 1 < σ) (d : (Ad k)ˣ) (hd : pinf d.val = 1) :
    Integrable (fun y : G k n => AdelicProductTestFunction P Ψ b (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * exp (σ * lnd y)) Measure.haar := by
  obtain ⟨N, hN⟩ := hintg k n σ hσ
  obtain ⟨C, c, hbd⟩ := hsbM k n P Ψ b hΨ hb N
  refine hN C (c * d⁻¹) _ (hc.comp (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp contVecT))).measurable fun y => ?_
  rw [← prodVecT]
  simp only [← gz_inv_mul_eq N c d hd]
  exact hbd _
