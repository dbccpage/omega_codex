import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.FourierTransform.ExplicitFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_psi → AdelicAnalysis.ArchimedeanFourierTransform → AdelicAnalysis.CongruenceIndicatorFourierTransform → BumpFourierTransformFormula := by
  intro hbas hbox hpsi hftE hft k _ _ _ n ε b hB
  have hb := hbas k
  have hψ := hpsi k
  obtain ⟨c, hc0, hc⟩ := hft k (n * n)
  obtain ⟨c', hc'⟩ := hftE k (n * n)
  have bcont : Continuous b := hB.1.continuous
  have bsupp : HasCompactSupport b := by
    refine HasCompactSupport.intro (isCompact_closedBall (GeneralLinearForms.MatrixZetaIntegrals.vec 1) ε) (fun x hx => ?_)
    by_contra h
    exact hx (mem_closedBall_iff_norm.mpr ((hB.2.2 x).2 h))
  have bCc : ContDiff ℝ ∞ (fun x => (b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hB.1
  have bCs : HasCompactSupport (fun x => (b x : ℂ)) := bsupp.comp_left Complex.ofReal_zero
  obtain ⟨hv'c, hv'd, -⟩ := hc' ℂ (fun x => (b x : ℂ)) bCc bCs
    (fun u => ∫ x, conj (ee (x ⬝ᵥ u)) • (b x : ℂ)) (fun u => rfl)
  refine ⟨fun u => (c : ℂ) * ∫ x, conj (ee (x ⬝ᵥ u)) • (b x : ℂ), continuous_const.mul hv'c, ?_, ?_⟩
  · intro P
    obtain ⟨C1, hC1⟩ := hv'd P
    obtain ⟨C2, hC2⟩ := (bcont.mul ((continuous_const.add continuous_norm).pow P)).bounded_above_of_compact_support
      (bsupp.mul_right (f' := fun x => (1 + ‖x‖) ^ P))
    refine ⟨max (|c| * C1) C2, fun u => ⟨?_, ?_⟩⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (hC1 u) (abs_nonneg c))
    · exact le_max_of_le_right ((Real.le_norm_self _).trans (hC2 u))
  · intro D N a hD hN
    have hInvariantUnderN : pinf (N⁻¹).val = 1 := infComponent_inv_eq_one N hN.1
    have hSc : IsClopen {x : Fin (n * n) → Ad k | ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - GeneralLinearForms.MatrixZetaIntegrals.vec 1 i))} := by
      rw [Set.ofPred_forall]
      exact isClopen_iInter_of_finite (fun i => hb.opn.preimage
        (continuous_const.mul ((continuous_apply i).sub continuous_const)))
    have hfr := isClopen_iff_frontier_eq_empty.mp hSc
    have hpc : Continuous (fun x : Fin (n * n) → Ad k => pinf ∘ x) :=
      continuous_pi (fun i => hb.cont.1.comp (continuous_apply i))
    have hdc : Continuous (fun x : Fin (n * n) → Ad k => (x - GeneralLinearForms.MatrixZetaIntegrals.vec 1) ⬝ᵥ GeneralLinearForms.MatrixZetaIntegrals.vec 1) := by
      simp only [dotProduct]
      exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).mul continuous_const)
    have gcont := (Complex.continuous_ofReal.comp (bcont.comp hpc)).mul
      (Complex.continuous_conj.comp (hψ.2.2.1.comp ((continuous_const (y := fn a.val)).mul hdc)))
    refine ⟨?_, ?_, ?_⟩
    · unfold AdelicMatrixTestFunction
      exact Continuous.if (fun x hx => by
        have h' : x ∈ frontier {x : Fin (n * n) → Ad k | ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (x i - GeneralLinearForms.MatrixZetaIntegrals.vec 1 i))} := hx
        rw [hfr] at h'
        exact absurd h' (Set.notMem_empty x)) gcont continuous_const
    · refine HasCompactSupport.intro (isCompact_univ_pi (fun i => (hbox k ε).image
        (continuous_const.add (continuous_const_mul N.val)) : ∀ i, IsCompact
          ((fun t => GeneralLinearForms.MatrixZetaIntegrals.vec 1 i + N.val * t) '' box ε))) (fun x hx => ?_)
      by_contra h
      apply hx
      simp only [AdelicMatrixTestFunction] at h
      split_ifs at h with h1
      · rw [Set.mem_univ_pi]
        intro i
        refine ⟨(N⁻¹).val * (x i - GeneralLinearForms.MatrixZetaIntegrals.vec 1 i), ⟨?_, h1 i⟩, ?_⟩
        · have hbx : b (pinf ∘ x) ≠ 0 := fun h0 => h (by rw [h0]; simp)
          have h2 := (hB.2.2 _).2 hbx
          have h3 := norm_le_pi_norm (pinf ∘ x - GeneralLinearForms.MatrixZetaIntegrals.vec 1) i
          have h4 : pinf (GeneralLinearForms.MatrixZetaIntegrals.vec (1 : Matrix _ _ (Ad k)) i) = GeneralLinearForms.MatrixZetaIntegrals.vec 1 i := congrFun pinf_comp_vec_one i
          rw [map_mul, hInvariantUnderN, one_mul, map_sub, h4]
          exact h3.trans h2
        · simp only
          rw [← mul_assoc, Units.mul_inv, one_mul]
          abel
      · exact absurd rfl h
    · intro y
      exact ft_Ph_eq_ite_Itg hb hψ.1 (psi_zero hψ) c hc D N a b y hD hN bcont bCs

end GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform
