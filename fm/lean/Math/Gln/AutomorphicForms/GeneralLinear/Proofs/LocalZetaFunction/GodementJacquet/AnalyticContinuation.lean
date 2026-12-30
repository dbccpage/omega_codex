import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.TransposeMeasurable
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis

theorem main : AdelicAnalysis.St_bas → St_chr → St_aux → ClassFormIsLevelVector → AuxiliaryTestIntegralValue → GluedTestFunctionFourierTransform → AuxiliaryIntegralProperty → GodementJacquetCoefficientIntegral → St_side → LocalTransformsPreserveTestFunctions → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent →
    LevelIffLocalLevel → CongruenceIndicatorIsTestFunction → AdelicTestFunctionMeasurable → GlobalFunctionalEquationSimpleVector := by
  intro hbas hchr haux hvecC htfE htfA hintg hgzA hside hloc2 hcmp _ _ _ _ _ _ _ _ _ hthM k _ _ _ _ v μ _ f φ S₀ M hCl hMd hLev hlt hSmp
  obtain ⟨hcf, hsame, -⟩ := id hCl
  have hfin : {u : Pl k | ¬ ∃ a, Sat u φ a}.Finite :=
    (Filter.eventually_cofinite.1 hsame).subset fun u hu ⟨a, ha⟩ => hu ⟨a, ha.2⟩
  have hMd₁ : IsModulus₂ ((S₀ ∪ hfin.toFinset : Finset (Pl k)) : Set (Pl k)) M :=
    ⟨hMd.1, hMd.2.1, fun u hu => hMd.2.2 u fun h => hu (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl h)⟩
  obtain ⟨S, T, D, M', N, a, χ, e, hSS, hAux, hMv, hMle⟩ := haux k v _ M hMd₁ hlt
  have hLev' : Lev Set.univ M' φ := fun y g hy => hLev y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun i j => ((hy.2.2 u).2 i j).trans (hMle u)⟩⟩
  have hSat : ∀ u ∉ S, ∃ a, Sat u φ a := by
    intro u hu
    by_contra hn
    exact hu (hSS (Finset.mem_union_right _ (hfin.mem_toFinset.2 hn)))
  obtain ⟨g, hVec⟩ := hvecC k f φ S M' hCl hAux.md.1 hLev' hSat
  have hvT : v ∉ T := Finset.disjoint_left.1 hAux.mem.2.1 hAux.mem.1
  obtain ⟨l, hl⟩ := hAux.mem.2.2
  obtain ⟨c, hc0, hsd⟩ := hside k v μ f φ M hCl hlt hSmp
  obtain ⟨ε, b, hb, s₀, hs₀, hne⟩ := htfE k v f.n S T D M' N a χ e g φ ((f.n : ℝ) * f.n + 2) f.pos hAux hVec
  obtain ⟨Θ', hNov, hMeas, hvan, hall⟩ := htfA k v f.n S T D M' N a χ e ε b μ hAux hb
  obtain ⟨ρ, hρ⟩ := hchr k v
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hT := (hloc2 k v f.n μ (pv v M.val) ρ hρ ht0 hlt).1
  have hζ := hAux.un v hvT
  have hχ : IsChar χ := hAux.dp.1.ch
  set Θ := ThV v T (M' * N) a b with hΘ
  have hn1 : (1 : ℝ) ≤ f.n := by exact_mod_cast f.pos
  refine ⟨e v, fun s => c * ∫ y in CongruenceSetAt v f.n (pv v M.val), Θ (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp ((s + (f.n - 1) / 2) * lnd y) ∂Measure.haar,
    fun s => conj (c * ∫ y in CongruenceSetAt v f.n (pv v M.val), conj (Θ' (MatrixZetaIntegrals.vec y.valᵀ)) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (conj (s + (f.n - 1) / 2) * lnd y) ∂Measure.haar),
    (f.n : ℝ) * f.n + 2, hζ.2, ⟨s₀, hs₀, mul_ne_zero hc0 (by rw [← hMv]; exact hne)⟩, ?_⟩
  intro Ψ hΨ hΨB
  obtain ⟨hcont, hcs, hft, hmaj⟩ := hall Ψ hΨ
  have hI : ∀ σ ≥ (f.n : ℝ) * f.n + 2, Integrable (fun y : G k f.n => gluing₂ v Ψ Θ (MatrixZetaIntegrals.vec y.val) * exp (σ * lnd y)) Measure.haar ∧
      Integrable (fun y : G k f.n => ft (gluing₂ v Ψ Θ) (MatrixZetaIntegrals.vec y.valᵀ) * exp (σ * lnd y)) Measure.haar := by
    intro σ hσ
    obtain ⟨P, hP⟩ := hintg k f.n σ (by linarith)
    obtain ⟨C, cc, hbd⟩ := hmaj P
    refine ⟨hP C cc _ (hcont.comp contVec).measurable fun y => (hbd _).1, hP C cc _ ?_ fun y => ?_⟩
    · rw [hft]
      have m1 : Measurable fun y : G k f.n => LocalMatrixFourierTransform₂ v μ Ψ (mv v (MatrixZetaIntegrals.vec y.valᵀ)) := by
        have hc1 : Continuous (LocalMatrixFourierTransform₂ v μ Ψ) := (hT Ψ hΨ).1.1.continuous
        have hc2 : Continuous fun y : G k f.n => mv v (MatrixZetaIntegrals.vec y.valᵀ) := by
          refine continuous_pi fun i => continuous_pi fun j => ?_
          have e1 : (fun y : G k f.n => mv v (MatrixZetaIntegrals.vec y.valᵀ) i j) = fun y => pv v (y.val j i) := by
            funext y; simp only [mv, vec_finProdFinEquiv, Matrix.transpose_apply]
          rw [e1]; exact ((hbas k).cont.2.2 v).1.comp (contVal.matrix_elem j i)
        exact (hc1.comp hc2).measurable
      exact m1.mul (hMeas.comp measVecT)
    · rw [hft, ← prodVecT]; exact (hbd _).2
  obtain ⟨Z', dZ', hZ'⟩ := hgzA k f.n S M' g φ χ (gluing₂ v Ψ Θ) l ((f.n : ℝ) * f.n + 2) f.pos hVec hχ hcont hcs
    (fun x hx => ⟨by simp only [gluing₂, (hvan l hl x hx).1, mul_zero], by rw [hft]; simp only [gluing₂, (hvan l hl x hx).2, mul_zero]⟩) hI
  refine ⟨fun s => Z' (s + (f.n - 1) / 2), dZ'.comp (differentiable_id.add_const _), fun s hs => ?_⟩
  set w : ℂ := s + (f.n - 1) / 2 with hw
  have hwre : w.re = s.re + ((f.n : ℝ) - 1) / 2 := by simp [hw]
  have hs' : (f.n : ℝ) * f.n + 2 < s.re := hs
  have hw0 : (f.n : ℝ) * f.n + 2 ≤ w.re := by rw [hwre]; linarith
  have hwn : (f.n : ℝ) ≤ w.re := by nlinarith
  obtain ⟨z1, z2⟩ := hZ' w hw0
  have hbc : Continuous b := hb.1.continuous
  constructor
  · show Z' w = _
    rw [z1]
    have hint1 : Integrable (fun y : G k f.n => Ψ (gv v y).val * Θ (MatrixZetaIntegrals.vec y.val) * exp ((w.re : ℂ) * lnd y)) Measure.haar := by
      have := (hI w.re hw0).1
      simpa only [gluing₂, localMatrix_vec_eq] using this
    have h1 := hsd χ (e v) (fun y => Θ (MatrixZetaIntegrals.vec y.val)) w hχ hζ.1 (hthM k v f.n T (M' * N) a b hbc) (fun y x => (vec_mul_local_invariant hcmp v Θ (testFunction_independent_of_place v T hvT _ _ _) y x).1) hwn Ψ hΨ hΨB hint1
    have hws : w - (f.n - 1) / 2 = s := by rw [hw]; ring
    rw [hws] at h1
    simp only [gluing₂, localMatrix_vec_eq]
    rw [h1]; ring
  · show Z' (1 - s + (f.n - 1) / 2) = _
    have e0 : (1 : ℂ) - s + (f.n - 1) / 2 = f.n - w := by rw [hw]; ring
    rw [e0, z2]
    have hcw : conj w = conj s + (f.n - 1) / 2 := by
      have hr : ((f.n : ℂ) - 1) / 2 = ((((f.n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hw, map_add, hr, Complex.conj_ofReal]
    have hconj : ∫ y : G k f.n, ft (gluing₂ v Ψ Θ) (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
        conj (∫ y : G k f.n, ConjTransposeFourierTransform v μ Ψ (gv v y).val * conj (Θ' (MatrixZetaIntegrals.vec y.valᵀ)) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (conj w * lnd y) ∂Measure.haar) := by
      rw [← integral_conj]
      congr 1; funext y
      simp only [hft, gluing₂, localMatrix_vec_transpose_eq, ConjTransposeFourierTransform, map_mul, Complex.conj_conj, ← Complex.exp_conj, Complex.conj_ofReal]
    have hint2 : Integrable (fun y : G k f.n => ConjTransposeFourierTransform v μ Ψ (gv v y).val * conj (Θ' (MatrixZetaIntegrals.vec y.valᵀ)) * exp (((conj w).re : ℂ) * lnd y)) Measure.haar := by
      have := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hI w.re hw0).2
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [hft, gluing₂, localMatrix_vec_transpose_eq, ConjTransposeFourierTransform, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_re]
    have h2 := hsd χ (e v) (fun y => conj (Θ' (MatrixZetaIntegrals.vec y.valᵀ))) (conj w) hχ hζ.1 (Complex.continuous_conj.measurable.comp (hMeas.comp measVecT)) (fun y x => by rw [(vec_mul_local_invariant hcmp v Θ' hNov y x).2])
      (by rw [Complex.conj_re]; exact hwn) (ConjTransposeFourierTransform v μ Ψ) (hT Ψ hΨ).2.1 ((hT Ψ hΨ).2.2 hΨB) hint2
    have hws : conj w - (f.n - 1) / 2 = conj s := by rw [hcw]; ring
    rw [hws] at h2
    rw [hconj, h2]
    beta_reduce
    rw [← hw]
    simp only [map_mul]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
