import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SchwartzFunctions.FourierInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.MatrixTransform

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierInversion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MatrixFourierTransform₃

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

abbrev J (i l : ℕ) : Type := (Fin i × Fin i) ⊕ (Fin l × Fin l)

def c2 : (Mx i 𝕜 × Mx l 𝕜) ≃ₗ[ℝ] (J i l → 𝕜) where
  toFun x := Sum.elim (fun p => x.1 p.1 p.2) (fun p => x.2 p.1 p.2)
  invFun f := (fun a b => f (Sum.inl (a, b)), fun a b => f (Sum.inr (a, b)))
  map_add' x y := by funext j; rcases j with p | p <;> rfl
  map_smul' r x := by funext j; rcases j with p | p <;> rfl
  left_inv x := rfl
  right_inv f := by funext j; rcases j with p | p <;> rfl

def s2 : J i l → J i l := Sum.map Prod.swap Prod.swap

theorem s2s (j : J i l) : s2 (s2 j) = j := by rcases j with p | p <;> rfl

theorem addChar_add₂ (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  unfold ek; rw [map_add, ← Complex.exp_add]; congr 1; push_cast; ring

theorem tr_eq {n : ℕ} (x y : Mx n 𝕜) : (of x * of y).trace = ∑ p : Fin n × Fin n, x p.1 p.2 * y p.2 p.1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; rfl

theorem addChar_pairing_eq_mul_trace (x y : Mx i 𝕜 × Mx l 𝕜) : ek (∑ j, c2 x j * c2 y (s2 j)) = ek (of x.1 * of y.1).trace * ek (of x.2 * of y.2).trace := by
  rw [Fintype.sum_sum_type, addChar_add₂, tr_eq, tr_eq]; rfl

theorem continuous_addChar₂ : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

theorem c2_cont (j : J i l) : Continuous fun x : Mx i 𝕜 × Mx l 𝕜 => c2 x j := by
  rcases j with p | p
  · exact (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_fst)
  · exact (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_snd)

theorem norm_addChar_eq_one₄ (x : 𝕜) : ‖ek x‖ = 1 := by unfold ek; rw [Complex.norm_exp]; simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem isAddHaarMeasure_matrixMeasure₃ (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (a b : ℕ) : (muM μ a b).IsAddHaarMeasure := by
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin b => μ).IsAddHaarMeasure := inferInstance
  unfold muM; infer_instance

theorem sfM (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (a b : ℕ) : SigmaFinite (muM μ a b) := by
  have s1 : SigmaFinite μ := inferInstance
  have j1 : SigmaFinite (Measure.pi fun _ : Fin b => μ) := inferInstance
  unfold muM; infer_instance

theorem isAddHaarMeasure_matrixMeasure_prod (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (i l : ℕ) : ((muM μ i i).prod (muM μ l l)).IsAddHaarMeasure := by
  have j1 := isAddHaarMeasure_matrixMeasure₃ μ i i
  have j2 := isAddHaarMeasure_matrixMeasure₃ μ l l
  have k1 := sfM μ i i
  have k2 := sfM μ l l
  infer_instance

theorem F2 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)) (p : Mx i 𝕜 × Mx l 𝕜) :
    BlockPairFourierTransform μ X p = ∫ q, X q * ek (∑ j, c2 q j * c2 p (s2 j)) ∂((muM μ i i).prod (muM μ l l)) := by
  have s1 : SigmaFinite μ := inferInstance
  have j1 := isAddHaarMeasure_matrixMeasure₃ μ i i
  have j2 := isAddHaarMeasure_matrixMeasure₃ μ l l
  have k1 := sfM μ i i
  have k2 := sfM μ l l
  have j3 := isAddHaarMeasure_matrixMeasure_prod μ i l
  have hi : Integrable (fun q => X q * ek (∑ j, c2 q j * c2 p (s2 j))) ((muM μ i i).prod (muM μ l l)) := by
    refine (X.integrable (μ := (muM μ i i).prod (muM μ l l))).mono ?_ (ae_of_all _ fun q => by rw [norm_mul, norm_addChar_eq_one₄, mul_one])
    exact (X.continuous.mul (continuous_addChar₂.comp (continuous_finsetSum _ fun j _ => (c2_cont j).mul continuous_const))).aestronglyMeasurable
  rw [integral_prod_symm _ hi]
  unfold BlockPairFourierTransform FirstBlockFourierTransform MatrixFourierTransform₂
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  show (∫ x, X (x, m) * ek (of x * of p.1).trace ∂muM μ i i) * ek (of m * of p.2).trace = _
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun m' => ?_)
  show X (m', m) * ek (of m' * of p.1).trace * ek (of m * of p.2).trace = X (m', m) * ek (∑ j, c2 (m', m) j * c2 p (s2 j))
  rw [addChar_pairing_eq_mul_trace, mul_assoc]

theorem sum_norm_sq_c2 (x : Mx i 𝕜 × Mx l 𝕜) : ∑ j, ‖c2 x j‖ ^ 2 = (∑ a, ∑ b, ‖x.1 a b‖ ^ 2) + ∑ a, ∑ b, ‖x.2 a b‖ ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl

theorem gs (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) :
    ∫ x : Mx i 𝕜 × Mx l 𝕜, Real.exp (-Real.pi * (dd 𝕜 * ∑ j, ‖c2 x j‖ ^ 2)) ∂((muM μ i i).prod (muM μ l l)) = 1 := by
  have := h.1
  have k1 := sfM μ i i
  have k2 := sfM μ l l
  have e : ∀ x : Mx i 𝕜 × Mx l 𝕜, Real.exp (-Real.pi * (dd 𝕜 * ∑ j, ‖c2 x j‖ ^ 2)) =
      Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x.1‖ ^ 2) * Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x.2‖ ^ 2) := fun x => by
    rw [← Real.exp_add, normSq_symm, normSq_symm, sum_norm_sq_c2]
    congr 1
    ring
  simp only [e]
  rw [integral_prod_mul (fun x : Mx i 𝕜 => Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x‖ ^ 2)) (fun x : Mx l 𝕜 => Real.exp (-Real.pi * ‖EuclideanToMatrixEquiv.symm x‖ ^ 2)), gauss μ h, gauss μ h, one_mul]

theorem core (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (X : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)) : ∃ Z : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ), (∀ p, Z p = BlockPairFourierTransform μ X p) ∧ ∀ p, BlockPairFourierTransform μ Z p = X (-p) := by
  have := h.1
  have j1 := isAddHaarMeasure_matrixMeasure₃ μ i i
  have j2 := isAddHaarMeasure_matrixMeasure₃ μ l l
  have k1 := sfM μ i i
  have k2 := sfM μ l l
  have j3 := isAddHaarMeasure_matrixMeasure_prod μ i l
  have hG := gs (i := i) (l := l) μ h
  have hgen := gen (𝕜 := 𝕜) (ι := J i l) (V := Mx i 𝕜 × Mx l 𝕜) c2 s2 s2s ((muM μ i i).prod (muM μ l l))
  obtain ⟨Z, h1, h2⟩ := hgen hG X
  exact ⟨Z, fun p => (h1 p).trans (F2 μ X p).symm, fun p => (F2 μ Z p).trans (h2 p)⟩

theorem main : ArchimedeanWhittakerIntegrals.St_rc → ArchimedeanRankinSelberg.DoubleFourierSchwartzInversion := by
  intro _ 𝕜 _ _ _ μ h i l X
  exact core μ h X

end GeneralLinearForms.Proofs₂.PartialFourierInversion
