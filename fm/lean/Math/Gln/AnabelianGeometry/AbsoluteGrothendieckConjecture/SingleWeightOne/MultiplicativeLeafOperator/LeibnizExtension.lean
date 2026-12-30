import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizOnDenseSet

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

abbrev derivativeOnFunction (c : ℂ_[p]) (E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p])
    (f : S.PS) : S.PS :=
  seriesOperatorOfMatrix c E (fun _ => f) 0

theorem derivativeOnFunction_mem (D : leibnizDerivativeData Y a H U c Th E) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    derivativeOnFunction c E f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (derivativeOnFunction c E f) ≤
        matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) f := by
  obtain ⟨h1, h2⟩ := seriesOperatorOfMatrix_mem c D.hc0 D.hE one_pos (f := fun _ : Fin 1 => f) (fun _ => hf)
  refine ⟨h1 0, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans ?_⟩
  rwa [vectorGaussNorm_fin_one] at h2

theorem seriesOperatorOfMatrix_mem' (D : leibnizDerivativeData Y a H U c Th E) {v : Fin R → S.PS}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    (∀ i, seriesOperatorOfMatrix c Th v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c Th v) ≤ matrixSupNorm Th * vectorGaussNorm ‖c‖ v :=
  seriesOperatorOfMatrix_mem c D.hc0 D.hTh D.hR hv

theorem seriesOperator_leibniz_of_differentiable (D : leibnizDerivativeData Y a H U c Th E) {f f' : S.PS} {v v' : Fin R → S.PS}
    (hf : hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))))
      (fun _ => f) (fun _ => f'))
    (hv : hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U) v v') :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => derivativeOnFunction c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hf1 := hf
  rw [leafModuleMatrix_one] at hf1
  have hL := leaf_derivative_leibniz_rule Y D.hc0 H (leafModuleMatrix U) D.hmul D.h1 D.hU D.hχ D.hχne hf1 hv
  have e1 := derivative_eq_seriesOperatorOfMatrix D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hL
  have e2 := derivative_eq_seriesOperatorOfMatrix D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hv
  have e3 := congrFun (derivative_eq_seriesOperatorOfMatrix one_pos D.hY D.hι D.hc0 D.hc1 D.dE hf) 0
  rw [← e1, e2, e3]

theorem seriesOperator_leibniz_of_differentiable_left (D : leibnizDerivativeData Y a H U c Th E) {f f' : S.PS}
    (hf : hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))))
      (fun _ => f) (fun _ => f'))
    (v : Fin R → S.PS) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => derivativeOnFunction c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := D.hc0
  set T := tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ with hTdef
  have hfT : f ∈ T := hf.1 0
  obtain ⟨hEfT, hEfb⟩ := derivativeOnFunction_mem D hfT
  set Ψ : (Fin R → S.PS) → (Fin R → S.PS) := fun v => fun i =>
    seriesOperatorOfMatrix c Th (fun i => f * v i) i - (derivativeOnFunction c E f * v i + f * seriesOperatorOfMatrix c Th v i) with hΨ
  have hfv : ∀ v : Fin R → S.PS, (∀ i, v i ∈ T) → ∀ i, f * v i ∈ T := fun v hv i => T.mul_mem hfT (hv i)
  have hT : ∀ v : Fin R → S.PS, (∀ i, v i ∈ T) → ∀ i, Ψ v i ∈ T := by
    intro v hv i
    exact T.sub_mem ((seriesOperatorOfMatrix_mem' D (hfv v hv)).1 i)
      (T.add_mem (T.mul_mem hEfT (hv i)) (T.mul_mem hfT ((seriesOperatorOfMatrix_mem' D hv).1 i)))
  have hΨ0 : Ψ v = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasTwistedActionDerivative Y ‖c‖ H (leafModuleMatrix U) u w) Ψ
      (max (matrixSupNorm Th * polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) f)
        (max (polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (derivativeOnFunction c E f))
          (polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) f * matrixSupNorm Th)))
      (le_trans (polyradiusGaussNorm_nonneg _ _) ((le_max_left _ _).trans (le_max_right _ _))) hT ?_ ?_ ?_
      (fun v hv ε hε => differentiable_vectors_span_dense D.hR D.hY D.hι D.hc0 D.hc1 D.dTh v hv ε hε) v hv
    · intro v w hv hw
      have e1 : (fun i => f * (v i - w i)) = (fun i => f * v i) - fun i => f * w i := by
        funext i; simp [mul_sub]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [e1, seriesOperatorOfMatrix_sub c D.hc0 D.hTh (hfv v hv) (hfv w hw),
        seriesOperatorOfMatrix_sub c D.hc0 D.hTh hv hw]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      have e1 : (fun i => f * ∑ l, C (b l) * u l i) = fun i => ∑ l, C (b l) * (f * u l i) := by
        funext i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      simp only [hΨ]
      rw [e1, seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b (fun l i => f * u l i) (fun l i => hfv (u l) (hu l) i),
        seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => f * u l i) =
          fun i => derivativeOnFunction c E f * u l i + f * seriesOperatorOfMatrix c Th (u l) i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        exact seriesOperator_leibniz_of_differentiable D hf hw
      simp only [hA, Pi.zero_apply]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro v hv
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (polyradiusGaussNorm_nonneg _ _)
        ((le_max_left _ _).trans (le_max_right _ _))) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (seriesOperatorOfMatrix_mem' D (hfv v hv)).1 i
      have hy := T.mul_mem hEfT (hv i)
      have hz := T.mul_mem hfT ((seriesOperatorOfMatrix_mem' D hv).1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _)]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((seriesOperatorOfMatrix_mem' D (hfv v hv)).2.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr hfT hv) (matrixSupNorm_nonneg _)
      · rw [gaussNorm_equalRadius_mul hr hEfT (hv i)]
        exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
      · rw [gaussNorm_equalRadius_mul hr hfT ((seriesOperatorOfMatrix_mem' D hv).1 i), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (seriesOperatorOfMatrix_mem' D hv).2)
          (polyradiusGaussNorm_nonneg _ _)
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
