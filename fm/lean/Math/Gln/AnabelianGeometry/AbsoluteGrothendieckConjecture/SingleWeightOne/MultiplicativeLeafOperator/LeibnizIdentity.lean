import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizExtension

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin S.g →₀ ℕ) → Fin R × (Fin S.g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin S.g →₀ ℕ) → Fin 1 × (Fin S.g →₀ ℕ) → ℂ_[p]}

theorem fin_one_eq_const (F : Fin 1 → S.PS) : F = fun _ => F 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem seriesOperator_leibniz (D : leibnizDerivativeData Y a H U c Th E) (f : S.PS)
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) (v : Fin R → S.PS)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    seriesOperatorOfMatrix c Th (fun i => f * v i) = fun i => derivativeOnFunction c E f * v i + f * seriesOperatorOfMatrix c Th v i := by
  have hr : 0 < ‖c‖ := D.hc0
  set T := tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ with hTdef
  have hOv := seriesOperatorOfMatrix_mem' D hv
  set Ψ : (Fin 1 → S.PS) → (Fin R → S.PS) := fun F => fun i =>
    seriesOperatorOfMatrix c Th (fun i => F 0 * v i) i - (seriesOperatorOfMatrix c E F 0 * v i + F 0 * seriesOperatorOfMatrix c Th v i)
    with hΨ
  have hFv : ∀ F : Fin 1 → S.PS, (∀ i, F i ∈ T) → ∀ i, F 0 * v i ∈ T := fun F hF i =>
    T.mul_mem (hF 0) (hv i)
  have hOE : ∀ F : Fin 1 → S.PS, (∀ i, F i ∈ T) →
      (∀ i, seriesOperatorOfMatrix c E F i ∈ T) ∧ vectorGaussNorm ‖c‖ (seriesOperatorOfMatrix c E F) ≤ matrixSupNorm E * vectorGaussNorm ‖c‖ F :=
    fun F hF => seriesOperatorOfMatrix_mem c D.hc0 D.hE one_pos hF
  have hT : ∀ F : Fin 1 → S.PS, (∀ i, F i ∈ T) → ∀ i, Ψ F i ∈ T := by
    intro F hF i
    exact T.sub_mem ((seriesOperatorOfMatrix_mem' D (hFv F hF)).1 i)
      (T.add_mem (T.mul_mem ((hOE F hF).1 0) (hv i)) (T.mul_mem (hF 0) (hOv.1 i)))
  have hΨ0 : Ψ (fun _ => f) = 0 := by
    refine bounded_operator_eq_zero_of_dense hr (fun u => ∃ w, hasTwistedActionDerivative Y ‖c‖ H
        (leafModuleMatrix (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g)))) u w) Ψ
      (max (matrixSupNorm Th * vectorGaussNorm ‖c‖ v)
        (max (matrixSupNorm E * vectorGaussNorm ‖c‖ v) (vectorGaussNorm ‖c‖ v * matrixSupNorm Th)))
      (le_trans (mul_nonneg (matrixSupNorm_nonneg _) (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) hT ?_ ?_ ?_
      (fun F hF ε hε => differentiable_vectors_span_dense one_pos D.hY D.hι D.hc0 D.hc1 D.dE F hF ε hε)
      (fun _ => f) (fun _ => hf)
    · intro F G hF hG
      have e1 : (fun i => (F - G) 0 * v i) = (fun i => F 0 * v i) - fun i => G 0 * v i := by
        funext i; simp [sub_mul]
      funext i
      simp only [hΨ, Pi.sub_apply]
      rw [show (fun i => (F 0 - G 0) * v i) = (fun i => (F - G) 0 * v i) from rfl, e1,
        seriesOperatorOfMatrix_sub c D.hc0 D.hTh (hFv F hF) (hFv G hG), seriesOperatorOfMatrix_sub c D.hc0 D.hE hF hG]
      simp only [Pi.sub_apply]
      ring
    · intro k b u hu hP
      funext i
      simp only [hΨ, Pi.zero_apply, Finset.sum_apply]
      have e1 : (fun i => (∑ l, C (b l) * u l 0) * v i) = fun i => ∑ l, C (b l) * (u l 0 * v i) := by
        funext i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [e1, seriesOperatorOfMatrix_comb c D.hc0 D.hTh _ b (fun l i => u l 0 * v i)
        (fun l i => T.mul_mem (hu l 0) (hv i)),
        seriesOperatorOfMatrix_comb c D.hc0 D.hE _ b u hu]
      have hA : ∀ l, seriesOperatorOfMatrix c Th (fun i => u l 0 * v i) =
          fun i => derivativeOnFunction c E (u l 0) * v i + u l 0 * seriesOperatorOfMatrix c Th v i := by
        intro l
        obtain ⟨w, hw⟩ := hP l
        rw [fin_one_eq_const (u l), fin_one_eq_const w] at hw
        exact seriesOperator_leibniz_of_differentiable_left D hw v hv
      have hEu : ∀ l, derivativeOnFunction c E (u l 0) = seriesOperatorOfMatrix c E (u l) 0 := by
        intro l; unfold derivativeOnFunction; rw [← fin_one_eq_const (u l)]
      simp only [hA, hEu]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      ring
    · intro F hF
      have hgF : vectorGaussNorm ‖c‖ F = polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (F 0) := by
        rw [fin_one_eq_const F, vectorGaussNorm_fin_one]
      refine vectorGaussNorm_le_of_forall_le₂ (mul_nonneg (le_trans (mul_nonneg (matrixSupNorm_nonneg _)
        (vectorGaussNorm_nonneg₂ _)) (le_max_left _ _)) (vectorGaussNorm_nonneg₂ _)) fun i => ?_
      have hx := (seriesOperatorOfMatrix_mem' D (hFv F hF)).1 i
      have hy := T.mul_mem ((hOE F hF).1 0) (hv i)
      have hz := T.mul_mem (hF 0) (hOv.1 i)
      refine (gauss_sub3 hr hx hy hz).trans ?_
      rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg₂ _), hgF]
      refine max_le_max ?_ (max_le_max ?_ ?_)
      · refine (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans ((seriesOperatorOfMatrix_mem' D (hFv F hF)).2.trans ?_)
        refine (mul_le_mul_of_nonneg_left (vectorGaussNorm_mul_left_le hr (hF 0) hv) (matrixSupNorm_nonneg _)).trans
          (le_of_eq ?_)
        ring
      · rw [gaussNorm_equalRadius_mul hr ((hOE F hF).1 0) (hv i)]
        have h1 := (polyradiusGaussNorm_le_vectorGaussNorm₂ _ 0).trans (hOE F hF).2
        rw [hgF] at h1
        calc _ ≤ (matrixSupNorm E * polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (F 0)) * vectorGaussNorm ‖c‖ v :=
              mul_le_mul h1 (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i) (polyradiusGaussNorm_nonneg _ _)
                (mul_nonneg (matrixSupNorm_nonneg _) (polyradiusGaussNorm_nonneg _ _))
          _ = _ := by ring
      · rw [gaussNorm_equalRadius_mul hr (hF 0) (hOv.1 i)]
        calc _ ≤ polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (F 0) * (matrixSupNorm Th * vectorGaussNorm ‖c‖ v) :=
              mul_le_mul_of_nonneg_left ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans hOv.2) (polyradiusGaussNorm_nonneg _ _)
          _ = _ := by ring
  funext i
  have := congrFun hΨ0 i
  simp only [hΨ, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
