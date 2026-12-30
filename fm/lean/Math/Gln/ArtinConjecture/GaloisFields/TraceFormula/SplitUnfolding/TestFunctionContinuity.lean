import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.SliceSum
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.WeightedIntegrability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem continuous_test_inv_mul_mul {x : LocalCorrespondence.LF} {n : ℕ} (Φ : Matrix (Fin n) (Fin n) x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s) (S : Matrix (Fin n) (Fin n) x.K) {T : Type} [TopologicalSpace T]
    {X Y : T → Matrix (Fin n) (Fin n) x.K} (hX : Continuous X) (hY : Continuous Y)
    (dX : ∀ t, (X t).det ≠ 0) (dY : ∀ t, (Y t).det ≠ 0) : Continuous fun t => Φ ((X t)⁻¹ * S * Y t) := by
  obtain ⟨V, hV1, hV⟩ := hV
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  have uX : IsUnit (X t0).det := isUnit_iff_ne_zero.2 (dX t0)
  have uY : IsUnit (Y t0).det := isUnit_iff_ne_zero.2 (dY t0)
  have ha : Tendsto (fun t => (X t0)⁻¹ * X t) (𝓝 t0) (𝓝 1) := by
    have h : Continuous fun t => (X t0)⁻¹ * X t := continuous_const.mul hX
    have := h.tendsto t0
    simp only [Matrix.nonsing_inv_mul _ uX] at this
    exact this
  have hb : Tendsto (fun t => (Y t0)⁻¹ * Y t) (𝓝 t0) (𝓝 1) := by
    have h : Continuous fun t => (Y t0)⁻¹ * Y t := continuous_const.mul hY
    have := h.tendsto t0
    simp only [Matrix.nonsing_inv_mul _ uY] at this
    exact this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha hV1, hb hV1] with t h1 h2
  have d1 : IsUnit ((X t0)⁻¹ * X t).det := by
    rw [det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ uX).mul (isUnit_iff_ne_zero.2 (dX t))
  have d2 : IsUnit ((Y t0)⁻¹ * Y t).det := by
    rw [det_mul]; exact (Matrix.isUnit_nonsing_inv_det _ uY).mul (isUnit_iff_ne_zero.2 (dY t))
  have e := hV ((X t0)⁻¹ * S * Y t0) _ _ h1 h2 d1 d2
  have e2 : ((X t0)⁻¹ * X t)⁻¹ * ((X t0)⁻¹ * S * Y t0) * ((Y t0)⁻¹ * Y t) = (X t)⁻¹ * S * Y t := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ uX]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ uX, Matrix.mul_nonsing_inv_cancel_left _ _ uY]
  rw [e2] at e
  exact e.symm

theorem continuous_unitriangular₂ (Q : QS G) (r : ℕ) : Continuous fun b : QL.Tri r → Q.x.K => Q.uT b := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.uT, of_apply]
  split_ifs <;> fun_prop

theorem splitLocalYElement_continuous (Q : QS G) (n r : ℕ) : Continuous fun y : (QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K) =>
    Q.splitLocalYElement n r y.1 y.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.splitLocalYElement, of_apply]
  split_ifs <;> fun_prop

theorem det_splitLocalYElement_eq_one (Q : QS G) (n r : ℕ) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : (Q.splitLocalYElement n r bM bF).det = 1 := by
  have hT : (Q.splitLocalYElement n r bM bF).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    have hij' : j.val < i.val := hij
    simp only [QS.splitLocalYElement, of_apply]
    rw [if_neg (fun h => by subst h; exact lt_irrefl _ hij)]
    rw [dif_neg (by omega)]
  rw [Matrix.det_of_isUpperTriangular hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [QS.splitLocalYElement]

theorem continuous_unitriangularCharacter (Q : QS G) (r : ℕ) : Continuous fun b : QL.Tri r → Q.x.K => Q.splitUnipotentCharacter b := by
  unfold QS.splitUnipotentCharacter
  refine (continuous_subtype_val.comp Q.D.cont).comp ?_
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs <;> fun_prop

abbrev SliceCoordinateSpace (n r : ℕ) (Q : QS G) : Type := ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)

theorem continuous_HHI_comp (Q : QS G) {n r : ℕ} (hr : r ≤ n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s) {T : Type} [TopologicalSpace T]
    {c₁ c₂ : T → Matrix (Fin r) (Fin r) Q.x.K} {b : T → BB Q r × BB Q r} {y : T → SliceCoordinateSpace n r Q}
    (h₁ : Continuous c₁) (h₂ : Continuous c₂) (hb : Continuous b) (hy : Continuous y)
    (d₁ : ∀ t, (c₁ t).det ≠ 0) (d₂ : ∀ t, (c₂ t).det ≠ 0) :
    Continuous fun t => Q.SplitUnfoldingIntegrand n r Φ (c₁ t) (c₂ t) (b t) (y t) := by
  have hY1 : Continuous fun t => Q.splitLocalYElement n r (y t).1.1 (y t).1.2 :=
    (splitLocalYElement_continuous Q n r).comp (show Continuous fun t => ((y t).1.1, (y t).1.2) by fun_prop)
  have hY2 : Continuous fun t => Q.splitLocalYElement n r 0 (y t).2 :=
    (splitLocalYElement_continuous Q n r).comp (show Continuous fun t => ((0 : QL.InertMiddleCoordinates n r → Q.x.K), (y t).2) by fun_prop)
  have hU1 : Continuous fun t => upperLeftBlockEmbed n (Q.uT (b t).1 * c₁ t) :=
    ArtinGaloisProofs.SplitMeanExchange.continuous_upperLeftBlockEmbed_matrix.comp (((continuous_unitriangular₂ Q r).comp (continuous_fst.comp hb)).mul h₁)
  have hU2 : Continuous fun t => upperLeftBlockEmbed n (Q.uT (b t).2 * c₂ t) :=
    ArtinGaloisProofs.SplitMeanExchange.continuous_upperLeftBlockEmbed_matrix.comp (((continuous_unitriangular₂ Q r).comp (continuous_snd.comp hb)).mul h₂)
  have e1 : ∀ t, (upperLeftBlockEmbed n (Q.uT (b t).1 * c₁ t) * Q.splitLocalYElement n r (y t).1.1 (y t).1.2).det ≠ 0 := fun t => by
    rw [det_mul, det_splitLocalYElement_eq_one, mul_one, ArtinGaloisProofs.a5x_xs2.det_upperLeftBlockEmbed₃ hr, det_mul, ArtinGaloisProofs.SplitUnfoldingJoin.det_unitriangular Q, one_mul]; exact d₁ t
  have e2 : ∀ t, (upperLeftBlockEmbed n (Q.uT (b t).2 * c₂ t) * Q.splitLocalYElement n r 0 (y t).2).det ≠ 0 := fun t => by
    rw [det_mul, det_splitLocalYElement_eq_one, mul_one, ArtinGaloisProofs.a5x_xs2.det_upperLeftBlockEmbed₃ hr, det_mul, ArtinGaloisProofs.SplitUnfoldingJoin.det_unitriangular Q, one_mul]; exact d₂ t
  have hΦ := continuous_test_inv_mul_mul Φ hV (blockSwapMatrix n r) (hU1.mul hY1) (hU2.mul hY2) e1 e2
  have hw : Continuous fun u : Matrix (Fin n) (Fin n) Q.x.K => Q.splitSuperdiagonalCharacter u := ArtinGaloisProofs.SplitLatticeFubini.continuous_splitCharacter Q n
  unfold QS.SplitUnfoldingIntegrand
  exact (((hΦ.mul (Complex.continuous_conj.comp (hw.comp hY1))).mul (hw.comp hY2)).mul
    (Complex.continuous_conj.comp ((continuous_unitriangularCharacter Q r).comp (continuous_fst.comp hb)))).mul
    ((continuous_unitriangularCharacter Q r).comp (continuous_snd.comp hb))

end ArtinGaloisProofs.SplitUnfoldingIwasawa
