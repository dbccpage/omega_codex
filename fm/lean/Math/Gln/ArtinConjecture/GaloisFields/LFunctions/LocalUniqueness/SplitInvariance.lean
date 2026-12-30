import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.ConjugationIdentity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.InertUnfolding₂

section hhs
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n : ℕ}

theorem whittakerCharacter_outerTopRowAction {r' : ℕ} (hrn : (r' + 1) + (r' + 1) < n) (P : Q.x.G (r' + 1))
    (hlast : ∀ i, P.val (Fin.last r') i = if i = Fin.last r' then 1 else 0)
    (bM : QL.InertMiddleCoordinates n (r' + 1) → Q.x.K) (bF : QL.OffBlockIndex n (r' + 1) → Q.x.K) :
    Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n (r' + 1) bM (OuterTopRowAction P hrn bF)) = Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n (r' + 1) bM bF) := by
  have he : ∀ i j : Fin n, i.val + 1 = j.val →
      Q.splitLocalYElement n (r' + 1) bM (OuterTopRowAction P hrn bF) i j = Q.splitLocalYElement n (r' + 1) bM bF i j := by
    intro i j hij
    by_cases hi : i.val < r' + 1
    · by_cases hj : j.val < r' + 1
      · rw [Y_top Q _ _ hj, Y_top Q _ _ hj]
      · rw [yU1_topRight_entry Q hrn P bM bF hi hj]
        have e1 : (⟨i.val, hi⟩ : Fin (r' + 1)) = Fin.last r' := Fin.ext (by simp; omega)
        rw [e1]
        simp only [hlast, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        congr 1
        exact Fin.ext (by simp; omega)
    · rw [Y_row Q hrn P bM bF hi]
  unfold QS.splitSuperdiagonalCharacter
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact he i j hij
  · rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem HH_mul_right_split_of_invariant {m r' : ℕ} (hr : 2 * (r' + 1) < m + 1) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (P₁ P₂ : Q.x.G (r' + 1)) (hP₁ : ‖P₁.val.det‖ = 1) (hP₂ : ‖P₂.val.det‖ = 1)
    (hl₁ : ∀ i, P₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0)
    (hl₂ : ∀ i, P₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0)
    (hΦ : ∀ s, Φ ((upperLeftBlockEmbed (m + 1) P₁.val)⁻¹ * s * upperLeftBlockEmbed (m + 1) P₂.val) = Φ s) (a₁ a₂ : Q.x.G (r' + 1)) :
    Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * P₁) (a₂ * P₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂ := by
  have hrn : (r' + 1) + (r' + 1) < m + 1 := by omega
  have hle : r' + 1 ≤ m + 1 := by omega
  obtain ⟨M, hM, h⟩ : ∃ M, 0 < M ∧ m + 1 = (r' + 1) + (M + (r' + 1)) :=
    ⟨m + 1 - 2 * (r' + 1), by omega, by omega⟩
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := ArtinGaloisProofs.a5x_xs2.isAddHaarMeasure_qmeas Q
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have T1 := measurePreserving_and_measurableEmbedding_Tf Q.D h hM hrn P₁ hP₁
  have T2 := measurePreserving_and_measurableEmbedding_Tf Q.D h hM hrn P₂ hP₂
  have hΨ := ((MeasurePreserving.id (Measure.pi fun _ : QL.InertMiddleCoordinates (m + 1) (r' + 1) => Q.splitQuotientMeasure)).prod T1.1).prod T2.1
  have hΨe : MeasurableEmbedding (Prod.map (Prod.map (id : (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) → _) (OuterTopRowAction P₁ hrn))
      (OuterTopRowAction P₂ hrn)) := (MeasurableEmbedding.id.prodMap T1.2).prodMap T2.2
  have hpre : (‖(a₁ * P₁).val.det‖ * ‖(a₂ * P₂).val.det‖ : ℝ) = ‖a₁.val.det‖ * ‖a₂.val.det‖ := by
    simp only [Units.val_mul, Matrix.det_mul, norm_mul, hP₁, hP₂, mul_one]
  unfold QS.SplitSliceIntegral
  rw [hpre]
  congr 1
  conv_rhs => rw [← hΨ.integral_comp hΨe]
  have e1 : ∀ (a P : Q.x.G (r' + 1)) (bM : QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) (bF : QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K),
      upperLeftBlockEmbed (m + 1) (a * P).val * Q.splitLocalYElement (m + 1) (r' + 1) bM bF =
        upperLeftBlockEmbed (m + 1) a.val * Q.splitLocalYElement (m + 1) (r' + 1) bM (OuterTopRowAction P hrn bF) * upperLeftBlockEmbed (m + 1) P.val := by
    intro a P bM bF
    rw [Units.val_mul, ArtinGaloisProofs.SplitOrbitalJointIntegrability.upperLeftBlockEmbed_mul₄ hle, Matrix.mul_assoc, conj_id Q hrn P, ← Matrix.mul_assoc]
  have e2 : ∀ X₁ X₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K,
      (upperLeftBlockEmbed (m + 1) P₁.val)⁻¹ * X₁⁻¹ * blockSwapMatrix (m + 1) (r' + 1) * (X₂ * upperLeftBlockEmbed (m + 1) P₂.val) =
        (upperLeftBlockEmbed (m + 1) P₁.val)⁻¹ * (X₁⁻¹ * blockSwapMatrix (m + 1) (r' + 1) * X₂) * upperLeftBlockEmbed (m + 1) P₂.val := by
    intro X₁ X₂; simp only [Matrix.mul_assoc]
  congr 1
  funext b
  obtain ⟨⟨b11, b12⟩, b2⟩ := b
  simp only [Prod.map_apply, id]
  rw [e1, e1, whittakerCharacter_outerTopRowAction Q hrn P₁ hl₁, whittakerCharacter_outerTopRowAction Q hrn P₂ hl₂, Matrix.mul_inv_rev, e2, hΦ]

end hhs

end ArtinGaloisProofs.LocalDataUniqueness
