import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestData.MeasurePreserving
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TestFunctionNeighbourhoods
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

section q
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def splitMiddleEntries {K : Type} [Field K] {N r : ℕ} (bM : QL.InertMiddleCoordinates N r → K) (i j : Fin N) : K :=
  if h : i < j ∧ r ≤ i.val ∧ j.val < N - r then bM ⟨(i, j), h⟩ else 0

theorem splitLocalYElement_eq_unipotentOfCoordinates {G : Glob F k} (Q : QS G) (N r : ℕ) (bM : QL.InertMiddleCoordinates N r → Q.x.K) (bF : QL.OffBlockIndex N r → Q.x.K) :
    Q.splitLocalYElement N r bM bF = UnipotentOfCoordinates₂ N r (splitMiddleEntries bM) bF := by
  ext i j
  simp only [QS.splitLocalYElement, UnipotentOfCoordinates₂, splitMiddleEntries, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.lt_def] at *; omega)

theorem upperLeftBlockEmbed_eq_upperLeftCornerMatrix {x : LocalCorrespondence.LF} (N : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed N a = upperLeftCornerMatrix N a := rfl

theorem inv_mid {K : Type} [Field K] {N : ℕ} (X₁ X₂ P₁ P₂ s : Matrix (Fin N) (Fin N) K) :
    (X₁ * P₁)⁻¹ * s * (X₂ * P₂) = P₁⁻¹ * (X₁⁻¹ * s * X₂) * P₂ := by
  rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]

example {G : Glob F k} (Q : QS G) : ProperSpace Q.x.K := inferInstance
theorem sigmaFinite_ofReal_smul {α : Type} [MeasurableSpace α] (a : ℝ) (μ : Measure α) [SigmaFinite μ] :
    SigmaFinite (ENNReal.ofReal a • μ) := by
  have : ENNReal.ofReal a • μ = a.toNNReal • μ := by
    ext s _
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.ofReal, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
  rw [this]; infer_instance

instance sigmaFinite_splitQuotientMeasure {G : Glob F k} (Q : QS G) : SigmaFinite Q.splitQuotientMeasure := by
  have := Q.D.haar; unfold QS.splitQuotientMeasure; exact sigmaFinite_ofReal_smul _ _

theorem Lp_mp {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {N r : ℕ} (h2 : 2 * r ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (p : x.G r) (hp : p.val ∈ EntrywiseBallAtOne r ε) :
    MeasurePreserving (LpE h2 p.val (p⁻¹).val (Units.mul_inv p) (Units.inv_mul p))
      (Measure.pi fun _ : QL.OffBlockIndex N r => D.dx) (Measure.pi fun _ : QL.OffBlockIndex N r => D.dx) := by
  have := D.haar
  have hP : ∀ i j, ‖p.val i j‖ ≤ 1 := norm_entry_le_one_of_mem_entrywiseBallAtOne hε.le hp
  have hQ : ∀ i j, ‖(p⁻¹).val i j‖ ≤ 1 := by
    intro i j; rw [Matrix.coe_units_inv]; exact norm_inv_apply_le_one_of_mem_Vb hε0 hε hp i j
  exact mp_ball D.dx _ (fun b hb i => Lp_ball _ hP b hb i) (fun b hb i => Lp_ball _ hQ b hb i)

theorem split_kernel_condition_of_invariant {G : Glob F k} (Q : QS G) (m r' : ℕ) (h2 : 2 * (r' + 1) ≤ m + 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (VT : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K))
    (hT : ∀ s g₁ g₂, g₁ ∈ VT → g₂ ∈ VT → IsUnit g₁.det → IsUnit g₂.det → Φ (g₁⁻¹ * s * g₂) = Φ s)
    (hsub : ∀ p ∈ EntrywiseBallAtOne (r' + 1) ε, upperLeftCornerMatrix (m + 1) p ∈ VT) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantSplit Q m r' (EntrywiseBallAtOne (r' + 1) ε) Φ := by
  intro a₁ a₂ p₁ p₂ hp₁ hp₂ hl₁ hl₂
  have := Q.D.haar
  have hr : r' + 1 ≤ m + 1 := by omega
  have hd : ∀ (a p : Q.x.G (r' + 1)), p.val ∈ EntrywiseBallAtOne (r' + 1) ε → ‖(a * p).val.det‖ = ‖a.val.det‖ := by
    intro a p hp; rw [Units.val_mul, Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_Vb hε0 hε hp, mul_one]
  have hU : ∀ p : Q.x.G (r' + 1), IsUnit (upperLeftCornerMatrix (m + 1) p.val).det := fun p =>
    Matrix.isUnit_det_of_right_inverse (upperLeftCornerMatrix_mul_eq_one hr (Units.mul_inv p))
  unfold QS.SplitSliceIntegral
  rw [hd a₁ p₁ hp₁, hd a₂ p₂ hp₂]
  congr 1
  let L₁ := LpE h2 p₁.val (p₁⁻¹).val (Units.mul_inv p₁) (Units.inv_mul p₁)
  let L₂ := LpE h2 p₂.val (p₂⁻¹).val (Units.mul_inv p₂) (Units.inv_mul p₂)
  have m₁ : MeasurePreserving L₁ _ _ := Lp_mp Q.D h2 hε0 hε p₁ hp₁
  have m₂ : MeasurePreserving L₂ _ _ := Lp_mp Q.D h2 hε0 hε p₂ hp₂
  let e₁ : (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) ≃ᵐ (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) :=
    (L₁.toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  let e₂ : (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) ≃ᵐ (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) :=
    (L₂.toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  let T := ((MeasurableEquiv.refl (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K)).prodCongr e₁).prodCongr e₂
  have mT : MeasurePreserving T (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod
      (Measure.pi fun _ => Q.D.dx)) (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod
      (Measure.pi fun _ => Q.D.dx)) := ((MeasurePreserving.id _).prod m₁).prod m₂
  refine Eq.trans ?_ (mT.integral_comp' _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have hTb : T b = ((b.1.1, DiagonalConjugateRows p₁.val b.1.2), DiagonalConjugateRows p₂.val b.2) := rfl
  dsimp only
  rw [hTb]
  dsimp only
  have k1 : upperLeftCornerMatrix (m + 1) (a₁.val * p₁.val) * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries b.1.1) b.1.2 =
      upperLeftCornerMatrix (m + 1) a₁.val * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries b.1.1) (DiagonalConjugateRows p₁.val b.1.2) * upperLeftCornerMatrix (m + 1) p₁.val := by
    rw [upperLeftCornerMatrix_mul hr, Matrix.mul_assoc, upperLeftCornerMatrix_mul_unipotentOfCoordinates h2, ← Matrix.mul_assoc]
  have k2 : upperLeftCornerMatrix (m + 1) (a₂.val * p₂.val) * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries (0 : QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K)) b.2 =
      upperLeftCornerMatrix (m + 1) a₂.val * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries (0 : QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K)) (DiagonalConjugateRows p₂.val b.2) *
        upperLeftCornerMatrix (m + 1) p₂.val := by
    rw [upperLeftCornerMatrix_mul hr, Matrix.mul_assoc, upperLeftCornerMatrix_mul_unipotentOfCoordinates h2, ← Matrix.mul_assoc]
  rw [splitLocalYElement_eq_unipotentOfCoordinates, splitLocalYElement_eq_unipotentOfCoordinates, splitLocalYElement_eq_unipotentOfCoordinates, splitLocalYElement_eq_unipotentOfCoordinates, upperLeftBlockEmbed_eq_upperLeftCornerMatrix, upperLeftBlockEmbed_eq_upperLeftCornerMatrix, upperLeftBlockEmbed_eq_upperLeftCornerMatrix, upperLeftBlockEmbed_eq_upperLeftCornerMatrix, Units.val_mul, Units.val_mul, k1, k2]
  have hψ₁ : Q.splitSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries b.1.1) (DiagonalConjugateRows p₁.val b.1.2)) = Q.splitSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries b.1.1) b.1.2) := by
    unfold QS.splitSuperdiagonalCharacter; rw [super_sum h2 _ _ _ hl₁]
  have hψ₂ : Q.splitSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries (0 : QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K)) (DiagonalConjugateRows p₂.val b.2)) =
      Q.splitSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (splitMiddleEntries (0 : QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K)) b.2) := by
    unfold QS.splitSuperdiagonalCharacter; rw [super_sum h2 _ _ _ hl₂]
  rw [hψ₁, hψ₂]
  congr 2
  rw [inv_mid]; exact hT _ _ _ (hsub _ hp₁) (hsub _ hp₂) (hU p₁) (hU p₂)

end q
end ArtinGaloisProofs.TestFunctionNeighbourhoods
