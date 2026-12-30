import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestData.SplitInvariance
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

def inertMiddleEntries {G : Glob F k} (Q : QL G) {N r : ℕ} (bM : QL.InertMiddleCoordinates N r → Q.y.K) (i j : Fin N) : Q.x.K :=
  if h : i < j ∧ r ≤ i.val ∧ j.val < N - r then Q.δv * Q.e.f (bM ⟨(i, j), h⟩) else 0

theorem inertUnipotent_eq_unipotentOfCoordinates {G : Glob F k} (Q : QL G) (N r : ℕ) (bM : QL.InertMiddleCoordinates N r → Q.y.K) (bF : QL.OffBlockIndex N r → Q.x.K) :
    Q.yU N r bM bF = UnipotentOfCoordinates₂ N r (inertMiddleEntries Q bM) bF := by
  ext i j
  simp only [QL.yU, UnipotentOfCoordinates₂, inertMiddleEntries, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.lt_def] at *; omega)

theorem upperLeftBlock_eq_upperLeftCornerMatrix {G : Glob F k} (Q : QL G) (N : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul N a = upperLeftCornerMatrix N a := rfl

theorem act_mul {G : Glob F k} (Q : QL G) {N : ℕ} (s X P : Matrix (Fin N) (Fin N) Q.x.K) :
    Q.act s (X * P) = Q.act (Q.act s X) P := by
  have hm : ∀ M M' : Matrix (Fin N) (Fin N) Q.x.K, (M * M').map Q.σ = M.map Q.σ * M'.map Q.σ :=
    fun M M' => Matrix.map_mul (f := (Q.σ : Q.x.K →+* Q.x.K))
  unfold QL.act QL.entrywiseConjugate
  rw [hm, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem inert_kernel_condition_of_invariant {G : Glob F k} (Q : QL G) (m r' : ℕ) (h2 : 2 * (r' + 1) ≤ m + 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (VT : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K))
    (hT : ∀ s g, g ∈ VT → Φ (Q.act s g) = Φ s)
    (hsub : ∀ p ∈ EntrywiseBallAtOne (r' + 1) ε, upperLeftCornerMatrix (m + 1) p ∈ VT) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.IsMirabolicInvariantInert Q m r' (EntrywiseBallAtOne (r' + 1) ε) Φ := by
  intro a₁ p₁ hp₁ hl₁
  have := Q.Dx.haar
  have := Q.Dy.haar
  have hr : r' + 1 ≤ m + 1 := by omega
  unfold QL.InertSliceIntegral QL.absDetPow
  rw [Units.val_mul, Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_Vb hε0 hε hp₁, mul_one]
  congr 1
  let L₁ := LpE h2 p₁.val (p₁⁻¹).val (Units.mul_inv p₁) (Units.inv_mul p₁)
  have m₁ : MeasurePreserving L₁ _ _ := Lp_mp Q.Dx h2 hε0 hε p₁ hp₁
  let e₁ : (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) ≃ᵐ (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K) :=
    (L₁.toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  let T := (MeasurableEquiv.refl (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.y.K)).prodCongr e₁
  have mT : MeasurePreserving T ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dx.dx))
      ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dx.dx)) := (MeasurePreserving.id _).prod m₁
  refine Eq.trans ?_ (mT.integral_comp' _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have hTb : T b = (b.1, DiagonalConjugateRows p₁.val b.2) := rfl
  dsimp only
  rw [hTb]
  dsimp only
  have k1 : upperLeftCornerMatrix (m + 1) (a₁.val * p₁.val) * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (inertMiddleEntries Q b.1) b.2 =
      upperLeftCornerMatrix (m + 1) a₁.val * UnipotentOfCoordinates₂ (m + 1) (r' + 1) (inertMiddleEntries Q b.1) (DiagonalConjugateRows p₁.val b.2) * upperLeftCornerMatrix (m + 1) p₁.val := by
    rw [upperLeftCornerMatrix_mul hr, Matrix.mul_assoc, upperLeftCornerMatrix_mul_unipotentOfCoordinates h2, ← Matrix.mul_assoc]
  rw [inertUnipotent_eq_unipotentOfCoordinates, inertUnipotent_eq_unipotentOfCoordinates, upperLeftBlock_eq_upperLeftCornerMatrix, upperLeftBlock_eq_upperLeftCornerMatrix, k1]
  have hψ : Q.inertSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (inertMiddleEntries Q b.1) (DiagonalConjugateRows p₁.val b.2)) = Q.inertSuperdiagonalCharacter (UnipotentOfCoordinates₂ (m + 1) (r' + 1) (inertMiddleEntries Q b.1) b.2) := by
    unfold QL.inertSuperdiagonalCharacter; rw [super_sum h2 _ _ _ hl₁]
  rw [hψ, act_mul, hT _ _ (hsub _ hp₁)]

theorem inertLevel_of_invariant {G : Glob F k} (Q : QL G) (m r' : ℕ) {V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : ArtinGalois.EllipticWhittakerLocal.Fam Q m Φ)
    (VE : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K))
    (hE : ∀ (o : E.Ω) (g h : Q.x.G (m + 1)), h.val ∈ VE → E.W o (g * h) = E.W o g ∧ ∀ s, Φ (Q.act s h.val) = Φ s)
    (hsub : ∀ p ∈ V, upperLeftCornerMatrix (m + 1) p ∈ VE) : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.InertLevelCompatible Q m r' V Φ E := by
  intro o g₀ p hp
  obtain ⟨p', hp', _, e⟩ := hp
  have : p.val ∈ VE := by rw [e, upperLeftBlock_eq_upperLeftCornerMatrix]; exact hsub _ hp'
  exact hE o g₀ p this

theorem splitLevel_of_invariant {G : Glob F k} (Q : QS G) (m r' : ℕ) (hr : r' + 1 ≤ m + 1)
    {V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ)
    (VE : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K))
    (hE : ∀ (o : E.Ω) (g h : Q.x.G (m + 1)), h.val ∈ VE →
      E.W₁ o (g * h) = E.W₁ o g ∧ E.W₂ o (g * h) = E.W₂ o g ∧ ∀ s, Φ (h.val⁻¹ * s) = Φ s ∧ Φ (s * h.val) = Φ s)
    (hsub : ∀ p ∈ V, upperLeftCornerMatrix (m + 1) p ∈ VE) : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.SplitLevelCompatible Q m r' V Φ E := by
  intro o g₁ g₂ p₁ p₂ hp₁ hp₂ _ _ h₁ h₂ e₁ e₂
  have m₁ : h₁.val ∈ VE := by rw [e₁]; exact hsub _ hp₁
  have m₂ : h₂.val ∈ VE := by rw [e₂]; exact hsub _ hp₂
  refine ⟨(hE o g₁ h₁ m₁).1, (hE o g₂ h₂ m₂).2.1, fun s => ?_⟩
  have hi : upperLeftBlockEmbed (m + 1) p₁.val⁻¹ = h₁.val⁻¹ := by
    rw [e₁, upperLeftBlockEmbed_eq_upperLeftCornerMatrix, upperLeftBlockEmbed_eq_upperLeftCornerMatrix]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.coe_units_inv, upperLeftCornerMatrix_mul_eq_one hr (Units.mul_inv p₁)]
  rw [hi, ← e₂, ((hE o 1 h₂ m₂).2.2 (h₁.val⁻¹ * s)).2, ((hE o 1 h₁ m₁).2.2 s).1]

end q
end ArtinGaloisProofs.TestFunctionNeighbourhoods
