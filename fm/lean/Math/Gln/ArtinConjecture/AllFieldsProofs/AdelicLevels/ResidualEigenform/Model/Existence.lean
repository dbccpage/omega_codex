import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.Factor
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.Main
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.WeakApproximationStatement
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem (ModelMatrixAtEmbedding modelCompletionExtension modelPadicEmbeddingOfComplex xiP eIdx modelComplexConjRingHom)
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section perm
variable {R : Type} [CommRing R] {N : ℕ}

def AntidiagonalPermMatrix (R : Type) [CommRing R] (N : ℕ) : GL (Fin N) R :=
  ⟨(Fin.revPerm.toPEquiv).toMatrix, (Fin.revPerm.toPEquiv).toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, show Fin.revPerm.trans Fin.revPerm = Equiv.refl (Fin N) from
      Equiv.ext fun i => Fin.rev_rev i, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, show Fin.revPerm.trans Fin.revPerm = Equiv.refl (Fin N) from
      Equiv.ext fun i => Fin.rev_rev i, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩

theorem Wm_inv_eq_revPerm_toMatrix : ((AntidiagonalPermMatrix R N)⁻¹ : GL (Fin N) R).val = (Fin.revPerm.toPEquiv).toMatrix := rfl

theorem antidiagonalMatrix_conj_apply (H : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    ((AntidiagonalPermMatrix R N)⁻¹.val * H * (AntidiagonalPermMatrix R N).val) i j = H i.rev j.rev := by
  rw [Wm_inv_eq_revPerm_toMatrix, show (AntidiagonalPermMatrix R N).val = (Fin.revPerm.toPEquiv).toMatrix from rfl, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.submatrix_apply]

theorem inv_upper (G : GL (Fin N) R) (hG : G.val.BlockTriangular id) : (G⁻¹ : GL (Fin N) R).val.BlockTriangular id := by
  let _ : Invertible G.val := Units.invertible G
  have : (G⁻¹ : GL (Fin N) R).val = G.val⁻¹ := by
    rw [Matrix.inv_eq_left_inv]
    exact congrArg Units.val (inv_mul_cancel G)
  rw [this]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG

theorem inv_diag_entry (G : GL (Fin N) R) (hG : G.val.BlockTriangular id) (i : Fin N) :
    (G⁻¹ : GL (Fin N) R).val i i * G.val i i = 1 := by
  have h1 : ((G⁻¹ : GL (Fin N) R).val * G.val) i i = 1 := by
    rw [show (G⁻¹ : GL (Fin N) R).val * G.val = 1 from congrArg Units.val (inv_mul_cancel G), Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · exact h1
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · rw [inv_upper G hG h, zero_mul]
    · rw [hG h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end perm

section frame
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem not_mem_frame_places (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (w : Pl k) : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB :=
  Finset.notMem_empty w

def FrameMatrixAtEmbedding (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    GL (Fin (2 * n + 1)) (AutomorphyLiftingStatement.Ql p) :=
  Matrix.GeneralLinearGroup.map (modelCompletionExtension σ) ((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).gl (not_mem_frame_places unr so _) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1))

def CoordinateChangeAtEmbedding (unr : UnitaryLift.Unr k) (σ : k →+* AutomorphyLiftingStatement.Ql p) : GL (Fin (2 * n + 1)) (AutomorphyLiftingStatement.Ql p) :=
  Matrix.GeneralLinearGroup.map (modelCompletionExtension σ) (UnitaryBaseChange.DefiniteFrameBoxes.gw n unr (DefiniteUnitaryGroup.placeOfEmbedding₄ σ))

theorem Gm_split (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    ModelMatrixAtEmbedding σ g = (CoordinateChangeAtEmbedding unr σ)⁻¹ * FrameMatrixAtEmbedding unr so σ g * CoordinateChangeAtEmbedding unr σ := by
  rw [ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.Gm_eq]
  have h := UnitaryBaseChange.DefiniteFrameBoxes.gl_eq unr (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1)
  have e : (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1) = (UnitaryBaseChange.DefiniteFrameBoxes.gw n unr (DefiniteUnitaryGroup.placeOfEmbedding₄ σ))⁻¹ *
      (Units.map ↑(UnitaryBaseChange.DefiniteFrameBoxes.ψD n unr (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)).toRingEquiv.toRingHom) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1) *
      UnitaryBaseChange.DefiniteFrameBoxes.gw n unr (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) := by
    erw [h]; group
  rw [e, map_mul, map_mul, map_inv]
  rfl

theorem glAt_eq (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) σ g = (FrameMatrixAtEmbedding unr so σ g).val := by
  rw [glAt, dif_pos (not_mem_frame_places unr so _)]
  rfl

theorem integral_Ew (unr : UnitaryLift.Unr k) (σ : k →+* AutomorphyLiftingStatement.Ql p) : IsIntegralGL₂ (CoordinateChangeAtEmbedding (n := n) unr σ) :=
  ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup (modelCompletionExtension σ) (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.valued_le_one_iff_norm_modelCompletionExtension_le_one σ) _ (UnitaryBaseChange.DefiniteFrameBoxes.gw_mem_integralGL unr _)

theorem isIntegralGL_inv {N : ℕ} {E : GL (Fin N) (AutomorphyLiftingStatement.Ql p)} (hE : IsIntegralGL₂ E) : IsIntegralGL₂ E⁻¹ :=
  fun r s => ⟨(hE r s).2, by simpa using (hE r s).1⟩

theorem isIntegralGL_mul {N : ℕ} {E F : GL (Fin N) (AutomorphyLiftingStatement.Ql p)} (hE : IsIntegralGL₂ E) (hF : IsIntegralGL₂ F) : IsIntegralGL₂ (E * F) := by
  intro r s
  constructor
  · exact (ArtinGaloisProofs.CoefficientPlaceEmbedding.mul_entry_le zero_le_one zero_le_one (fun i j => (hE i j).1) (fun i j => (hF i j).1) r s).trans
      (by norm_num)
  · rw [mul_inv_rev]
    exact (ArtinGaloisProofs.CoefficientPlaceEmbedding.mul_entry_le zero_le_one zero_le_one (fun i j => (hF i j).2) (fun i j => (hE i j).2) r s).trans
      (by norm_num)

theorem integral_Wm {N : ℕ} : IsIntegralGL₂ (AntidiagonalPermMatrix (AutomorphyLiftingStatement.Ql p) N) := by
  intro r s
  constructor
  · show ‖(Fin.revPerm.toPEquiv).toMatrix r s‖ ≤ 1
    rw [PEquiv.toMatrix_apply]; split_ifs <;> simp
  · show ‖(Fin.revPerm.toPEquiv).toMatrix r s‖ ≤ 1
    rw [PEquiv.toMatrix_apply]; split_ifs <;> simp

theorem isIntegralGL_invTranspose {N : ℕ} {E : GL (Fin N) (AutomorphyLiftingStatement.Ql p)} (hE : IsIntegralGL₂ E) : IsIntegralGL₂ (ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ E) := by
  intro r s
  rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom_val, ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom_inv_val]
  exact ⟨(hE s r).2, (hE s r).1⟩
end frame

section fac
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem prime_mem_plOf_asIdeal (σ : k →+* AutomorphyLiftingStatement.Ql p) : (p : 𝓞 k) ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ σ).asIdeal := by
  rw [ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.mem_placeOfEmbedding_asIdeal_iff]
  simpa using (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))

theorem upper_map {N : ℕ} {F : Type} [Field F] (f : F →+* AutomorphyLiftingStatement.Ql p) (G : GL (Fin N) F) (h : G.val.BlockTriangular id) :
    (Matrix.GeneralLinearGroup.map f G).val.BlockTriangular id := by
  intro i j hij
  rw [Matrix.GeneralLinearGroup.map_apply, h hij, map_zero]

theorem diag_map {N : ℕ} {F : Type} [Field F] (f : F →+* AutomorphyLiftingStatement.Ql p) (G : GL (Fin N) F)
    (h : ∀ i j, i ≠ j → G.val i j = 0) : ∀ i j, i ≠ j → (Matrix.GeneralLinearGroup.map f G).val i j = 0 := by
  intro i j hij
  rw [Matrix.GeneralLinearGroup.map_apply, h i j hij, map_zero]

theorem inv_diag {R : Type} [CommRing R] {N : ℕ} (G : GL (Fin N) R) (h : ∀ i j, i ≠ j → G.val i j = 0) :
    ∀ i j, i ≠ j → (G⁻¹ : GL (Fin N) R).val i j = 0 := by
  have hu : G.val.BlockTriangular id := fun i j hij => h i j (ne_of_gt hij)
  have hl : G.val.BlockTriangular OrderDual.toDual := fun i j hij => h i j (ne_of_lt hij)
  let _ : Invertible G.val := Units.invertible G
  have e : (G⁻¹ : GL (Fin N) R).val = G.val⁻¹ := by
    rw [Matrix.inv_eq_left_inv]
    exact congrArg Units.val (inv_mul_cancel G)
  intro i j hij
  rw [e]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact Matrix.blockTriangular_inv_of_blockTriangular hl h1
  · exact Matrix.blockTriangular_inv_of_blockTriangular hu h1

def antidiagonalInvTranspose {N : ℕ} (G : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) : GL (Fin N) (AutomorphyLiftingStatement.Ql p) :=
  (AntidiagonalPermMatrix (AutomorphyLiftingStatement.Ql p) N)⁻¹ * ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ G * AntidiagonalPermMatrix (AutomorphyLiftingStatement.Ql p) N

theorem antidiagonalInvTranspose_apply {N : ℕ} (G : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) (i j : Fin N) :
    (antidiagonalInvTranspose G).val i j = (G⁻¹ : GL (Fin N) (AutomorphyLiftingStatement.Ql p)).val j.rev i.rev := by
  rw [antidiagonalInvTranspose, Units.val_mul, Units.val_mul, antidiagonalMatrix_conj_apply, ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom_val, Matrix.transpose_apply]

theorem antidiagonalInvTranspose_blockTriangular {N : ℕ} (G : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) (h : G.val.BlockTriangular id) :
    (antidiagonalInvTranspose G).val.BlockTriangular id := by
  intro i j hij
  rw [antidiagonalInvTranspose_apply]
  exact inv_upper G h (Fin.rev_lt_rev.2 hij)

theorem antidiagonalInvTranspose_diagonal {N : ℕ} (G : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) (h : ∀ i j, i ≠ j → G.val i j = 0) :
    ∀ i j, i ≠ j → (antidiagonalInvTranspose G).val i j = 0 := by
  intro i j hij
  rw [antidiagonalInvTranspose_apply]
  exact inv_diag G h _ _ (fun e => hij (Fin.rev_injective e).symm)

theorem prod_diag_antidiagonalInvTranspose_zpow {N : ℕ} (G : GL (Fin N) (AutomorphyLiftingStatement.Ql p)) (h : G.val.BlockTriangular id) (a : Fin N → ℤ) :
    ∏ i, (antidiagonalInvTranspose G).val i i ^ a i = ∏ i, G.val i i ^ (-a i.rev) := by
  have e1 : ∀ i, (antidiagonalInvTranspose G).val i i = (G.val i.rev i.rev)⁻¹ := by
    intro i
    rw [antidiagonalInvTranspose_apply]
    exact eq_inv_of_mul_eq_one_left (inv_diag_entry G h i.rev)
  rw [show (∏ i, (antidiagonalInvTranspose G).val i i ^ a i) = ∏ i, (G.val i.rev i.rev) ^ (-a i) from
    Finset.prod_congr rfl fun i _ => by rw [e1 i, inv_zpow']]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by rw [Fin.revPerm_apply, Fin.rev_rev])

theorem fac_j (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n))
    (P : Finset (Pl k)) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) (hpl : DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) ∈ P) (X : GL (Fin (l.d j)) ℂ)
    (hX : ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι (l.ξ j) (l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) X) :
    ∃ v φ : Fin (l.d j) → AutomorphyLiftingStatement.Ql p, (∀ r, ‖v r‖ ≤ 1) ∧ (∀ r, ‖φ r‖ ≤ 1) ∧ φ ⬝ᵥ v = 1 ∧
      (∀ g, Up (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) P g →
        ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) X (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g) *ᵥ v =
          (∏ i, glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (sg n ι P j) g i i ^ l.a (ι.toRingHom.comp (sg n ι P j)) i) • v) ∧
      (∀ g, IsDiagonalAboveP (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p g →
        φ ᵥ* ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) X (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g) =
          (∏ i, glAt (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) (sg n ι P j) g i i ^ l.a (ι.toRingHom.comp (sg n ι P j)) i) • φ) := by
  set τ := modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j) with hτ
  set M := ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) X with hMd
  obtain ⟨v0, φ0, hv0, hφ0, hφv0, hB, hD⟩ := factor ι (l.hw j) hX
  have hM : ∀ h, IsIntegralGL₂ h → ∀ r s, ‖M h r s‖ ≤ 1 := fun h hh r s => (hX h r s).2.1 hh
  have hιτ : ι.toRingHom.comp τ = (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j := by
    ext x; simp [hτ, modelPadicEmbeddingOfComplex]
  by_cases hc : DefiniteUnitaryGroup.placeOfEmbedding₄ τ ∈ P
  · have hsg : sg n ι P j = τ := if_pos hc
    rw [hsg] at hpl ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := conj_factor M hM v0 φ0 hv0 hφ0 hφv0 (CoordinateChangeAtEmbedding unr τ)⁻¹ (isIntegralGL_inv (integral_Ew unr τ))
    have hGm : ∀ g, ModelMatrixAtEmbedding τ g = (CoordinateChangeAtEmbedding unr τ)⁻¹ * FrameMatrixAtEmbedding unr so τ g * ((CoordinateChangeAtEmbedding unr τ)⁻¹)⁻¹ := fun g => by
      rw [inv_inv, Gm_split unr so]
    refine ⟨_, _, h1, h2, h3, fun g hg => ?_, fun g hg => ?_⟩
    · rw [hGm, hιτ, glAt_eq unr so]
      apply h4
      exact hB _ (upper_map _ _ (hg _ hpl (not_mem_frame_places unr so _)))
    · rw [hGm, hιτ, glAt_eq unr so]
      apply h5
      exact hD _ (diag_map _ _ (hg _ (prime_mem_plOf_asIdeal τ) (not_mem_frame_places unr so _)))
  · set σ := τ.comp (cj k) with hσ
    have hsg : sg n ι P j = σ := if_neg hc
    rw [hsg] at hpl ⊢
    have hτσ : τ = σ.comp (modelComplexConjRingHom k) := (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.conj_conj τ).symm
    set E := (ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ (CoordinateChangeAtEmbedding unr σ))⁻¹ * AntidiagonalPermMatrix (AutomorphyLiftingStatement.Ql p) (2 * n + 1) with hE
    have hEi : IsIntegralGL₂ E := isIntegralGL_mul (isIntegralGL_inv (isIntegralGL_invTranspose (integral_Ew unr σ))) integral_Wm
    obtain ⟨h1, h2, h3, h4, h5⟩ := conj_factor M hM v0 φ0 hv0 hφ0 hφv0 E hEi
    have hGm : ∀ g, ModelMatrixAtEmbedding τ g = E * antidiagonalInvTranspose (FrameMatrixAtEmbedding unr so σ g) * E⁻¹ := fun g => by
      rw [hτσ, ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.Gm_conj, Gm_split unr so, map_mul, map_mul, map_inv, hE, antidiagonalInvTranspose]
      group
    have hισ : ι.toRingHom.comp σ = NumberField.ComplexEmbedding.conjugate ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j) := by
      ext x
      simp [hσ, hτ, modelPadicEmbeddingOfComplex, cj, modelComplexConjRingHom, IsCMField.complexEmbedding_complexConj]
    have hexp : ∀ g, (FrameMatrixAtEmbedding unr so σ g).val.BlockTriangular id →
        ∏ i, (antidiagonalInvTranspose (FrameMatrixAtEmbedding unr so σ g)).val i i ^ l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j) i =
          ∏ i, (FrameMatrixAtEmbedding unr so σ g).val i i ^ l.a (ι.toRingHom.comp σ) i := by
      intro g hg
      rw [prod_diag_antidiagonalInvTranspose_zpow _ hg, hισ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [l.cj]
    refine ⟨_, _, h1, h2, h3, fun g hg => ?_, fun g hg => ?_⟩
    · have hu := upper_map (modelCompletionExtension σ) _ (hg _ hpl (not_mem_frame_places unr so _))
      rw [hGm, glAt_eq unr so, ← hexp g hu]
      exact h4 _ _ (hB _ (antidiagonalInvTranspose_blockTriangular _ hu))
    · have hdg := diag_map (modelCompletionExtension σ) _ (hg _ (prime_mem_plOf_asIdeal σ) (not_mem_frame_places unr so _))
      have hu : (FrameMatrixAtEmbedding unr so σ g).val.BlockTriangular id := fun i j hij => hdg i j (ne_of_gt hij)
      rw [hGm, glAt_eq unr so, ← hexp g hu]
      exact h5 _ _ (hD _ (antidiagonalInvTranspose_diagonal _ hdg))
end fac

section tens
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

def xi0 (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) {dξ : ℕ}
    (e : Fin dξ ≃ (∀ j, Fin (l.d j))) : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p) :=
  (Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) ((eIdx l).trans e.symm)).toMonoidHom.comp (xiP ι l X)

theorem modelCoefficientRep_apply (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) {dξ : ℕ}
    (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (r s : Fin dξ) :
    xi0 ι l X e g r s = ∏ j, ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) (X j) (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g) (e r j) (e s j) := by
  show xiP ι l X g (((eIdx l).trans e.symm).symm r) (((eIdx l).trans e.symm).symm s) = _
  rw [ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelPadicCoefficientRep_apply]
  simp

theorem tensor_eig {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (d j)))
    (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (AutomorphyLiftingStatement.Ql p)) (v : ∀ j, Fin (d j) → AutomorphyLiftingStatement.Ql p) (c : J → AutomorphyLiftingStatement.Ql p)
    (h : ∀ j, A j *ᵥ v j = c j • v j) :
    (fun r s : Fin dξ => ∏ j, A j (e r j) (e s j)) *ᵥ (fun r => ∏ j, v j (e r j)) =
      (∏ j, c j) • (fun r => ∏ j, v j (e r j)) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  have : ∀ x : ∀ j, Fin (d j), (∏ j, A j (e r j) (x j)) * ∏ j, v j (x j) = ∏ j, A j (e r j) (x j) * v j (x j) :=
    fun x => (Finset.prod_mul_distrib).symm
  simp_rw [this]
  rw [← Fintype.prod_sum (fun j c => A j (e r j) c * v j c), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrFun (h j) (e r j)

theorem tensor_eig' {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (d j)))
    (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (AutomorphyLiftingStatement.Ql p)) (v : ∀ j, Fin (d j) → AutomorphyLiftingStatement.Ql p) (c : J → AutomorphyLiftingStatement.Ql p)
    (h : ∀ j, v j ᵥ* A j = c j • v j) :
    (fun r => ∏ j, v j (e r j)) ᵥ* (fun r s : Fin dξ => ∏ j, A j (e r j) (e s j)) =
      (∏ j, c j) • (fun r => ∏ j, v j (e r j)) := by
  funext s
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  have : ∀ x : ∀ j, Fin (d j), (∏ j, v j (x j)) * (∏ j, A j (x j) (e s j)) = ∏ j, v j (x j) * A j (x j) (e s j) :=
    fun x => (Finset.prod_mul_distrib).symm
  simp_rw [this]
  rw [← Fintype.prod_sum (fun j c => v j c * A j c (e s j)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrFun (h j) (e s j)

theorem tensor_dot' {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (d j)))
    (φ v : ∀ j, Fin (d j) → AutomorphyLiftingStatement.Ql p) :
    (fun r => ∏ j, φ j (e r j)) ⬝ᵥ (fun r => ∏ j, v j (e r j)) = ∏ j, φ j ⬝ᵥ v j := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j c => φ j c * v j c)]

theorem tensor_le {J : Type} [Fintype J] {d : J → ℕ} {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (d j)))
    (v : ∀ j, Fin (d j) → AutomorphyLiftingStatement.Ql p) (h : ∀ j r, ‖v j r‖ ≤ 1) (r : Fin dξ) : ‖∏ j, v j (e r j)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => h j _
end tens

section wa
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem entry_le_of_near {d : ℕ} (A : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (h : ∀ a b, ‖A a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ < 1)
    (a b : Fin d) : ‖A a b‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have := IsUltrametricDist.norm_add_le_max (A a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b)
    ((1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b)
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h a b).le h1)

theorem hom_eq_of_weak_approximation {d : ℕ}
    (hwa : ∀ (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (V : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))), V ∈ nhds 1 →
      ∃ (γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (h h' : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)), h ∈ V ∧
        (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w h'.1 = 1) ∧ g = rationalUnitaryInclusion γ * h * h')
    (F1 F2 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (c1 : Continuous fun g => F1 g)
    (c2 : Continuous fun g => F2 g) (hrat : ∀ γ, F1 (rationalUnitaryInclusion γ) = F2 (rationalUnitaryInclusion γ))
    (hoff1 : ∀ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w h.1 = 1) → F1 h = 1)
    (hoff2 : ∀ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w h.1 = 1) → F2 h = 1)
    (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : F1 g = F2 g := by
  ext r s
  by_contra hne
  set δ := ‖F1 g r s - F2 g r s‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set C : ℝ := 1 + ∑ a, ∑ b, ‖F1 g a b‖ with hC
  have hC1 : 1 ≤ C := by
    rw [hC]; linarith [Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => norm_nonneg (F1 g a b)))]
  have hCe : ∀ a b, ‖F1 g a b‖ ≤ C := by
    intro a b
    have h1 : ‖F1 g a b‖ ≤ ∑ b, ‖F1 g a b‖ :=
      Finset.single_le_sum (f := fun b => ‖F1 g a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b, ‖F1 g a b‖ ≤ ∑ a, ∑ b, ‖F1 g a b‖ :=
      Finset.single_le_sum (f := fun a => ∑ b, ‖F1 g a b‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    rw [hC]; linarith
  have hC0 : 0 < C := by linarith
  set V : Set (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := ⋂ a, ⋂ b,
    ({h | ‖F1 h⁻¹ a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ < 1} ∩ {h | ‖F1 h a b - F2 h a b‖ < δ / (2 * C)})
    with hV
  have hVo : IsOpen V := by
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
    · have hc : Continuous fun h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) => F1 h⁻¹ := c1.comp continuous_inv
      have : Continuous fun h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) => ‖F1 h⁻¹ a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ := by
        fun_prop
      exact isOpen_lt this continuous_const
    · have : Continuous fun h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) => ‖F1 h a b - F2 h a b‖ := by fun_prop
      exact isOpen_lt this continuous_const
  have hV1 : (1 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) ∈ V := by
    refine Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun b => ⟨?_, ?_⟩
    · show ‖F1 (1 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))⁻¹ a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ < 1
      rw [inv_one, map_one, sub_self, norm_zero]
      exact one_pos
    · show ‖F1 1 a b - F2 1 a b‖ < δ / (2 * C)
      rw [map_one, map_one, sub_self, norm_zero]
      exact div_pos hδ0 (by linarith)
  obtain ⟨γ, h, h', hhV0, hh', hg⟩ := hwa g V (hVo.mem_nhds hV1)
  have hhV : (∀ a b, ‖F1 h⁻¹ a b - (1 : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) a b‖ < 1) ∧
      ∀ a b, ‖F1 h a b - F2 h a b‖ < δ / (2 * C) := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · exact ((Set.mem_iInter.1 (Set.mem_iInter.1 hhV0 a) b)).1
    · exact ((Set.mem_iInter.1 (Set.mem_iInter.1 hhV0 a) b)).2
  have hh'i : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w (h'⁻¹).1 = 1 := by
    intro w hw
    rw [show (h'⁻¹).1 = (h'.1)⁻¹ from rfl, map_inv, hh' w hw, inv_one]
  have e1 : F1 g = F1 (rationalUnitaryInclusion γ) * F1 h := by rw [hg, map_mul, map_mul, hoff1 h' hh', Matrix.mul_one]
  have e2 : F2 g = F1 (rationalUnitaryInclusion γ) * F2 h := by rw [hg, map_mul, map_mul, hoff2 h' hh', Matrix.mul_one, hrat]
  have e3 : F1 (rationalUnitaryInclusion γ) = F1 g * F1 h⁻¹ := by
    rw [e1, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  have hγle : ∀ a b, ‖F1 (rationalUnitaryInclusion γ) a b‖ ≤ C := by
    intro a b
    rw [e3, Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0.le
    intro m _
    rw [norm_mul]
    exact (mul_le_mul (hCe a m) (entry_le_of_near _ hhV.1 m b) (norm_nonneg _) hC0.le).trans (le_of_eq (mul_one C))
  have key : F1 g r s - F2 g r s = ∑ m, F1 (rationalUnitaryInclusion γ) r m * (F1 h m s - F2 h m s) := by
    rw [e1, e2, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hlt' : ‖∑ m, F1 (rationalUnitaryInclusion γ) r m * (F1 h m s - F2 h m s)‖ ≤ δ / 2 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith)
    intro m _
    rw [norm_mul]
    calc ‖F1 (rationalUnitaryInclusion γ) r m‖ * ‖F1 h m s - F2 h m s‖ ≤ C * (δ / (2 * C)) :=
          mul_le_mul (hγle r m) (hhV.2 m s).le (norm_nonneg _) hC0.le
      _ = δ / 2 := by field_simp
  have hlt : δ ≤ δ / 2 := by
    calc δ = ‖F1 g r s - F2 g r s‖ := hδ
      _ = ‖∑ m, F1 (rationalUnitaryInclusion γ) r m * (F1 h m s - F2 h m s)‖ := by rw [key]
      _ ≤ δ / 2 := hlt'
  linarith
end wa

section conj
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

def ModelChangeOfBasis (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Wc : GL (∀ j, Fin (l.d j)) ℂ) : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p) :=
  Units.map (Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) e.symm).toMonoidHom
    (Units.map (ι.symm.toRingHom.mapMatrix).toMonoidHom Wc)

def Rι (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j))) :
    Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p) →+* Matrix (∀ j, Fin (l.d j)) (∀ j, Fin (l.d j)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toRingHom.comp ι.toRingHom.mapMatrix

theorem Rι_apply (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (M : Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) : Rι ι l e M = Matrix.reindex e e (M.map ι) := rfl

theorem Rι_inj (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j))) :
    Function.Injective (Rι ι l e) := by
  intro A B h
  rw [Rι_apply, Rι_apply] at h
  ext r s
  have := congrFun (congrFun h (e r)) (e s)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.map_apply] at this
  exact ι.injective this

theorem Rι_modelChangeOfBasis (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Wc : GL (∀ j, Fin (l.d j)) ℂ) : Rι ι l e (ModelChangeOfBasis ι l e Wc).val = Wc.val := by
  ext r s
  simp [Rι_apply, ModelChangeOfBasis, Matrix.reindex_apply]

theorem Rι_modelChangeOfBasis_inv (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) {dξ : ℕ} (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Wc : GL (∀ j, Fin (l.d j)) ℂ) : Rι ι l e ((ModelChangeOfBasis ι l e Wc)⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val = (Wc⁻¹ : GL _ ℂ).val := by
  rw [ModelChangeOfBasis, ← map_inv, ← map_inv]
  ext r s
  simp [Rι_apply, Matrix.reindex_apply]

theorem complexify_modelCoefficientRep (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) {dξ : ℕ}
    (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    Rι ι l e (xi0 ι l X e g) = Matrix.reindex (eIdx l) (eIdx l) ((xiP ι l X g).map ι) := by
  ext r s
  simp [Rι_apply, xi0, Matrix.reindex_apply]

theorem rat_agree (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) {dξ : ℕ}
    (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p))
    (Y Y0 : GL (∀ j, Fin (l.d j)) ℂ)
    (hξ : ∀ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), Y.val * Matrix.reindex e e ((ξ (rationalUnitaryInclusion γ)).map ι) = l.ρ γ * Y.val)
    (h0 : ∀ γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), Y0.val * Matrix.reindex (eIdx l) (eIdx l) ((xiP ι l X (rationalUnitaryInclusion γ)).map ι) = l.ρ γ * Y0.val)
    (γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    ξ (rationalUnitaryInclusion γ) = (ModelChangeOfBasis ι l e (Y⁻¹ * Y0)).val * xi0 ι l X e (rationalUnitaryInclusion γ) * (ModelChangeOfBasis ι l e (Y⁻¹ * Y0))⁻¹.val := by
  apply Rι_inj ι l e
  rw [map_mul, map_mul, Rι_modelChangeOfBasis, Rι_modelChangeOfBasis_inv, complexify_modelCoefficientRep]
  have a1 : Rι ι l e (ξ (rationalUnitaryInclusion γ)) = (Y⁻¹ : GL _ ℂ).val * l.ρ γ * Y.val := by
    rw [Rι_apply, Matrix.mul_assoc, ← hξ γ, ← Matrix.mul_assoc, show (Y⁻¹ : GL _ ℂ).val * Y.val = 1 from by simp,
      Matrix.one_mul]
  have a2 : Matrix.reindex (eIdx l) (eIdx l) ((xiP ι l X (rationalUnitaryInclusion γ)).map ι) = (Y0⁻¹ : GL _ ℂ).val * l.ρ γ * Y0.val := by
    rw [Matrix.mul_assoc, ← h0 γ, ← Matrix.mul_assoc, show (Y0⁻¹ : GL _ ℂ).val * Y0.val = 1 from by simp,
      Matrix.one_mul]
  rw [a1, a2]
  simp only [mul_inv_rev, Units.val_mul]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc Y0.val, show Y0.val * (Y0⁻¹ : GL _ ℂ).val = 1 from by simp, Matrix.one_mul,
    ← Matrix.mul_assoc Y0.val, show Y0.val * (Y0⁻¹ : GL _ ℂ).val = 1 from by simp, Matrix.one_mul, inv_inv]
end conj

section final
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n p : ℕ} [hp : Fact p.Prime]

theorem auxElement_mem (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {W₀ P : Finset (Pl k)} (hP : IsHalf p W₀ P) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) :
    DefiniteUnitaryGroup.placeOfEmbedding₄ (sg n ι P j) ∈ P := by
  unfold sg
  split_ifs with h
  · exact h
  · rcases hP.tot _ (prime_mem_plOf_asIdeal _) with h1 | h1
    · exact absurd h1 h
    · rw [show cj k = (IsCMField.complexConj k).toRingEquiv.toRingHom from rfl, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj]
      exact h1

theorem integral_Gg_of_mem_level (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (σ : k →+* AutomorphyLiftingStatement.Ql p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))
    (hg : prW (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) g.1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)) : IsIntegralGL₂ (FrameMatrixAtEmbedding unr so σ g) :=
  ArtinGaloisProofs.CoefficientPlaceEmbedding.int_integralGLSubgroup (modelCompletionExtension σ) (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.valued_le_one_iff_norm_modelCompletionExtension_le_one σ) _
    (((UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K_spl _ (not_mem_frame_places unr so _) _).1 hg)


theorem modelCoefficientRep_integral_on_double_coset (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ)
    (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ : Finset (Pl k)) (E : LocalLiftingRing.Cf p) (X : ∀ j, GL (Fin (l.d j)) ℂ) {dξ : ℕ}
    (e : Fin dξ ≃ (∀ j, Fin (l.d j))) (Y0 : GL (∀ j, Fin (l.d j)) ℂ)
    (h0 : ArtinAllFieldsProofs.EligibleFormCount.Count.IsPadicCoefficientSystem unr so ι κ l W₀ E (xiP ι l X) (eIdx l) Y0) :
    ∀ w ∈ W₀, ∀ (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (i : ℕ), i ≤ 2 * n + 1 → ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)),
      ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), ∀ r s,
        ‖sc (p := p) n κ W₀ w i * xi0 ι l X e (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw
          (x * (UnitaryTraceFormula.tk w (2 * n + 1) i)⁻¹ * y)) r s‖ ≤ 1 := by
  intro w hw hw' i hi x hx y hy r s
  have h1 := h0.w0 w hw hw' i hi x hx y hy ((eIdx l).symm (e r)) ((eIdx l).symm (e s))
  have h2 := ArtinGaloisProofs.CoefficientPlaceEmbedding.mem_Ol'.1 h1.2
  unfold sc
  rw [if_pos hw]
  exact h2

set_option maxHeartbeats 1600000 in
theorem exists_coefficient_model (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1)) (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ)
    (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (W₀ P : Finset (Pl k)) (E : LocalLiftingRing.Cf p) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (e : Fin dξ ≃ (∀ j, Fin (l.d j)))
    (Y : GL (∀ j, Fin (l.d j)) ℂ) (hwa : WaP) (hn : 1 ≤ n) (hκ : 0 < κ)
    (hsplit : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w)
    (hwt : ∀ τ j, ArtinAllFieldsProofs.EligibleFormCount.Count.LiesOverPlaceIn ι W₀ τ → l.a τ j = ((κ : ℤ) - 1) * ((n : ℤ) - j.val))
    (hW0 : ∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal)
    (hco : ArtinAllFieldsProofs.EligibleFormCount.Count.IsPadicCoefficientSystem unr so ι κ l W₀ E ξ e Y) (hP : IsHalf p W₀ P)
    (hC1 : ∀ g, Up (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) P g → IsIntegralAboveP₂ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) p g →
      ‖chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P g - 1‖ < 1)
    (hC2 : ∀ w ∈ W₀, ∀ (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
      ‖chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b)‖ =
        ∏ j : Fin (2 * n + 1), ‖b.val j j‖ ^ (((κ : ℤ) - 1) * ((n : ℤ) - j.val)))
    (hC3 : ∀ w ∈ W₀, ∀ (hw : w ∉ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (b : GLv (Fin (2 * n + 1)) w), b.val.BlockTriangular id →
      ∃ c : ℚ_[p], chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) w hw b) =
        algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) c) :
    Nonempty (IntegralHighestWeightModel (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) κ W₀ P ξ) := by
  have hXex : ∀ j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I, ∃ X : GL (Fin (l.d j)) ℂ, ArtinGaloisProofs.CoefficientPlaceEmbedding.WeylLatticeCondition ι (l.ξ j) (l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) X :=
    fun j => ArtinGalois.UnitaryFormCount.weylLat_holds p (2 * n + 1) (l.d j) ι (l.a ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) (l.ξ j) (l.hw j)
  choose X hX using hXex
  obtain ⟨E0, Y0, h0⟩ : ∃ (E0 : LocalLiftingRing.Cf p) (Y0 : GL (∀ j, Fin (l.d j)) ℂ),
      ArtinAllFieldsProofs.EligibleFormCount.Count.IsPadicCoefficientSystem unr so ι κ l W₀ E0 (xiP ι l X) (eIdx l) Y0 :=
    ⟨_, _, ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelExplicitCoefficientSystem_spec unr so ι κ l W₀ hκ hwt hsplit hW0 X hX⟩
  have hfac := fun j => fac_j unr so ι l P j (auxElement_mem ι hP j) (X j) (hX j)
  choose vj φj hvj hφj hφvj hBj hDj using hfac
  let ξ0 := xi0 ι l X e
  have hξ0e : ∀ g, ξ0 g = fun r s => ∏ j, ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) (X j) (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g) (e r j) (e s j) :=
    fun g => funext fun r => funext fun s => modelCoefficientRep_apply ι l X e g r s
  let Zm := ModelChangeOfBasis ι l e (Y⁻¹ * Y0)
  have hgen : ∀ (f' : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix _ _ (AutomorphyLiftingStatement.Ql p)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)),
      (Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) ((eIdx l).trans e.symm)).toMonoidHom.comp f' g =
        Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) ((eIdx l).trans e.symm) (f' g) := fun _ _ => rfl
  have hx : ∀ g, ξ0 g = Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) ((eIdx l).trans e.symm) (xiP ι l X g) :=
    fun g => hgen (xiP ι l X) g
  have hZ1 : Zm.val * (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val = 1 := Units.mul_inv Zm
  have hZ2 : (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val * Zm.val = 1 := Units.inv_mul Zm
  let F2 : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p) :=
    { toFun := fun g => Zm.val * ξ0 g * (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val
      map_one' := by rw [map_one ξ0, Matrix.mul_one, hZ1]
      map_mul' := fun a b => by
        rw [map_mul ξ0]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val) Zm.val, hZ2, Matrix.one_mul] }
  have hcont0 : Continuous fun g => ξ0 g := by
    have hc := ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.continuous_modelPadicCoefficientRep so ι l X
    simp only [hx, Matrix.coe_reindexAlgEquiv]
    exact (Continuous.matrix_reindex hc _ _)
  have hconj : ∀ g, ξ g = Zm.val * ξ0 g * (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val := by
    intro g
    refine hom_eq_of_weak_approximation (hwa k n p hn hsplit) ξ F2 hco.cont ?_ ?_ ?_ ?_ g
    · show Continuous fun g => Zm.val * ξ0 g * (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val
      exact (continuous_const.matrix_mul hcont0).matrix_mul continuous_const
    · intro γ
      exact rat_agree ι l X e ξ Y Y0 hco.rat h0.rat γ
    · exact hco.coefficientTrivialAwayFromP
    · intro h hh
      show Zm.val * ξ0 h * (Zm⁻¹ : GL (Fin dξ) (AutomorphyLiftingStatement.Ql p)).val = 1
      have : xiP ι l X h = 1 := h0.coefficientTrivialAwayFromP h hh
      rw [hx, this, map_one (Matrix.reindexAlgEquiv (AutomorphyLiftingStatement.Ql p) (AutomorphyLiftingStatement.Ql p) ((eIdx l).trans e.symm)), Matrix.mul_one, hZ1]
  let v : Fin dξ → AutomorphyLiftingStatement.Ql p := fun r => ∏ j, vj j (e r j)
  let φ : Fin dξ → AutomorphyLiftingStatement.Ql p := fun r => ∏ j, φj j (e r j)
  refine ⟨⟨Zm, ξ0, v, φ, chi (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so) ι l P, hconj, ?_, ?_, fun r => tensor_le e vj hvj r,
    fun r => tensor_le e φj hφj r, ?_, ?_, ?_, hC1, hC2, hC3⟩⟩
  · intro g hg r s
    rw [hξ0e, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have hint : IsIntegralGL₂ (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g) := by
      rw [Gm_split unr so]
      exact isIntegralGL_mul (isIntegralGL_mul (isIntegralGL_inv (integral_Ew unr _)) (integral_Gg_of_mem_level unr so _ g (hg _ (prime_mem_plOf_asIdeal _)))) (integral_Ew unr _)
    exact (hX j _ _ _).2.1 hint
  · exact modelCoefficientRep_integral_on_double_coset unr so ι κ l W₀ _ X e Y0 h0
  · exact (tensor_dot' e φj vj).trans (Finset.prod_eq_one fun j _ => hφvj j)
  · intro g hg
    rw [hξ0e g]
    exact tensor_eig e _ vj _ fun j => hBj j g hg
  · intro g hg
    rw [hξ0e g]
    exact tensor_eig' e _ φj _ fun j => hDj j g hg
end final

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel
