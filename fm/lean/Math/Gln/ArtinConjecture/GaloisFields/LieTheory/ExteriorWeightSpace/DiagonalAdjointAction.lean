import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.LieAlgebraStability
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B)

theorem adjointAction_apply_embedding (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (Y : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) :
    adL D k Y ι = (k ι : ComplexSquareMatrix₄ D) * Y ι * (((k ι)⁻¹ : GL (Fin D.N) ℂ) : ComplexSquareMatrix₄ D) := rfl

theorem adjointAction_mul_eq_comp (k k' : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : adL D (k * k') = adL D k ∘ₗ adL D k' := by
  refine LinearMap.ext fun Y => ?_
  funext ι
  simp only [LinearMap.comp_apply, adjointAction_apply_embedding, Pi.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc]

theorem adjointAction_one_eq_id : adL D 1 = LinearMap.id := by
  refine LinearMap.ext fun Y => ?_
  funext ι
  simp [adjointAction_apply_embedding]

theorem adjointAction_comp_adLie (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (F : ComplexLieAlgebraCoordinates D) :
    adL D k ∘ₗ adX D F = adX D (adL D k F) ∘ₗ adL D k := by
  refine LinearMap.ext fun Y => ?_
  funext ι
  simp only [LinearMap.comp_apply, adLie_apply, adjointAction_apply_embedding, Pi.sub_apply, Pi.mul_apply]
  have h : (((k ι)⁻¹ : GL (Fin D.N) ℂ) : ComplexSquareMatrix₄ D) * (k ι : ComplexSquareMatrix₄ D) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set K := (k ι : ComplexSquareMatrix₄ D)
  set Ki := (((k ι)⁻¹ : GL (Fin D.N) ℂ) : ComplexSquareMatrix₄ D)
  calc K * (F ι * Y ι - Y ι * F ι) * Ki = K * F ι * (Ki * K) * Y ι * Ki - K * Y ι * (Ki * K) * F ι * Ki := by
        rw [h]; noncomm_ring
    _ = _ := by noncomm_ring

def IsConjInvariantDiagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) : Prop :=
  (∀ ι, (k ι : ComplexSquareMatrix₄ D) = Matrix.diagonal (δ ι) ∧
    (((k ι)⁻¹ : GL (Fin D.N) ℂ) : ComplexSquareMatrix₄ D) = Matrix.diagonal (fun a => (δ ι a)⁻¹)) ∧
  (∀ ι, δ (cj D ι) = δ ι) ∧ ∀ ι a, δ ι a ≠ 0

theorem conj_single (x y : Fin D.N → ℂ) (a b : Fin D.N) :
    Matrix.diagonal x * Matrix.single a b (1 : ℂ) * Matrix.diagonal y = (x a * y b) • Matrix.single a b (1 : ℂ) := by
  rw [diag_mul_single, Matrix.smul_mul, single_mul_diag, smul_smul]

theorem adjointAction_pairMatrix_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ)
    (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) :
    adL D k (P D ι0 A A') = P D ι0 (Matrix.diagonal (δ ι0) * A * Matrix.diagonal (fun a => (δ ι0 a)⁻¹))
      (Matrix.diagonal (δ ι0) * A' * Matrix.diagonal (fun a => (δ ι0 a)⁻¹)) := by
  funext ι
  rw [adjointAction_apply_embedding, (hk.1 ι).1, (hk.1 ι).2]
  simp only [P]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rw [hk.2.1]
  · simp

theorem adjointAction_elementary_of_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ)
    (ι0 : D.K →+* ℂ) (a b : Fin D.N) :
    adL D k (gE D ι0 a b) = (δ ι0 a * (δ ι0 b)⁻¹) • gE D ι0 a b := by
  unfold gE
  rw [adjointAction_pairMatrix_diagonal D k δ hk, conj_single, P_smul]

theorem adjointAction_rootVector_of_diagonal (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ)
    (hk : IsConjInvariantDiagonal D k δ) (q : PositiveRootIndex₂ D j) :
    adL D k (rv D j q) = (δ q.1.1 q.1.2.1 * (δ q.1.1 q.1.2.2)⁻¹) • rv D j q := by
  rw [rootVector_eq_pair_single, adjointAction_pairMatrix_diagonal D k δ hk, conj_single, mul_neg, neg_mul, conj_single, P_smul, smul_neg]

theorem adjointAction_diagonal_of_diagonal (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (δ : (D.K →+* ℂ) → Fin D.N → ℂ) (hk : IsConjInvariantDiagonal D k δ)
    (t : T0 D) : adL D k (dg D t) = dg D t := by
  funext ι
  rw [adjointAction_apply_embedding, (hk.1 ι).1, (hk.1 ι).2]
  simp only [dg, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  field_simp [hk.2.2 ι a]

end ArtinGaloisProofs.ExteriorPowerWeights
