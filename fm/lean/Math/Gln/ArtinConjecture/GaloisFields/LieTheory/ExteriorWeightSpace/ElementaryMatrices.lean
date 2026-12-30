import Gln.ArtinConjecture.GaloisFields.LieTheory.ExteriorWeightSpace.ExteriorPairDerivation
import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.HighestWeight
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam exteriorPower

variable {B : Base} (D : Datum B)

theorem conjEmbedding_conjEmbedding_self (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem conjEmbedding_ne₃ (ι : D.K →+* ℂ) : cj D ι ≠ ι := by
  intro h
  let e : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal e
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have := congrArg (fun f : D.K →+* ℂ => f (IntermediateField.inclusion D.hEK x)) h
  simpa [cj, e, NumberField.ComplexEmbedding.conjugate_coe_eq] using this

theorem conjEmbedding_inj {ι ι' : D.K →+* ℂ} (h : cj D ι = cj D ι') : ι = ι' := by
  rw [← conjEmbedding_conjEmbedding_self D ι, h, conjEmbedding_conjEmbedding_self]

theorem not_phi_conj_of_phi (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (h : Phi D j ι) : ¬ Phi D j (cj D ι) := by
  intro h'
  let e : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal e
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have h1 := h (IntermediateField.inclusion D.hEK x) (by simp)
  have h2 := h' (IntermediateField.inclusion D.hEK x) (by simp)
  have : (starRingEnd ℂ) (ι (IntermediateField.inclusion D.hEK x)) = ι (IntermediateField.inclusion D.hEK x) := by
    have h3 : cj D ι (IntermediateField.inclusion D.hEK x) = ι (IntermediateField.inclusion D.hEK x) := by
      rw [h1, h2]
    simpa [cj] using h3
  simpa [e, NumberField.ComplexEmbedding.conjugate_coe_eq] using this

theorem phi_or (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (h : ¬ Phi D j ι) : Phi D j (cj D ι) := by
  let e1 : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  let e2 : B.E →+* ℂ := (starRingEnd ℂ).comp e1
  let e3 : B.E →+* ℂ := j.comp (algebraMap B.E DworkFamily.St.Qb)
  have hin : ∀ (x : D.K) (hx : (x : DworkFamily.St.Qb) ∈ B.E),
      (IntermediateField.inclusion D.hEK ⟨(x : DworkFamily.St.Qb), hx⟩ : D.K) = x := fun x hx => rfl
  have h12 : e1 ≠ e2 := by
    intro h'
    apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal e1
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext x
    have := congrArg (fun f : B.E →+* ℂ => f x) h'
    simpa [e2, NumberField.ComplexEmbedding.conjugate_coe_eq] using this.symm
  have h13 : e1 ≠ e3 := by
    intro h'
    apply h
    intro x hx
    have := congrArg (fun f : B.E →+* ℂ => f ⟨(x : DworkFamily.St.Qb), hx⟩) h'
    simp only [e1, e3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hin] at this
    exact this
  have hcard : Fintype.card (B.E →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card]; exact B.dE
  have h23 : e2 = e3 := by
    by_contra h23
    have : 2 < Fintype.card (B.E →+* ℂ) := Fintype.two_lt_card_iff.2 ⟨e1, e2, e3, h12, h13, h23⟩
    omega
  intro x hx
  have := congrArg (fun f : B.E →+* ℂ => f ⟨(x : DworkFamily.St.Qb), hx⟩) h23
  simp only [e1, e2, e3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hin] at this
  simpa [cj] using this

theorem torusLie_conjEmbedding_eq_neg (t : T0 D) (ι : D.K →+* ℂ) :
    (t : (D.K →+* ℂ) → Fin D.N → ℂ) (cj D ι) = -(t : (D.K →+* ℂ) → Fin D.N → ℂ) ι := by
  have h := congrFun (LinearMap.mem_ker.1 t.2) ι
  simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

abbrev ComplexSquareMatrix₄ : Type := Matrix (Fin D.N) (Fin D.N) ℂ

def P (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) : ComplexLieAlgebraCoordinates D :=
  fun ι => if ι = ι0 then A else if ι = cj D ι0 then A' else 0

theorem P_self (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) : P D ι0 A A' ι0 = A := by simp [P]

theorem pairMatrix_conjEmbedding (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) : P D ι0 A A' (cj D ι0) = A' := by
  simp [P, conjEmbedding_ne₃ D ι0]

theorem P_ne (ι0 ι : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) (h1 : ι ≠ ι0) (h2 : ι ≠ cj D ι0) : P D ι0 A A' ι = 0 := by
  simp [P, h1, h2]

theorem mul_P (Y : ComplexLieAlgebraCoordinates D) (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) :
    Y * P D ι0 A A' = P D ι0 (Y ι0 * A) (Y (cj D ι0) * A') := by
  funext ι
  simp only [P, Pi.mul_apply]
  split_ifs with h1 h2 <;> subst_vars <;> simp

theorem P_mul (Y : ComplexLieAlgebraCoordinates D) (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) :
    P D ι0 A A' * Y = P D ι0 (A * Y ι0) (A' * Y (cj D ι0)) := by
  funext ι
  simp only [P, Pi.mul_apply]
  split_ifs with h1 h2 <;> subst_vars <;> simp

theorem P_sub (ι0 : D.K →+* ℂ) (A A' C C' : ComplexSquareMatrix₄ D) :
    P D ι0 A A' - P D ι0 C C' = P D ι0 (A - C) (A' - C') := by
  funext ι
  simp only [P, Pi.sub_apply]
  split_ifs <;> simp

theorem P_smul (c : ℂ) (ι0 : D.K →+* ℂ) (A A' : ComplexSquareMatrix₄ D) : c • P D ι0 A A' = P D ι0 (c • A) (c • A') := by
  funext ι
  simp only [P, Pi.smul_apply]
  split_ifs <;> simp

theorem P_zero (ι0 : D.K →+* ℂ) : P D ι0 (0 : ComplexSquareMatrix₄ D) 0 = 0 := by
  funext ι; simp [P]

def adX (X : ComplexLieAlgebraCoordinates D) : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem adLie_apply (X Y : ComplexLieAlgebraCoordinates D) : adX D X Y = X * Y - Y * X := rfl

theorem adLie_sub (X X' : ComplexLieAlgebraCoordinates D) : adX D (X - X') = adX D X - adX D X' := by
  refine LinearMap.ext fun Y => ?_; simp only [adLie_apply, LinearMap.sub_apply]; noncomm_ring

theorem adLie_smul (c : ℂ) (X : ComplexLieAlgebraCoordinates D) : adX D (c • X) = c • adX D X := by
  refine LinearMap.ext fun Y => ?_; simp only [adLie_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem adLie_zero : adX D 0 = 0 := by
  refine LinearMap.ext fun Y => ?_; simp [adLie_apply]

theorem adLie_bracket (X F : ComplexLieAlgebraCoordinates D) : adX D (X * F - F * X) = adX D X ∘ₗ adX D F - adX D F ∘ₗ adX D X := by
  refine LinearMap.ext fun Y => ?_; simp only [adLie_apply, LinearMap.sub_apply, LinearMap.comp_apply]; noncomm_ring

def gE (ι0 : D.K →+* ℂ) (a b : Fin D.N) : ComplexLieAlgebraCoordinates D := P D ι0 (Matrix.single a b 1) (Matrix.single a b 1)

theorem rootVector_eq_pair_single (j : DworkFamily.St.Qb →+* ℂ) (q : PositiveRootIndex₂ D j) :
    rv D j q = P D q.1.1 (Matrix.single q.1.2.1 q.1.2.2 1) (-Matrix.single q.1.2.1 q.1.2.2 1) := rfl

theorem P_mul_P_ne (j : DworkFamily.St.Qb →+* ℂ) (ι0 ι1 : D.K →+* ℂ) (h0 : Phi D j ι0) (h1 : Phi D j ι1)
    (hne : ι1 ≠ ι0) (A A' C C' : ComplexSquareMatrix₄ D) : P D ι0 A A' * P D ι1 C C' = 0 := by
  rw [mul_P]
  have ha : P D ι0 A A' ι1 = 0 := P_ne D ι0 ι1 A A' hne (fun h => not_phi_conj_of_phi D j ι0 h0 (h ▸ h1))
  have hb : P D ι0 A A' (cj D ι1) = 0 := P_ne D ι0 (cj D ι1) A A' (fun h => not_phi_conj_of_phi D j ι1 h1 (h ▸ h0))
    (fun h => hne (conjEmbedding_inj D h))
  rw [ha, hb, zero_mul, zero_mul, P_zero]

theorem single_mul_diag (a b : Fin D.N) (x : Fin D.N → ℂ) :
    Matrix.single a b (1 : ℂ) * Matrix.diagonal x = x b • Matrix.single a b (1 : ℂ) := by
  ext i k
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rw [h.2]; try ring
  · ring

theorem diag_mul_single (a b : Fin D.N) (x : Fin D.N → ℂ) :
    Matrix.diagonal x * Matrix.single a b (1 : ℂ) = x a • Matrix.single a b (1 : ℂ) := by
  ext i k
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]; try ring
  · ring

theorem single_mul_single' (a b c d : Fin D.N) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

end ArtinGaloisProofs.ExteriorPowerWeights
