import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.DerivativeLinearity
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem rl_Y1_eq_skewHermitian_part (A : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) : rl D j (Y1 D j A) ι = (1 / 2 : ℂ) • (A ι - (A (cj D ι))ᴴ) := by
  by_cases hp : Phi D j ι
  · rw [lieComponent_eq_of_mem_cmType D j _ ι hp]; ext a b; simp [Y1, Matrix.conjTranspose_apply]; ring
  · have hc : Phi D j (cj D ι) := by have := phi_xor D j (cj D ι); rw [conjEmbedding_conj_self] at this; tauto
    unfold rl; rw [dif_neg hp, dif_pos hc]; ext a b; simp [Y1, Matrix.conjTranspose_apply, conjEmbedding_conj_self]; ring

theorem rl_Y2_eq_hermitian_part (A : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) :
    rl D j (Y2 D j A) ι = (1 / (2 * Complex.I)) • (A ι + (A (cj D ι))ᴴ) := by
  by_cases hp : Phi D j ι
  · rw [lieComponent_eq_of_mem_cmType D j _ ι hp]; ext a b; simp [Y2, Matrix.conjTranspose_apply, Complex.inv_I]
    try ring_nf
    try simp only [Complex.inv_I]
    try ring
  · have hc : Phi D j (cj D ι) := by have := phi_xor D j (cj D ι); rw [conjEmbedding_conj_self] at this; tauto
    unfold rl; rw [dif_neg hp, dif_pos hc]; ext a b; simp [Y2, Matrix.conjTranspose_apply, conjEmbedding_conj_self, Complex.inv_I]
    try ring_nf
    try simp only [Complex.inv_I]
    try ring

theorem decomp (A : ComplexLieAlgebraCoordinates D) : A = rl D j (Y1 D j A) + Complex.I • rl D j (Y2 D j A) := by
  funext ι; rw [Pi.add_apply, Pi.smul_apply, rl_Y1_eq_skewHermitian_part, rl_Y2_eq_hermitian_part]; ext a b
  simp [Matrix.conjTranspose_apply, Complex.inv_I]
  ring_nf
  try simp only [Complex.I_sq]
  try ring

def InCompactLieAlgebra₃ (W : RealLieAlgebraCoordinates D j) : Prop := ∀ ι, rl D j W (cj D ι) = rl D j W ι ∧ (rl D j W ι)ᴴ = -rl D j W ι

theorem inCompactLieAlgebra_Y1 (A : ComplexLieAlgebraCoordinates D) (hA : ∀ ι, A (cj D ι) = A ι) : InCompactLieAlgebra₃ D j (Y1 D j A) := by
  intro ι
  refine ⟨by rw [rl_Y1_eq_skewHermitian_part, rl_Y1_eq_skewHermitian_part, hA, conjEmbedding_conj_self], ?_⟩
  rw [rl_Y1_eq_skewHermitian_part, hA]; ext a b; simp [Matrix.conjTranspose_apply]; ring

theorem inCompactLieAlgebra_Y2 (A : ComplexLieAlgebraCoordinates D) (hA : ∀ ι, A (cj D ι) = A ι) : InCompactLieAlgebra₃ D j (Y2 D j A) := by
  intro ι
  refine ⟨by rw [rl_Y2_eq_hermitian_part, rl_Y2_eq_hermitian_part, hA, conjEmbedding_conj_self], ?_⟩
  rw [rl_Y2_eq_hermitian_part, hA]; ext a b; simp [Matrix.conjTranspose_apply, Complex.inv_I]
  try ring_nf

theorem rl_real_smul (t : ℝ) (W : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (t • W) ι = (t : ℂ) • rl D j W ι := by
  unfold rl
  split_ifs <;> ext a b <;> simp [Matrix.conjTranspose_apply]

theorem rl_zero_eq_zero (ι : D.K →+* ℂ) : rl D j 0 ι = 0 := by
  have := rl_real_smul D j 0 0 ι; simpa using this

theorem ex_zero : ex D j 0 = 1 := by
  refine ex_eq D j 0 ((finOne_iff D 1).mpr fun a b => by simp [Matrix.one_apply]; split_ifs <;> rfl) fun ι => ?_
  ext1
  rw [expGL_val, rl_zero_eq_zero, NormedSpace.exp_zero, twistedCoord_eq_ite_embeddingCoord]
  split_ifs <;> simp

def kap (W : RealLieAlgebraCoordinates D j) (t : ℝ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => eU D ((t : ℂ) • rl D j W ι)

theorem kap_inf (W : RealLieAlgebraCoordinates D j) (t : ℝ) : IsInfK D j (kap D j W t) (ex D j (t • W)) := by
  refine ⟨(ex_spec D j _).1, fun ι => ?_⟩
  rw [twistedCoord_archExp]; ext1; rw [expGL_val, kap, coe_eU_eq_exp₂, rl_real_smul]

theorem exp_unit (M : Matrix (Fin D.N) (Fin D.N) ℂ) (h : Mᴴ = -M) :
    NormedSpace.exp M ∈ Matrix.unitaryGroup (Fin D.N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, h, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

theorem inUnitaryCompactSubgroup_kap (W : RealLieAlgebraCoordinates D j) (hW : InCompactLieAlgebra₃ D j W) (t : ℝ) : InUnitaryCompactSubgroup D (kap D j W t) := by
  intro ι
  refine ⟨by simp only [kap]; rw [(hW ι).1], ?_⟩
  rw [kap, coe_eU_eq_exp₂]
  apply exp_unit
  rw [Matrix.conjTranspose_smul, (hW ι).2]; simp

theorem kap_zero (W : RealLieAlgebraCoordinates D j) : kap D j W 0 = 1 := by
  funext ι; ext1; rw [kap, coe_eU_eq_exp₂]; simp

end ArtinGaloisProofs.drd
