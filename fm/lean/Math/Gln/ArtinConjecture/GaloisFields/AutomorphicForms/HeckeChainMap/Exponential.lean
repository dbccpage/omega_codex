import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.Embeddings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem lieComponent_eq_neg_conjTranspose_of_not_mem (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (hp : ¬ Phi D j ι) : rl D j Y ι = -(rl D j Y (cj D ι))ᴴ := by
  have h' : Phi D j (cj D ι) := by have := phi_xor D j ι; tauto
  unfold rl; rw [dif_neg hp, dif_pos h', dif_pos h']

theorem inverseTranspose_val₆ {n : ℕ} (X : GL (Fin n) ℂ) : (inverseTransposeHom₄ X).val = ((X.val)⁻¹)ᵀ := by
  rw [← Matrix.coe_units_inv]; rfl

theorem ex_exists (Y : RealLieAlgebraCoordinates D j) : ∃ h, IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) h := by
  let M : InfinitePlace D.K → Matrix (Fin D.N) (Fin D.N) ℂ := fun v => NormedSpace.exp (rl D j Y (phV D j v))
  have hM : ∀ v, M v * (M v)⁻¹ = 1 := fun v =>
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  let P1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K) :=
    Matrix.of fun a b => (fun v => (eV D j v).symm (M v a b) : InfiniteAdeleRing D.K)
  let Q1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K) :=
    Matrix.of fun a b => (fun v => (eV D j v).symm ((M v)⁻¹ a b) : InfiniteAdeleRing D.K)
  have hPQ : P1 * Q1 = 1 := by
    refine Matrix.ext fun a b => funext fun v => ?_
    let ev : InfiniteAdeleRing D.K →+* v.Completion := Pi.evalRingHom _ v
    have e1 : (P1 * Q1).map ev = ((M v * (M v)⁻¹).map (eV D j v).symm) := by
      rw [Matrix.map_mul, Matrix.map_mul]; rfl
    rw [hM v, Matrix.map_one _ (map_zero _) (map_one _)] at e1
    have e2 : (1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)).map ev = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    exact (congrFun (congrFun e1 a) b).trans (congrFun (congrFun e2 a) b).symm
  obtain ⟨g, hg⟩ := mkG D P1 Q1 1 1 hPQ (by simp)
  refine ⟨g, fun a b => by rw [(hg a b).2, Matrix.one_apply], fun ι => ?_⟩
  have hent : ∀ a b, ext D ι ((g.val a b).1 (InfinitePlace.mk ι)) =
      if Phi D j ι then M (InfinitePlace.mk ι) a b else starRingEnd ℂ (M (InfinitePlace.mk ι) a b) := by
    intro a b
    rw [(hg a b).1]
    change ext D ι ((eV D j (InfinitePlace.mk ι)).symm (M (InfinitePlace.mk ι) a b)) = _
    rw [ext_rel]
    by_cases hp : Phi D j ι
    · rw [if_pos hp, if_pos hp, RingEquiv.apply_symm_apply]
    · rw [if_neg hp, if_neg hp, RingEquiv.apply_symm_apply]
  have hMm : M (InfinitePlace.mk ι) = NormedSpace.exp (rl D j Y (if Phi D j ι then ι else cj D ι)) := by
    simp only [M, placeEmbedding_mk_eq_ite]
  unfold twistedInfiniteCoordinate
  split_ifs with hp
  · refine Matrix.ext fun a b => ?_
    change ext D ι ((g.val a b).1 (InfinitePlace.mk ι)) = _
    rw [hent, if_pos hp, hMm, if_pos hp]
  · set G := Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp
      (RingHom.fst _ _))) g with hGd
    have hG : G.val = (NormedSpace.exp (rl D j Y (cj D ι)))ᴴᵀ := by
      refine Matrix.ext fun a b => ?_
      change ext D ι ((g.val a b).1 (InfinitePlace.mk ι)) = _
      rw [hent, if_neg hp, hMm, if_neg hp]
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [inverseTranspose_val₆, hG]
    show _ = NormedSpace.exp (rl D j Y ι)
    rw [lieComponent_eq_neg_conjTranspose_of_not_mem D j Y ι hp, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.exp_neg, Matrix.exp_conjTranspose]

theorem ex_fin (Y : RealLieAlgebraCoordinates D j) : adelicFinitePart D (ex D j Y) = 1 :=
  (finOne_iff D _).1 (Classical.epsilon_spec (ex_exists D j Y)).1

end ArtinGaloisProofs.CochainHeckeDifferential
