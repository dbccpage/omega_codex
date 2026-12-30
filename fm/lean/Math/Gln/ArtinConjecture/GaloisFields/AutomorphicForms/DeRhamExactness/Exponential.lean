import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamExactness.FinitePartProjection
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamExactness
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

abbrev inE : B.E →+* D.K := (IntermediateField.inclusion D.hEK).toRingHom
abbrev jE (B : Base) (j : DworkFamily.St.Qb →+* ℂ) : B.E →+* ℂ := j.comp (B.E.val.toRingHom)

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ ι.comp (inE D) = jE B j := by
  constructor
  · intro h; ext x
    exact h (inE D x) x.2
  · intro h x hx
    have := congrArg (fun f : B.E →+* ℂ => f ⟨x, hx⟩) h
    exact this

theorem two_emb (B : Base) (j : DworkFamily.St.Qb →+* ℂ) (ψ : B.E →+* ℂ) : ψ = jE B j ∨ ψ = ComplexEmbedding.conjugate (jE B j) := by
  have hc : Fintype.card (B.E →+* ℂ) = 2 := by rw [NumberField.Embeddings.card, B.dE]
  have hne : jE B j ≠ ComplexEmbedding.conjugate (jE B j) := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal (jE B j) (ComplexEmbedding.isReal_iff.2 h.symm)
  by_contra hψ
  rw [not_or] at hψ
  have : ({ψ, jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hψ.1, hψ.2]), Finset.card_pair hne]
  have := Finset.card_le_univ ({ψ, jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ))
  omega

theorem cc (ψ : B.E →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate ψ) = ψ := by
  ext x; simp

theorem cj_comp_inE_eq_conjugate (ι : D.K →+* ℂ) : (cj D ι).comp (inE D) = ComplexEmbedding.conjugate (ι.comp (inE D)) := rfl

theorem phi_iff_not_phi_cj (ι : D.K →+* ℂ) : Phi D j ι ↔ ¬ Phi D j (cj D ι) := by
  rw [phi_iff, phi_iff, cj_comp_inE_eq_conjugate]
  have hne : jE B j ≠ ComplexEmbedding.conjugate (jE B j) := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal (jE B j) (ComplexEmbedding.isReal_iff.2 h.symm)
  constructor
  · intro h h'
    rw [h] at h'
    exact hne h'.symm
  · intro h
    rcases two_emb B j (ι.comp (inE D)) with h1 | h1
    · exact h1
    · exact absurd (by rw [h1, cc]) h

theorem tcK : IsTotallyComplex D.K := by
  let _ : Algebra B.E D.K := (inE D).toAlgebra
  exact NumberField.isTotallyComplex_of_algebra B.E D.K

def gE (A : Matrix (Fin D.N) (Fin D.N) ℂ) : GL (Fin D.N) ℂ :=
  ⟨NormedSpace.exp A, NormedSpace.exp (-A),
    by rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel, NormedSpace.exp_zero],
    by rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel, NormedSpace.exp_zero]⟩

def tT (Y : RealLieAlgebraCoordinates D j) (v : InfinitePlace D.K) : GL (Fin D.N) ℂ :=
  if Phi D j v.embedding then gE D (rl D j Y v.embedding) else inverseTransposeHom₄ (gE D (rl D j Y v.embedding))

def zI (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K) :=
  Matrix.of fun a b => (fun v => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    ((tcK D).isComplex v)).symm ((S v).val a b) : InfiniteAdeleRing D.K)

abbrev evI (v : InfinitePlace D.K) : InfiniteAdeleRing D.K →+* v.Completion := Pi.evalRingHom _ v

theorem inf_ext {x y : InfiniteAdeleRing D.K} (h : ∀ v, evI D v x = evI D v y) : x = y := funext h

theorem evI_zI_eq_ringEquivComplex_symm (S : InfinitePlace D.K → GL (Fin D.N) ℂ) v a b :
    evI D v (zI D S a b) = (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      ((tcK D).isComplex v)).symm ((S v).val a b) := rfl

theorem zI_mul_zI_inv (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : zI D S * zI D (fun v => (S v)⁻¹) = 1 := by
  refine Matrix.ext fun a b => inf_ext D fun v => ?_
  have e1 : ∀ x, evI D v (zI D S a x * zI D (fun v => (S v)⁻¹) x b) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex ((tcK D).isComplex v)).symm
        ((S v).val a x * ((S v)⁻¹).val x b) := fun x => by rw [map_mul, evI_zI_eq_ringEquivComplex_symm, evI_zI_eq_ringEquivComplex_symm, map_mul]
  rw [Matrix.mul_apply, map_sum, Finset.sum_congr rfl (fun x _ => e1 x), ← map_sum, ← Matrix.mul_apply,
    Units.mul_inv, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem zI_inv_mul_zI (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : zI D (fun v => (S v)⁻¹) * zI D S = 1 := by
  have := zI_mul_zI_inv D (fun v => (S v)⁻¹)
  simpa using this

def fI (Z : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K) :=
  Matrix.of fun a b => (Z a b, (if a = b then 1 else 0 : FiniteAdeleRing (𝓞 D.K) D.K))

theorem sI_fI_apply (Z : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b : sI D (fI D Z a b) = Z a b := rfl
theorem sF_fI_eq_ite (Z : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b :
    sF D (fI D Z a b) = if a = b then 1 else 0 := rfl

theorem fI_mul_fI (Z Z' : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) : fI D Z * fI D Z' = fI D (Z * Z') := by
  refine Matrix.ext fun a b => adele_ext D ?_ ?_
  · rw [sI_matrix_mul_apply]; simp only [sI_fI_apply]; rw [Matrix.mul_apply]
  · rw [sF_mul_apply_eq_sum]; simp only [sF_fI_eq_ite]; simp

theorem fI_one_eq_one : fI D 1 = 1 := by
  refine Matrix.ext fun a b => adele_ext D ?_ ?_
  · rw [sI_fI_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · rw [sF_fI_eq_ite, Matrix.one_apply]; split_ifs <;> simp

def hI (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N :=
  ⟨fI D (zI D S), fI D (zI D fun v => (S v)⁻¹), by rw [fI_mul_fI, zI_mul_zI_inv, fI_one_eq_one], by rw [fI_mul_fI, zI_inv_mul_zI, fI_one_eq_one]⟩

theorem hI_inv (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : (hI D S)⁻¹ = hI D (fun v => (S v)⁻¹) := by
  apply Units.ext; simp [hI]

theorem hI_fin1 (S : InfinitePlace D.K → GL (Fin D.N) ℂ) : Fin1 D (hI D S) := fun a b => sF_fI_eq_ite D _ a b

theorem coordinate_hI_eq_ite (S : InfinitePlace D.K → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) :
    ((Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _)))
      (hI D S) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
      if (InfinitePlace.mk ι).embedding = ι then (S (InfinitePlace.mk ι)).val
      else (S (InfinitePlace.mk ι)).val.map (starRingEnd ℂ) := by
  refine Matrix.ext fun a b => ?_
  have hx : ∀ z : ℂ, InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk ι)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex ((tcK D).isComplex (InfinitePlace.mk ι))).symm z) = z :=
    fun z => (InfinitePlace.Completion.ringEquivComplexOfIsComplex ((tcK D).isComplex _)).apply_symm_apply z
  show ext D ι ((InfinitePlace.Completion.ringEquivComplexOfIsComplex ((tcK D).isComplex _)).symm _) = _
  unfold ext
  split_ifs with h
  · exact hx _
  · simp only [RingHom.coe_comp, Function.comp_apply, hx, Matrix.map_apply]

theorem cj_eq_conjugate (ι : D.K →+* ℂ) : cj D ι = ComplexEmbedding.conjugate ι := by
  ext x; simp [cj]

theorem cj_involutive_embedding (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem map_star_conjTranspose_transpose (M : Matrix (Fin D.N) (Fin D.N) ℂ) : (Mᴴᵀ).map (starRingEnd ℂ) = M := by
  ext a b; simp [Matrix.conjTranspose_apply]

theorem transpose_map_star_eq_conjTranspose (M : Matrix (Fin D.N) (Fin D.N) ℂ) : (M.map (starRingEnd ℂ))ᵀ = Mᴴ := by
  ext a b; simp [Matrix.conjTranspose_apply]

theorem rl_eq_of_mem_Phi (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y ι = Matrix.of (Y ⟨ι, h⟩) := by
  simp [rl, h]

theorem rl_eq_neg_conjTranspose_of_not_Phi (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : ¬ Phi D j ι) (h' : Phi D j (cj D ι)) :
    rl D j Y ι = -(Matrix.of (Y ⟨cj D ι, h'⟩))ᴴ := by
  simp [rl, h, h']

theorem map_hI_inv (f : AdeleRing (𝓞 D.K) D.K →+* ℂ) (S : InfinitePlace D.K → GL (Fin D.N) ℂ) :
    (Matrix.GeneralLinearGroup.map f (hI D S))⁻¹ = Matrix.GeneralLinearGroup.map f (hI D fun v => (S v)⁻¹) := by
  rw [← map_inv, hI_inv]

theorem isInfM_exp_rl (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (hI D (tT D j Y)) := by
  refine ⟨fun a b => sF_fI_eq_ite D (zI D (tT D j Y)) a b, fun ι => ?_⟩
  have hreal : ComplexEmbedding.conjugate ι ≠ ι := fun h =>
    @IsTotallyComplex.complexEmbedding_not_isReal _ _ (tcK D) ι (ComplexEmbedding.isReal_iff.2 h)
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · by_cases hp : Phi D j ι
    · simp only [twistedInfiniteCoordinate, if_pos hp]
      rw [coordinate_hI_eq_ite, if_pos he]
      simp only [tT, he, if_pos hp]
      rfl
    · simp only [twistedInfiniteCoordinate, if_neg hp]
      show ((Matrix.GeneralLinearGroup.map _ (hI D (tT D j Y)))⁻¹).valᵀ = _
      rw [map_hI_inv, coordinate_hI_eq_ite, if_pos he]
      simp only [tT, he, if_neg hp]
      show ((inverseTransposeHom₄ (gE D (rl D j Y ι)))⁻¹).valᵀ = _
      show ((gE D (rl D j Y ι)).valᵀ)ᵀ = _
      rw [Matrix.transpose_transpose]; rfl
  · have hne : (InfinitePlace.mk ι).embedding ≠ ι := fun h => hreal (he.symm.trans h)
    have hcj : (InfinitePlace.mk ι).embedding = cj D ι := he.trans (cj_eq_conjugate D ι).symm
    by_cases hp : Phi D j ι
    · have hq : ¬ Phi D j (cj D ι) := (phi_iff_not_phi_cj D j ι).1 hp
      simp only [twistedInfiniteCoordinate, if_pos hp]
      rw [coordinate_hI_eq_ite, if_neg hne]
      simp only [tT, hcj, if_neg hq]
      show (((gE D (rl D j Y (cj D ι)))⁻¹).valᵀ).map (starRingEnd ℂ) = _
      have hq' : Phi D j (cj D (cj D ι)) := by rw [cj_involutive_embedding]; exact hp
      have e1 : rl D j Y (cj D ι) = -(rl D j Y ι)ᴴ := by
        rw [rl_eq_neg_conjTranspose_of_not_Phi D j Y _ hq hq', rl_eq_of_mem_Phi D j Y ι hp]
        have hs : (⟨cj D (cj D ι), hq'⟩ : EmbeddingsInPhi D j) = ⟨ι, hp⟩ := Subtype.ext (cj_involutive_embedding D ι)
        rw [hs]
      show ((NormedSpace.exp (-(rl D j Y (cj D ι))))ᵀ).map (starRingEnd ℂ) = _
      rw [e1, neg_neg, Matrix.exp_conjTranspose, map_star_conjTranspose_transpose]
    · have hq : Phi D j (cj D ι) := by
        by_contra h; exact hp ((phi_iff_not_phi_cj D j ι).2 h)
      simp only [twistedInfiniteCoordinate, if_neg hp]
      show ((Matrix.GeneralLinearGroup.map _ (hI D (tT D j Y)))⁻¹).valᵀ = _
      rw [map_hI_inv, coordinate_hI_eq_ite, if_neg hne]
      simp only [tT, hcj, if_pos hq]
      show ((NormedSpace.exp (-(rl D j Y (cj D ι)))).map (starRingEnd ℂ))ᵀ = _
      rw [transpose_map_star_eq_conjTranspose, ← Matrix.exp_conjTranspose, rl_eq_neg_conjTranspose_of_not_Phi D j Y ι hp hq, rl_eq_of_mem_Phi D j Y _ hq, Matrix.conjTranspose_neg]

theorem ex_fin1 (Y : RealLieAlgebraCoordinates D j) : Fin1 D (ex D j Y) :=
  fun a b => (Classical.epsilon_spec ⟨_, isInfM_exp_rl D j Y⟩ : IsInfM D j _ (ex D j Y)).1 a b

theorem ex_spec (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y) :=
  Classical.epsilon_spec ⟨_, isInfM_exp_rl D j Y⟩

end ArtinGaloisProofs.DeRhamExactness
