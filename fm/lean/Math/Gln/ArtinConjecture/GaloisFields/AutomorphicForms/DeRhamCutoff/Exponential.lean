import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DeRhamResolution
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DeRhamCutoffFunction
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem conjEmbedding_conjEmbedding_eq (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem conjEmbedding_eq_complexConjugate (ι : D.K →+* ℂ) : cj D ι = ComplexEmbedding.conjugate ι := by
  ext x; rfl

def resE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

def jE (B : Base) (j : DworkFamily.St.Qb →+* ℂ) : B.E →+* ℂ := j.comp (algebraMap B.E DworkFamily.St.Qb)

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ resE D ι = jE B j := by
  constructor
  · intro h; ext y
    exact h (IntermediateField.inclusion D.hEK y) y.2
  · intro h x hx
    have := congrArg (fun f : B.E →+* ℂ => f ⟨x, hx⟩) h
    simp only [resE, jE, RingHom.comp_apply] at this
    exact this

theorem not_isReal_jE : ¬ ComplexEmbedding.IsReal (jE B j) := by
  intro h
  have hc := (IsTotallyComplex.isComplex (InfinitePlace.mk (jE B j)))
  rw [InfinitePlace.isComplex_mk_iff] at hc
  exact hc h

theorem not_both (ι : D.K →+* ℂ) (h1 : Phi D j ι) (h2 : Phi D j (cj D ι)) : False := by
  rw [phi_iff] at h1 h2
  apply not_isReal_jE (B := B) j
  rw [ComplexEmbedding.isReal_iff]
  ext y
  have e1 := congrArg (fun f : B.E →+* ℂ => f y) h1
  have e2 := congrArg (fun f : B.E →+* ℂ => f y) h2
  simp only [resE, jE, cj, RingHom.comp_apply] at e1 e2
  rw [ComplexEmbedding.conjugate_coe_eq]
  simp only [jE, RingHom.comp_apply]
  rw [← e1, e2, e1]

theorem one_of (ι : D.K →+* ℂ) : Phi D j ι ∨ Phi D j (cj D ι) := by
  classical
  have hne : jE B j ≠ ComplexEmbedding.conjugate (jE B j) := fun h =>
    not_isReal_jE (B := B) j (ComplexEmbedding.isReal_iff.2 h.symm)
  have hcard : Fintype.card (B.E →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card, B.dE]
  have huniv : ({jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have hmem : resE D ι ∈ ({jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ)) := by
    rw [huniv]; exact Finset.mem_univ _
  rcases Finset.mem_insert.1 hmem with h | h
  · exact Or.inl ((phi_iff D j ι).2 h)
  · refine Or.inr ((phi_iff D j _).2 ?_)
    rw [Finset.mem_singleton] at h
    ext y
    have := congrArg (fun f : B.E →+* ℂ => f y) h
    simp only [resE, cj, RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq] at this ⊢
    rw [this]; simp [jE]

include j in
theorem isComplex (w : InfinitePlace D.K) : w.IsComplex := by
  rw [InfinitePlace.isComplex_iff, ComplexEmbedding.isReal_iff]
  intro h
  have h' : cj D w.embedding = w.embedding := by rw [conjEmbedding_eq_complexConjugate, h]
  rcases one_of D j w.embedding with h1 | h1
  · exact not_both D j _ h1 (h'.symm ▸ h1)
  · exact not_both D j _ (h' ▸ h1) h1

def E' (w : InfinitePlace D.K) (ψ : D.K →+* ℂ) : w.Completion →+* ℂ :=
  if w.embedding = ψ then InfinitePlace.Completion.extensionEmbedding w
  else (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding w)

def co (w : InfinitePlace D.K) (ψ : D.K →+* ℂ) : RamanujanSelberg.G D.K D.N →* GL (Fin D.N) ℂ :=
  Matrix.GeneralLinearGroup.map ((E' D w ψ).comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)))

theorem co_congr {w w' : InfinitePlace D.K} (e : w = w') (ψ : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) :
    co D w ψ h = co D w' ψ h := by subst e; rfl

theorem twistedCoord_eq_ite_placeCoord (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι h = if Phi D j ι then co D (InfinitePlace.mk ι) ι h else inverseTransposeHom₄ (co D (InfinitePlace.mk ι) ι h) := by
  unfold twistedInfiniteCoordinate co E' ArtinGalois.HarmonicFormComparison.ext; split_ifs <;> rfl

def glOfMatrixFamily {ι : Type} {m : ℕ} (Z : ι → GL (Fin m) ℂ) : GL (Fin m) (ι → ℂ) where
  val := Matrix.of fun a b w => (Z w : Matrix (Fin m) (Fin m) ℂ) a b
  inv := Matrix.of fun a b w => (((Z w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) a b
  val_inv := by
    ext a b w
    have := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M a b) (Units.mul_inv (Z w))
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  inv_val := by
    ext a b w
    have := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M a b) (Units.inv_mul (Z w))
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

theorem map_eval_glOfMatrixFamily {ι : Type} {m : ℕ} (Z : ι → GL (Fin m) ℂ) (w : ι) :
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : ι => ℂ) w) (glOfMatrixFamily Z) = Z w := by
  ext a b; rfl

def eqC (w : InfinitePlace D.K) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (isComplex D j w)

def iF : (InfinitePlace D.K → ℂ) →ₙ+* AdeleRing (𝓞 D.K) D.K where
  toFun z := ((fun w => (eqC D j w).symm (z w) : InfiniteAdeleRing D.K), 0)
  map_mul' _ _ := Prod.ext (funext fun w => map_mul (eqC D j w).symm _ _) (mul_zero 0).symm
  map_zero' := Prod.ext (funext fun w => map_zero (eqC D j w).symm) rfl
  map_add' _ _ := Prod.ext (funext fun w => map_add (eqC D j w).symm _ _) (add_zero 0).symm

theorem infiniteAdeleOf_eval (z : InfinitePlace D.K → ℂ) (w : InfinitePlace D.K) :
    ((Pi.evalRingHom InfinitePlace.Completion w).comp
      (RingHom.fst (InfiniteAdeleRing D.K) (IsDedekindDomain.FiniteAdeleRing (𝓞 D.K) D.K))) (iF D j z) =
    (eqC D j w).symm (z w) := rfl

theorem infiniteAdeleOf_snd (z : InfinitePlace D.K → ℂ) : (iF D j z).2 = 0 := rfl

theorem placeEmbedding_equivComplex_symm (w : InfinitePlace D.K) (ψ : D.K →+* ℂ) (x : ℂ) :
    E' D w ψ ((eqC D j w).symm x) = if w.embedding = ψ then x else (starRingEnd ℂ) x := by
  have h : InfinitePlace.Completion.extensionEmbedding w ((eqC D j w).symm x) = x := by
    rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply (isComplex D j w)]
    exact (eqC D j w).apply_symm_apply x
  unfold E'; split_ifs <;> simp [h]

def complexConjugationGL : GL (Fin D.N) ℂ →* GL (Fin D.N) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

theorem co_emb (w : InfinitePlace D.K) (ψ : D.K →+* ℂ) (Z : InfinitePlace D.K → GL (Fin D.N) ℂ) :
    co D w ψ (RamanujanSelberg.emb (iF D j) (glOfMatrixFamily Z)) = if w.embedding = ψ then Z w else complexConjugationGL D (Z w) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    split_ifs with he <;>
    · simp [co, RamanujanSelberg.emb, complexConjugationGL, glOfMatrixFamily, Units.map, map_sub]
      erw [infiniteAdeleOf_eval, infiniteAdeleOf_eval, placeEmbedding_equivComplex_symm, placeEmbedding_equivComplex_symm]
      simp [he]
  · split_ifs with he <;>
    · simp [co, RamanujanSelberg.emb, complexConjugationGL, glOfMatrixFamily, Units.map, hab]
      erw [infiniteAdeleOf_eval, placeEmbedding_equivComplex_symm]
      simp [he]

def MatrixExpUnit₂ (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : GL (Fin D.N) ℂ := (Matrix.isUnit_exp (rl D j Y ι)).unit

theorem coe_Zt_eq_exp_rl (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) :
    (MatrixExpUnit₂ D j Y ι : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (rl D j Y ι) := rfl

def MatrixExpAtPlace (Y : RealLieAlgebraCoordinates D j) (w : InfinitePlace D.K) : GL (Fin D.N) ℂ :=
  if Phi D j w.embedding then MatrixExpUnit₂ D j Y w.embedding else complexConjugationGL D (MatrixExpUnit₂ D j Y (cj D w.embedding))

def hY (Y : RealLieAlgebraCoordinates D j) : RamanujanSelberg.G D.K D.N := RamanujanSelberg.emb (iF D j) (glOfMatrixFamily (MatrixExpAtPlace D j Y))

theorem conjGL_conjGL (X : GL (Fin D.N) ℂ) : complexConjugationGL D (complexConjugationGL D X) = X := by
  ext a b; simp [complexConjugationGL]

theorem th_key (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h1 : ¬ Phi D j ι) (h2 : Phi D j (cj D ι)) :
    (inverseTransposeHom₄ (complexConjugationGL D (MatrixExpUnit₂ D j Y (cj D ι))) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (rl D j Y ι) := by
  have e1 : rl D j Y ι = -(rl D j Y (cj D ι))ᴴ := by
    simp only [rl, dif_neg h1, dif_pos h2]
  have h3 : (((MatrixExpUnit₂ D j Y (cj D ι))⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
      NormedSpace.exp (-rl D j Y (cj D ι)) := by
    rw [Matrix.coe_units_inv, coe_Zt_eq_exp_rl, Matrix.exp_neg]
  rw [e1, ← conjTranspose_neg, Matrix.exp_conjTranspose, ← h3]
  show (((complexConjugationGL D (MatrixExpUnit₂ D j Y (cj D ι)))⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᵀ = _
  rw [← map_inv]
  ext a b
  rw [Matrix.transpose_apply, conjTranspose_apply]
  rfl

theorem isInfM_exp_rl_hY (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (hY D j Y) := by
  refine ⟨fun a b => ?_, fun ι => ?_⟩
  · show ((1 : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)) a b +
      iF D j ((((glOfMatrixFamily (MatrixExpAtPlace D j Y) : GL (Fin D.N) (InfinitePlace D.K → ℂ)) :
        Matrix (Fin D.N) (Fin D.N) (InfinitePlace D.K → ℂ)) - 1) a b)).2 = _
    rw [show ∀ x y : AdeleRing (𝓞 D.K) D.K, (x + y).2 = x.2 + y.2 from fun _ _ => rfl, infiniteAdeleOf_snd, add_zero,
      Matrix.one_apply]
    split_ifs <;> rfl
  · rw [twistedCoord_eq_ite_placeCoord]
    split_ifs with hι
    · rw [hY, co_emb]
      rcases InfinitePlace.embedding_mk_eq ι with e | e
      · rw [if_pos e, MatrixExpAtPlace, e, if_pos hι, coe_Zt_eq_exp_rl]
      · have hne : (InfinitePlace.mk ι).embedding ≠ ι := by
          rw [e, ← conjEmbedding_eq_complexConjugate]; intro h; exact not_both D j ι hι (by rw [h]; exact hι)
        rw [if_neg hne, MatrixExpAtPlace, e, ← conjEmbedding_eq_complexConjugate, if_neg (fun h => not_both D j ι hι h), conjEmbedding_conjEmbedding_eq, conjGL_conjGL, coe_Zt_eq_exp_rl]
    · have h2 := (one_of D j ι).resolve_left hι
      rw [hY, co_emb]
      rcases InfinitePlace.embedding_mk_eq ι with e | e
      · rw [if_pos e, MatrixExpAtPlace, e, if_neg hι, th_key D j Y ι hι h2]
      · have hne : (InfinitePlace.mk ι).embedding ≠ ι := by
          rw [e, ← conjEmbedding_eq_complexConjugate]; intro h; exact hι (by rw [← h]; exact h2)
        rw [if_neg hne, MatrixExpAtPlace, e, ← conjEmbedding_eq_complexConjugate, if_pos h2, th_key D j Y ι hι h2]

theorem ex_spec (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y) :=
  Classical.epsilon_spec ⟨hY D j Y, isInfM_exp_rl_hY D j Y⟩

end ArtinGaloisProofs.DeRhamCutoffFunction
