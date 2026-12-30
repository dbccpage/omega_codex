import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.RationalPoints
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section rlsec
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem realToLie_eq_of_cmType (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y ι = Matrix.of (Y ⟨ι, h⟩) := by
  unfold rl; rw [dif_pos h]

theorem rl_eq_neg_conjTranspose_of_not_phi (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : ¬ Phi D j ι) :
    rl D j Y ι = -(Matrix.of (Y ⟨cj D ι, (cmType_conjEmbedding_iff₂ D j ι).2 h⟩))ᴴ := by
  unfold rl; rw [dif_neg h, dif_pos ((cmType_conjEmbedding_iff₂ D j ι).2 h)]

theorem realToLie_conj_eq_neg_conjTranspose (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j Y (cj D ι) = -(rl D j Y ι)ᴴ := by
  by_cases h : Phi D j ι
  · have h' : ¬ Phi D j (cj D ι) := fun h2 => ((cmType_conjEmbedding_iff₂ D j ι).1 h2) h
    rw [rl_eq_neg_conjTranspose_of_not_phi D j Y _ h', realToLie_eq_of_cmType D j Y ι h]
    have : (⟨cj D (cj D ι), (cmType_conjEmbedding_iff₂ D j (cj D ι)).2 h'⟩ : EmbeddingsInPhi D j) = ⟨ι, h⟩ := Subtype.ext (conjEmbedding_conjEmbedding₂ D ι)
    rw [this]
  · have h' : Phi D j (cj D ι) := (cmType_conjEmbedding_iff₂ D j ι).2 h
    rw [realToLie_eq_of_cmType D j Y _ h', rl_eq_neg_conjTranspose_of_not_phi D j Y ι h, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]

theorem realToLie_add (Y Y' : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (Y + Y') ι = rl D j Y ι + rl D j Y' ι := by
  by_cases h : Phi D j ι
  · rw [realToLie_eq_of_cmType D j _ ι h, realToLie_eq_of_cmType D j _ ι h, realToLie_eq_of_cmType D j _ ι h]; rfl
  · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ ι h, rl_eq_neg_conjTranspose_of_not_phi D j _ ι h, rl_eq_neg_conjTranspose_of_not_phi D j _ ι h]
    ext p q; simp [Matrix.conjTranspose_apply]; ring

theorem realToLie_smul (c : ℝ) (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (c • Y) ι = c • rl D j Y ι := by
  by_cases h : Phi D j ι
  · rw [realToLie_eq_of_cmType D j _ ι h, realToLie_eq_of_cmType D j _ ι h]; rfl
  · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ ι h, rl_eq_neg_conjTranspose_of_not_phi D j _ ι h]
    ext p q; simp [Matrix.conjTranspose_apply, Complex.real_smul]

def RealCoordinatePermutation (gK : D.K →+* D.K) (Y : RealLieAlgebraCoordinates D j) : RealLieAlgebraCoordinates D j := fun ι p q => rl D j Y (ι.1.comp gK) p q

theorem rl_Pm_eq_rl_comp (gK : D.K →+* D.K) (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (RealCoordinatePermutation D j gK Y) ι = rl D j Y (ι.comp gK) := by
  by_cases h : Phi D j ι
  · rw [realToLie_eq_of_cmType D j _ ι h]; rfl
  · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ ι h]
    show -(rl D j Y (cj D (ι.comp gK)))ᴴ = _
    rw [realToLie_conj_eq_neg_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]

def PmL (gK : D.K →+* D.K) : RealLieAlgebraCoordinates D j →ₗ[ℝ] RealLieAlgebraCoordinates D j where
  toFun := RealCoordinatePermutation D j gK
  map_add' Y Y' := by
    funext ι p q
    show rl D j (Y + Y') (ι.1.comp gK) p q = rl D j Y (ι.1.comp gK) p q + rl D j Y' (ι.1.comp gK) p q
    rw [realToLie_add]; rfl
  map_smul' c Y := by
    funext ι p q
    show rl D j (c • Y) (ι.1.comp gK) p q = c • rl D j Y (ι.1.comp gK) p q
    rw [realToLie_smul]; rfl

def PmC (gK : D.K →+* D.K) : RealLieAlgebraCoordinates D j →L[ℝ] RealLieAlgebraCoordinates D j := LinearMap.toContinuousLinearMap (PmL D j gK)

theorem realCoordinatePermutationMap_apply (gK : D.K →+* D.K) (Y : RealLieAlgebraCoordinates D j) : PmC D j gK Y = RealCoordinatePermutation D j gK Y := rfl

theorem realToLie_realPart (Z : ComplexLieAlgebraCoordinates D) (κ : D.K →+* ℂ) (p q : Fin D.N) :
    rl D j (Y1 D j Z) κ p q = ((Z κ - (Z (cj D κ))ᴴ) p q) / 2 := by
  by_cases h : Phi D j κ
  · rw [realToLie_eq_of_cmType D j _ κ h]; rfl
  · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ κ h]
    simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Y1, Matrix.sub_apply, conjEmbedding_conjEmbedding₂]
    simp [Complex.star_def, map_div₀]
    ring

theorem realToLie_imagPart (Z : ComplexLieAlgebraCoordinates D) (κ : D.K →+* ℂ) (p q : Fin D.N) :
    rl D j (Y2 D j Z) κ p q = ((Z κ + (Z (cj D κ))ᴴ) p q) / (2 * Complex.I) := by
  by_cases h : Phi D j κ
  · rw [realToLie_eq_of_cmType D j _ κ h]; rfl
  · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ κ h]
    simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Y2, Matrix.add_apply, conjEmbedding_conjEmbedding₂]
    simp [Complex.star_def, map_div₀]
    field_simp
    ring

theorem Pm_Y1_eq_Y1_comp (gK : D.K →+* D.K) (Z : ComplexLieAlgebraCoordinates D) : RealCoordinatePermutation D j gK (Y1 D j Z) = Y1 D j (fun ι => Z (ι.comp gK)) := by
  funext ι p q
  show rl D j (Y1 D j Z) (ι.1.comp gK) p q = _
  rw [realToLie_realPart]; rfl

theorem Pm_Y2_eq_Y2_comp (gK : D.K →+* D.K) (Z : ComplexLieAlgebraCoordinates D) : RealCoordinatePermutation D j gK (Y2 D j Z) = Y2 D j (fun ι => Z (ι.comp gK)) := by
  funext ι p q
  show rl D j (Y2 D j Z) (ι.1.comp gK) p q = _
  rw [realToLie_imagPart]; rfl

end rlsec
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section exsec
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem infinitePlace_isComplex₂ (v : InfinitePlace D.K) : v.IsComplex := by
  rw [← InfinitePlace.mk_embedding v, InfinitePlace.isComplex_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
  intro h
  apply restrict_conjEmbedding_ne D v.embedding
  have : cj D v.embedding = v.embedding := h
  rw [this]

def mkPi {n : Type} [Fintype n] [DecidableEq n] {I : Type} {C : I → Type} [∀ i, CommRing (C i)]
    (T : ∀ i, GL n (C i)) : GL n (∀ i, C i) where
  val := Matrix.of fun a b i => (T i).val a b
  inv := Matrix.of fun a b i => ((T i)⁻¹).val a b
  val_inv := by
    refine Matrix.ext fun a b => funext fun i => ?_
    have := congrFun (congrFun (T i).mul_inv a) b
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  inv_val := by
    refine Matrix.ext fun a b => funext fun i => ?_
    have := congrFun (congrFun (T i).inv_mul a) b
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

def matrixExpUnit (X : Matrix (Fin D.N) (Fin D.N) ℂ) : GL (Fin D.N) ℂ := (Matrix.isUnit_exp X).unit

theorem matrixExpUnit_val (X : Matrix (Fin D.N) (Fin D.N) ℂ) : (matrixExpUnit D X).val = NormedSpace.exp X := rfl

def twistedExpUnit (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : GL (Fin D.N) ℂ :=
  if Phi D j ι then matrixExpUnit D (rl D j Y ι) else inverseTransposeHom₄ (matrixExpUnit D (rl D j Y ι))

def ComplexPlaceCompletionEquiv (v : InfinitePlace D.K) : v.Completion ≃+* ℂ :=
  RingEquiv.ofBijective _ (InfinitePlace.Completion.bijective_extensionEmbedding_of_isComplex (infinitePlace_isComplex₂ D v))

def hInf (Y : RealLieAlgebraCoordinates D j) : GL (Fin D.N) (InfiniteAdeleRing D.K) :=
  mkPi (C := fun v : InfinitePlace D.K => v.Completion)
    (fun v => Matrix.GeneralLinearGroup.map ((ComplexPlaceCompletionEquiv D v).symm : ℂ →+* v.Completion) (twistedExpUnit D j Y v.embedding))

def h0 (Y : RealLieAlgebraCoordinates D j) : RamanujanSelberg.G D.K D.N := mkP (hInf D j Y) 1

theorem infiniteCoord_expAdele (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (p q : Fin D.N) :
    cI ι ((h0 D j Y).val p q) = if (InfinitePlace.mk ι).embedding = ι then (twistedExpUnit D j Y ι).val p q
      else starRingEnd ℂ ((twistedExpUnit D j Y (cj D ι)).val p q) := by
  show ext D ι ((ComplexPlaceCompletionEquiv D (InfinitePlace.mk ι)).symm ((twistedExpUnit D j Y (InfinitePlace.mk ι).embedding).val p q)) = _
  unfold ext
  by_cases h : (InfinitePlace.mk ι).embedding = ι
  · rw [if_pos h, if_pos h]
    have := (ComplexPlaceCompletionEquiv D (InfinitePlace.mk ι)).apply_symm_apply ((twistedExpUnit D j Y (InfinitePlace.mk ι).embedding).val p q)
    exact this.trans (by rw [h])
  · rw [if_neg h, if_neg h]
    have := (ComplexPlaceCompletionEquiv D (InfinitePlace.mk ι)).apply_symm_apply ((twistedExpUnit D j Y (InfinitePlace.mk ι).embedding).val p q)
    have h2 : (InfinitePlace.mk ι).embedding = cj D ι := by
      rcases InfinitePlace.embedding_mk_eq ι with h' | h'
      · exact absurd h' h
      · exact h'
    rw [RingHom.comp_apply]
    rw [← h2]
    exact congrArg (starRingEnd ℂ) this

theorem inv_matrixExpUnit_val (X : Matrix (Fin D.N) (Fin D.N) ℂ) : ((matrixExpUnit D X)⁻¹).val = NormedSpace.exp (-X) := by
  rw [Matrix.exp_neg, Matrix.coe_units_inv, matrixExpUnit_val]

theorem exists_infiniteLift_exp (Y : RealLieAlgebraCoordinates D j) : ∃ h, IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) h := by
  refine ⟨h0 D j Y, fun p q => rfl, fun ι => ?_⟩
  have hm : ∀ p q, (Matrix.GeneralLinearGroup.map (cI ι) (h0 D j Y)).val p q = cI ι ((h0 D j Y).val p q) :=
    fun p q => rfl
  rw [twistedCoord_eq_ite]
  by_cases he : (InfinitePlace.mk ι).embedding = ι
  · have e : Matrix.GeneralLinearGroup.map (cI ι) (h0 D j Y) = twistedExpUnit D j Y ι :=
      Units.ext (Matrix.ext fun p q => by rw [hm, infiniteCoord_expAdele, if_pos he])
    rw [e]
    unfold twistedExpUnit
    split_ifs with hp
    · rfl
    · rw [invTransposeGL_invTransposeGL]; rfl
  · have e : ∀ p q, (Matrix.GeneralLinearGroup.map (cI ι) (h0 D j Y)).val p q =
        starRingEnd ℂ ((twistedExpUnit D j Y (cj D ι)).val p q) := fun p q => by rw [hm, infiniteCoord_expAdele, if_neg he]
    have hX : rl D j Y (cj D ι) = -(rl D j Y ι)ᴴ := realToLie_conj_eq_neg_conjTranspose D j Y ι
    by_cases hp : Phi D j ι
    · rw [if_pos hp]
      have hq : ¬ Phi D j (cj D ι) := fun h2 => ((cmType_conjEmbedding_iff₂ D j ι).1 h2) hp
      ext p q
      rw [e]
      unfold twistedExpUnit
      rw [if_neg hq, invTransposeGL_val, inv_matrixExpUnit_val, hX, neg_neg, Matrix.exp_conjTranspose, Matrix.conjTranspose_apply]
      simp
    · rw [if_neg hp]
      have hq : Phi D j (cj D ι) := (cmType_conjEmbedding_iff₂ D j ι).2 hp
      have e' : Matrix.GeneralLinearGroup.map (cI ι) (h0 D j Y) =
          Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (twistedExpUnit D j Y (cj D ι)) := Units.ext (Matrix.ext e)
      ext p q
      rw [e', invTransposeGL_val, ← map_inv, map_val]
      unfold twistedExpUnit
      rw [if_pos hq, inv_matrixExpUnit_val, hX, neg_neg, Matrix.exp_conjTranspose, Matrix.conjTranspose_apply]
      simp

end exsec
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section ExponentialMapConj
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem infiniteLift_unique {m : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ} {h1 h2 : RamanujanSelberg.G D.K D.N}
    (H1 : IsInfM D j m h1) (H2 : IsInfM D j m h2) : h1 = h2 := by
  refine Units.ext (Matrix.ext fun p q => ?_)
  rw [eq_pr_fs_sn D (h1.val p q), eq_pr_fs_sn D (h2.val p q)]
  refine adeleMk_congr D ?_ ((H1.1 p q).trans (H2.1 p q).symm)
  funext w
  obtain ⟨ι0, rfl⟩ : ∃ ι0, InfinitePlace.mk ι0 = w := ⟨w.embedding, InfinitePlace.mk_embedding w⟩
  have e1 : twistedInfiniteCoordinate D j ι0 h1 = twistedInfiniteCoordinate D j ι0 h2 := Units.ext ((H1.2 ι0).trans (H2.2 ι0).symm)
  have e2 : Matrix.GeneralLinearGroup.map (cI ι0) h1 = Matrix.GeneralLinearGroup.map (cI ι0) h2 := by
    rw [twistedCoord_eq_ite, twistedCoord_eq_ite] at e1
    split_ifs at e1
    · exact e1
    · have := congrArg inverseTransposeHom₄ e1
      rwa [invTransposeGL_invTransposeGL, invTransposeGL_invTransposeGL] at this
  have e3 : cI ι0 (h1.val p q) = cI ι0 (h2.val p q) := congrArg (fun M : GL (Fin D.N) ℂ => M.val p q) e2
  exact (ext D ι0).injective e3

theorem ex_spec (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y) :=
  Classical.epsilon_spec (exists_infiniteLift_exp D j Y)

theorem finitePart_adelicExp (Y : RealLieAlgebraCoordinates D j) : adelicFinitePart D (ex D j Y) = 1 :=
  Units.ext (Matrix.ext fun p q => ((ex_spec D j Y).1 p q).trans (Matrix.one_apply).symm)

variable {D} {U : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {g : DworkFamily.St.AbsGaloisRat} {α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K}
  {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D} {J : V →ₗ[ℂ] V} {ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
  {gK : D.K →+* D.K} {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K}

theorem adelicAut_adelicExp (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (Y : RealLieAlgebraCoordinates D j) :
    AhA D g a (ex D j Y) = ex D j (RealCoordinatePermutation D j gK Y) := by
  refine infiniteLift_unique D j ⟨fun p q => ?_, fun ι => ?_⟩ (ex_spec D j _)
  · have := congrArg (fun M : FiniteAdelicGL₁₁ D => M.val p q) (finitePart_adelicAut hdat hA (ex D j Y))
    rw [finitePart_adelicExp, map_one] at this
    exact this.trans Matrix.one_apply
  · rw [twistedCoord_adelicAut j hdat hA, (ex_spec D j Y).2 (ι.comp gK), rl_Pm_eq_rl_comp]

theorem adelicAut_mul_adelicExp (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (x : RamanujanSelberg.G D.K D.N) (Y : RealLieAlgebraCoordinates D j) :
    AhA D g a (x * ex D j Y) = AhA D g a x * ex D j (PmC D j gK Y) := by
  rw [map_mul, adelicAut_adelicExp j hdat hA]; rfl

end ExponentialMapConj
end ArtinGaloisProofs.GaloisConjugateCochains
