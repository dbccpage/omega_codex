import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DeRhamResolution
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def inclusionAlgebraEK : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra

instance tcK : IsTotallyComplex D.K := by
  letI := inclusionAlgebraEK D
  exact isTotallyComplex_of_algebra B.E D.K

def rE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

theorem conjEmbedding_conj_self (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem restrict_conjEmbedding_eq_conjugate (ι : D.K →+* ℂ) : rE D (cj D ι) = ComplexEmbedding.conjugate (rE D ι) := rfl

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ rE D ι = j.comp (algebraMap B.E DworkFamily.St.Qb) := by
  constructor
  · intro h; ext y
    have := h (IntermediateField.inclusion D.hEK y) y.2
    simpa [rE] using this
  · intro h x hx
    have := congrArg (fun f => f ⟨(x : DworkFamily.St.Qb), hx⟩) h
    have e : IntermediateField.inclusion D.hEK ⟨(x : DworkFamily.St.Qb), hx⟩ = x := rfl
    simpa [rE, e] using this

theorem e_two (φ ψ : B.E →+* ℂ) : ψ = φ ∨ ψ = ComplexEmbedding.conjugate φ := by
  classical
  by_contra hc
  push Not at hc
  have h1 : φ ≠ ComplexEmbedding.conjugate φ := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.mpr h.symm)
  have hc3 : ({φ, ComplexEmbedding.conjugate φ, ψ} : Finset (B.E →+* ℂ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hc.2.symm]
    simp [h1, hc.1.symm]
  have := Finset.card_le_univ ({φ, ComplexEmbedding.conjugate φ, ψ} : Finset (B.E →+* ℂ))
  rw [hc3, NumberField.Embeddings.card, B.dE] at this
  omega

theorem phi_xor (ι : D.K →+* ℂ) : Phi D j ι ↔ ¬ Phi D j (cj D ι) := by
  rw [phi_iff, phi_iff, restrict_conjEmbedding_eq_conjugate]
  have h1 : rE D ι ≠ ComplexEmbedding.conjugate (rE D ι) := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal _ (ComplexEmbedding.isReal_iff.mpr h.symm)
  rcases e_two (rE D ι) (j.comp (algebraMap B.E DworkFamily.St.Qb)) with h | h <;> rw [h]
  · exact ⟨fun _ h' => h1 h'.symm, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' h1, fun h' => absurd rfl h'⟩

theorem conjEmbedding_ne_self (ι : D.K →+* ℂ) : cj D ι ≠ ι := fun h =>
  IsTotallyComplex.complexEmbedding_not_isReal ι (ComplexEmbedding.isReal_iff.mpr h)

abbrev CompletionEquivComplex (w : InfinitePlace D.K) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

theorem Ew_eq_extensionEmbedding (w : InfinitePlace D.K) (x : w.Completion) :
    CompletionEquivComplex D w x = InfinitePlace.Completion.extensionEmbedding w x := rfl

def pm (P : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K))
    (Q : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) :
    Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K) := Matrix.of fun a b => (P a b, Q a b)

abbrev adeleToInfiniteAdele : AdeleRing (𝓞 D.K) D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _
abbrev adeleToFiniteAdele : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _

theorem prodMatrix_mul₃ (P P' Q Q') : pm D P Q * pm D P' Q' = pm D (P * P') (Q * Q') := by
  have h1 : ∀ M : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K), ∀ a b,
      (M a b).1 = (M.map (adeleToInfiniteAdele D)) a b := fun _ _ _ => rfl
  have h2 : ∀ M : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K), ∀ a b,
      (M a b).2 = (M.map (adeleToFiniteAdele D)) a b := fun _ _ _ => rfl
  ext a b
  apply Prod.ext
  · rw [h1, Matrix.map_mul]; rfl
  · rw [h2, Matrix.map_mul]; rfl

theorem pm_one : pm D 1 1 = 1 := by
  ext a b
  show (((1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b,
    (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) a b) : AdeleRing (𝓞 D.K) D.K) = _
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

def InfiniteAdeleMatrix₂ (g : InfinitePlace D.K → GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K) :=
  Matrix.of fun a b => ((fun w => (CompletionEquivComplex D w).symm ((g w : Matrix (Fin D.N) (Fin D.N) ℂ) a b)) : InfiniteAdeleRing D.K)

abbrev evH (w : InfinitePlace D.K) : InfiniteAdeleRing D.K →+* w.Completion := Pi.evalRingHom _ w

theorem infiniteAdeleMatrix_map_eval (g : InfinitePlace D.K → GL (Fin D.N) ℂ) (w : InfinitePlace D.K) :
    (InfiniteAdeleMatrix₂ D g).map (evH D w) = (g w : Matrix (Fin D.N) (Fin D.N) ℂ).map (CompletionEquivComplex D w).symm := rfl

theorem infiniteAdeleMatrix_mul (g g' : InfinitePlace D.K → GL (Fin D.N) ℂ) : InfiniteAdeleMatrix₂ D g * InfiniteAdeleMatrix₂ D g' = InfiniteAdeleMatrix₂ D (g * g') := by
  ext a b
  funext w
  have h1 := congrArg (fun M => M a b) (Matrix.map_mul (L := InfiniteAdeleMatrix₂ D g) (M := InfiniteAdeleMatrix₂ D g') (f := evH D w))
  simp only [infiniteAdeleMatrix_map_eval] at h1
  have h2 := Matrix.map_mul (L := (g w : Matrix (Fin D.N) (Fin D.N) ℂ)) (M := (g' w : Matrix (Fin D.N) (Fin D.N) ℂ))
    (f := (CompletionEquivComplex D w).symm.toRingHom)
  have h3 := congrArg (fun M => M a b) h2
  change (InfiniteAdeleMatrix₂ D g * InfiniteAdeleMatrix₂ D g').map (evH D w) a b = _
  rw [h1]
  change _ = (CompletionEquivComplex D w).symm (((g w * g' w : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b)
  rw [Units.val_mul]
  exact h3.symm

theorem Pm_one_eq_one : InfiniteAdeleMatrix₂ D 1 = 1 := by
  ext a b
  funext w
  change (CompletionEquivComplex D w).symm ((1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b) = (1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b w
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp <;> rfl

def lift (g : InfinitePlace D.K → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N where
  val := pm D (InfiniteAdeleMatrix₂ D g) 1
  inv := pm D (InfiniteAdeleMatrix₂ D g⁻¹) 1
  val_inv := by rw [prodMatrix_mul₃, infiniteAdeleMatrix_mul, mul_inv_cancel, Pm_one_eq_one, mul_one, pm_one]
  inv_val := by rw [prodMatrix_mul₃, infiniteAdeleMatrix_mul, inv_mul_cancel, Pm_one_eq_one, mul_one, pm_one]

theorem lift_fin (g : InfinitePlace D.K → GL (Fin D.N) ℂ) (a b : Fin D.N) :
    ((lift D g).val a b).2 = if a = b then 1 else 0 := by
  show (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) a b = _
  rw [Matrix.one_apply]

theorem lift_inf (g : InfinitePlace D.K → GL (Fin D.N) ℂ) (a b : Fin D.N) (w : InfinitePlace D.K) :
    CompletionEquivComplex D w (((lift D g).val a b).1 w) = (g w : Matrix (Fin D.N) (Fin D.N) ℂ) a b := by
  show CompletionEquivComplex D w ((CompletionEquivComplex D w).symm _) = _
  simp

abbrev rg (ι : D.K →+* ℂ) : RamanujanSelberg.G D.K D.N →* GL (Fin D.N) ℂ :=
  Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _)))

theorem twistedCoord_eq_ite_embeddingCoord (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι h = if Phi D j ι then rg D ι h else inverseTransposeHom₄ (rg D ι h) := rfl

theorem ext_eq (ι : D.K →+* ℂ) (x : (InfinitePlace.mk ι).Completion) :
    ext D ι x = if (InfinitePlace.mk ι).embedding = ι then CompletionEquivComplex D _ x else starRingEnd ℂ (CompletionEquivComplex D _ x) := by
  unfold ext; split_ifs <;> rfl

abbrev cG : GL (Fin D.N) ℂ →* GL (Fin D.N) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

theorem cG_cG (u : GL (Fin D.N) ℂ) : cG D (cG D u) = u := by
  ext a b; simp

theorem th_th (u : GL (Fin D.N) ℂ) : inverseTransposeHom₄ (inverseTransposeHom₄ u) = u := by
  ext a b
  show ((inverseTransposeHom₄ u)⁻¹ : GL (Fin D.N) ℂ).val b a = _
  rw [← map_inv]
  rfl

theorem th_cG (u : GL (Fin D.N) ℂ) : inverseTransposeHom₄ (cG D u) = cG D (inverseTransposeHom₄ u) := by
  ext a b
  show ((cG D u)⁻¹ : GL (Fin D.N) ℂ).val b a = _
  rw [← map_inv]
  rfl

theorem th_cG_val (u : GL (Fin D.N) ℂ) :
    ((inverseTransposeHom₄ (cG D u) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = ((u⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ := by
  ext a b
  show ((cG D u)⁻¹ : GL (Fin D.N) ℂ).val b a = _
  rw [← map_inv]
  rfl

theorem embeddingCoord_lift (g : InfinitePlace D.K → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) :
    rg D ι (lift D g) = if (InfinitePlace.mk ι).embedding = ι then g (InfinitePlace.mk ι)
      else cG D (g (InfinitePlace.mk ι)) := by
  ext a b
  have e : ((rg D ι (lift D g) : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b =
      ext D ι (((lift D g).val a b).1 (InfinitePlace.mk ι)) := rfl
  rw [e, ext_eq, lift_inf]
  split_ifs <;> rfl

def gT (T : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (w : InfinitePlace D.K) : GL (Fin D.N) ℂ :=
  if Phi D j w.embedding then T w.embedding else cG D (T (cj D w.embedding))

theorem twistedCoord_lift (T : (D.K →+* ℂ) → GL (Fin D.N) ℂ)
    (hT : ∀ ι, Phi D j ι → T (cj D ι) = inverseTransposeHom₄ (cG D (T ι))) (ι : D.K →+* ℂ) :
    twistedInfiniteCoordinate D j ι (lift D (gT D j T)) = T ι := by
  have hx := phi_xor D j ι
  rw [twistedCoord_eq_ite_embeddingCoord, embeddingCoord_lift]
  unfold gT
  by_cases h0 : (InfinitePlace.mk ι).embedding = ι
  · rw [if_pos h0, h0]
    by_cases hp : Phi D j ι
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp, ← hT (cj D ι) (by have := (phi_xor D j (cj D ι)); rw [conjEmbedding_conj_self] at this; tauto), conjEmbedding_conj_self]
  · rw [if_neg h0]
    have h1 : cj D (InfinitePlace.mk ι).embedding = ι := by
      rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk ι)) with h | h
      · exact absurd h h0
      · exact h
    have hx0 := phi_xor D j (InfinitePlace.mk ι).embedding
    rw [h1] at hx0
    by_cases hp : Phi D j (InfinitePlace.mk ι).embedding
    · rw [if_pos hp, if_neg (hx0.mp hp), ← hT _ hp, h1]
    · rw [if_neg hp, if_pos (by tauto), h1, cG_cG]

def eG (A : Matrix (Fin D.N) (Fin D.N) ℂ) : GL (Fin D.N) ℂ := (Matrix.isUnit_exp A).unit

theorem expGL_val (A : Matrix (Fin D.N) (Fin D.N) ℂ) :
    ((eG D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A := rfl

theorem lieComponent_conjEmbedding (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y (cj D ι) = -(rl D j Y ι)ᴴ := by
  have h1 : ¬ Phi D j (cj D ι) := (phi_xor D j ι).mp h
  have h2 : Phi D j (cj D (cj D ι)) := by rw [conjEmbedding_conj_self]; exact h
  unfold rl
  rw [dif_neg h1, dif_pos h2, dif_pos h]
  congr 3
  exact congrArg _ (Subtype.ext (conjEmbedding_conj_self D ι))

theorem eG_rl_cj_eq_thGL_cG (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) :
    eG D (rl D j Y (cj D ι)) = inverseTransposeHom₄ (cG D (eG D (rl D j Y ι))) := by
  ext1
  rw [th_cG_val, Matrix.coe_units_inv, expGL_val, expGL_val, lieComponent_conjEmbedding D j Y ι h, Matrix.exp_neg,
    Matrix.exp_conjTranspose, Matrix.conjTranspose_nonsing_inv]

theorem ex_spec (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y) := by
  apply Classical.epsilon_spec (p := IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)))
  refine ⟨lift D (gT D j (fun ι => eG D (rl D j Y ι))), fun a b => lift_fin D _ a b, fun ι => ?_⟩
  rw [twistedCoord_lift D j _ (fun ι h => eG_rl_cj_eq_thGL_cG D j Y ι h)]
  rfl

theorem twistedCoord_mul_eq (ι : D.K →+* ℂ) (h h' : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (h * h') = twistedInfiniteCoordinate D j ι h * twistedInfiniteCoordinate D j ι h' := by
  rw [twistedCoord_eq_ite_embeddingCoord, twistedCoord_eq_ite_embeddingCoord, twistedCoord_eq_ite_embeddingCoord]; split_ifs <;> simp

theorem twistedCoord_inv (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι h⁻¹ = (twistedInfiniteCoordinate D j ι h)⁻¹ := by
  rw [twistedCoord_eq_ite_embeddingCoord, twistedCoord_eq_ite_embeddingCoord]; split_ifs <;> simp

def FinOne (h : RamanujanSelberg.G D.K D.N) : Prop := (h.val : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)).map (adeleToFiniteAdele D) = 1

theorem finOne_iff (h : RamanujanSelberg.G D.K D.N) : FinOne D h ↔ ∀ a b, (h.val a b).2 = if a = b then 1 else 0 := by
  unfold FinOne
  constructor
  · intro e a b; have := congrArg (fun M => M a b) e; rw [Matrix.one_apply] at this; exact this
  · intro e; refine Matrix.ext fun a b => ?_; rw [Matrix.one_apply]; exact e a b

theorem finOne_mul {h h' : RamanujanSelberg.G D.K D.N} (a : FinOne D h) (b : FinOne D h') : FinOne D (h * h') := by
  unfold FinOne at *; rw [Units.val_mul, Matrix.map_mul, a, b, mul_one]

theorem finOne_inv {h : RamanujanSelberg.G D.K D.N} (a : FinOne D h) : FinOne D h⁻¹ := by
  unfold FinOne at *
  have := congrArg (fun M => M.map (adeleToFiniteAdele D)) (Units.inv_mul h)
  simp only [Matrix.map_mul, a, mul_one] at this
  rw [this, Matrix.map_one _ (map_zero _) (map_one _)]

theorem eq_of_twistedCoord_eq {h h' : RamanujanSelberg.G D.K D.N} (a : FinOne D h) (b : FinOne D h')
    (e : ∀ ι, twistedInfiniteCoordinate D j ι h = twistedInfiniteCoordinate D j ι h') : h = h' := by
  rw [finOne_iff] at a b
  ext x y
  apply Prod.ext
  · funext w
    have key : ∀ v, InfinitePlace.mk w.embedding = v → (h.val x y).1 v = (h'.val x y).1 v := by
      rintro v rfl
      have e1 : rg D w.embedding h = rg D w.embedding h' := by
        have := e w.embedding
        rw [twistedCoord_eq_ite_embeddingCoord, twistedCoord_eq_ite_embeddingCoord] at this
        split_ifs at this
        · exact this
        · rw [← th_th D (rg D w.embedding h), this, th_th]
      have e2 := congrArg (fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) x y) e1
      exact (ext D w.embedding).injective e2
    exact key w (InfinitePlace.mk_embedding w)
  · show (h.val x y).2 = (h'.val x y).2
    rw [a, b]

theorem ex_fin (Y : RealLieAlgebraCoordinates D j) : FinOne D (ex D j Y) := (finOne_iff D _).mpr (ex_spec D j Y).1

theorem twistedCoord_archExp (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι (ex D j Y) = eG D (rl D j Y ι) := by
  ext1; exact (ex_spec D j Y).2 ι

theorem ex_eq {h : RamanujanSelberg.G D.K D.N} (Y : RealLieAlgebraCoordinates D j) (a : FinOne D h) (e : ∀ ι, twistedInfiniteCoordinate D j ι h = eG D (rl D j Y ι)) :
    ex D j Y = h := eq_of_twistedCoord_eq D j (ex_fin D j Y) a (fun ι => by rw [twistedCoord_archExp, e])

theorem eq_pm_map_fstH_map_sndH (M : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)) : M = pm D (M.map (adeleToInfiniteAdele D)) (M.map (adeleToFiniteAdele D)) := by
  ext a b; rfl

theorem fin_comm {h k : RamanujanSelberg.G D.K D.N} (a : FinOne D h)
    (b : (k.val : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)).map (adeleToInfiniteAdele D) = 1) : h * k = k * h := by
  ext1
  rw [Units.val_mul, Units.val_mul, eq_pm_map_fstH_map_sndH D h.val, eq_pm_map_fstH_map_sndH D k.val, prodMatrix_mul₃, prodMatrix_mul₃]
  unfold FinOne at a
  rw [a, b, mul_one, one_mul, mul_one, one_mul]

end ArtinGaloisProofs.drd
