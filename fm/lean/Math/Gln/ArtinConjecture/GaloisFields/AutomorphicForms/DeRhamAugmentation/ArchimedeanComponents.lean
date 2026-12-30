import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamAugmentation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

lemma conjEmbedding_involution (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

lemma conjugate_eq_conjEmbedding (ι : D.K →+* ℂ) : ComplexEmbedding.conjugate ι = cj D ι := by
  ext x; simp [cj]

lemma E_not_real (ι : D.K →+* ℂ) : ∃ x : D.K, (x : DworkFamily.St.Qb) ∈ B.E ∧ starRingEnd ℂ (ι x) ≠ ι x := by
  let ιE : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  have hc : (InfinitePlace.mk ιE).IsComplex := IsTotallyComplex.isComplex _
  rw [InfinitePlace.isComplex_mk_iff] at hc
  by_contra hn
  push Not at hn
  apply hc
  ext y
  have := hn (IntermediateField.inclusion D.hEK y) y.2
  simpa [ιE, ComplexEmbedding.conjugate_coe_eq] using this

lemma not_both (ι : D.K →+* ℂ) (h : Phi D j ι) (h' : Phi D j (cj D ι)) : False := by
  obtain ⟨x, hx, hne⟩ := E_not_real D ι
  apply hne
  have e1 := h x hx
  have e2 := h' x hx
  simp only [cj, RingHom.coe_comp, Function.comp_apply] at e2
  rw [e2, e1]

lemma conjEmbedding_ne (ι : D.K →+* ℂ) : cj D ι ≠ ι := by
  intro h
  obtain ⟨x, _, hne⟩ := E_not_real D ι
  apply hne
  have := congrArg (fun φ : D.K →+* ℂ => φ x) h
  simpa [cj] using this

lemma at_least (ι : D.K →+* ℂ) (h : ¬ Phi D j ι) : Phi D j (cj D ι) := by
  let A : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  let A' : B.E →+* ℂ := (cj D ι).comp (IntermediateField.inclusion D.hEK).toRingHom
  let J : B.E →+* ℂ := j.comp (B.E.val.toRingHom)
  have key : ∀ φ : D.K →+* ℂ, φ.comp (IntermediateField.inclusion D.hEK).toRingHom = J → Phi D j φ := by
    intro φ hφ x hx
    have := congrArg (fun ψ : B.E →+* ℂ => ψ ⟨(x : DworkFamily.St.Qb), hx⟩) hφ
    have hi : IntermediateField.inclusion D.hEK ⟨(x : DworkFamily.St.Qb), hx⟩ = x := Subtype.ext rfl
    simpa [J, hi] using this
  have hAA : A ≠ A' := by
    intro hA
    obtain ⟨x, hx, hne⟩ := E_not_real D ι
    apply hne
    have := congrArg (fun ψ : B.E →+* ℂ => ψ ⟨(x : DworkFamily.St.Qb), hx⟩) hA
    simp [A, A', cj] at this
    exact this.symm
  have hJA : J ≠ A := fun hh => h (key ι hh.symm)
  by_contra hn
  have hJA' : J ≠ A' := fun hh => hn (key (cj D ι) hh.symm)
  have h3 : ({A, A', J} : Finset (B.E →+* ℂ)).card = 3 :=
    Finset.card_eq_three.mpr ⟨A, A', J, hAA, hJA.symm, hJA'.symm, rfl⟩
  have hle := Finset.card_le_univ ({A, A', J} : Finset (B.E →+* ℂ))
  rw [h3, Embeddings.card, B.dE] at hle
  omega

variable {D} in
lemma gl_mul_inv_apply {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (a : GL n R) (x y : n) :
    ∑ c, (a : Matrix n n R) x c * (a : Matrix n n R)⁻¹ c y = if x = y then 1 else 0 := by
  rw [← Matrix.coe_units_inv, ← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]

variable {D} in
lemma gl_inv_mul_apply {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (a : GL n R) (x y : n) :
    ∑ c, (a : Matrix n n R)⁻¹ x c * (a : Matrix n n R) c y = if x = y then 1 else 0 := by
  rw [← Matrix.coe_units_inv, ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]

def pr {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (a : GL n R) (b : GL n S) :
    GL n (R × S) :=
  ⟨Matrix.of fun x y => ((a : Matrix n n R) x y, (b : Matrix n n S) x y),
   Matrix.of fun x y => (((a⁻¹ : GL n R) : Matrix n n R) x y, ((b⁻¹ : GL n S) : Matrix n n S) x y), by
    ext x y
    · simp [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, gl_mul_inv_apply, apply_ite Prod.fst]
    · simp [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, gl_mul_inv_apply, apply_ite Prod.snd], by
    ext x y
    · simp [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, gl_inv_mul_apply, apply_ite Prod.fst]
    · simp [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, gl_inv_mul_apply, apply_ite Prod.snd]⟩

variable {D} in
lemma prodGL_mul_mul {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (a a' : GL n R)
    (b b' : GL n S) : pr (a * a') (b * b') = pr a b * pr a' b' := by
  refine Units.ext (Matrix.ext fun x y => Prod.ext ?_ ?_)
  · simp [pr, Matrix.mul_apply, Prod.fst_sum]
  · simp [pr, Matrix.mul_apply, Prod.snd_sum]

def glOfPiRings {n : Type} [Fintype n] [DecidableEq n] {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
    (g : ∀ i, GL n (R i)) : GL n (∀ i, R i) :=
  ⟨Matrix.of fun x y i => (g i : Matrix n n (R i)) x y,
   Matrix.of fun x y i => (((g i)⁻¹ : GL n (R i)) : Matrix n n (R i)) x y, by
    ext x y i
    simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_apply, gl_mul_inv_apply, apply_ite (fun f : ∀ i, R i => f i)],
   by
    ext x y i
    simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_apply, gl_inv_mul_apply, apply_ite (fun f : ∀ i, R i => f i)]⟩

def rawH (ι : D.K →+* ℂ) : RamanujanSelberg.G D.K D.N →* GL (Fin D.N) ℂ :=
  Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _)))

def twistedCoordHom (ι : D.K →+* ℂ) : RamanujanSelberg.G D.K D.N →* GL (Fin D.N) ℂ :=
  if Phi D j ι then rawH D ι else inverseTransposeHom₄.comp (rawH D ι)

lemma twistedCoord_eq_twistedCoordHom (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι h = twistedCoordHom D j ι h := by
  unfold twistedInfiniteCoordinate twistedCoordHom rawH; split_ifs <;> rfl

lemma embeddingCoord_apply (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) (x y : Fin D.N) :
    (rawH D ι h : Matrix (Fin D.N) (Fin D.N) ℂ) x y = ext D ι (((h : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) x y).1 (InfinitePlace.mk ι)) := rfl

lemma inverseTranspose_injective {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X Y : GL n R)
    (h : inverseTransposeHom₄ X = inverseTransposeHom₄ Y) : X = Y := by
  have h1 := congrArg (fun u : GL n R => ((u : Matrix n n R)ᵀ)) h
  simp only [inverseTransposeHom₄, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.transpose_transpose] at h1
  exact inv_injective (Units.ext h1)

lemma extendEmbedding_conjEmbedding (ι ι' : D.K →+* ℂ) (hι : cj D ι = ι') (y : InfiniteAdeleRing D.K) :
    ext D ι' (y (InfinitePlace.mk ι')) = starRingEnd ℂ (ext D ι (y (InfinitePlace.mk ι))) := by
  subst hι
  have hm : InfinitePlace.mk (cj D ι) = InfinitePlace.mk ι := by
    rw [← conjugate_eq_conjEmbedding]; exact InfinitePlace.mk_conjugate_eq ι
  have hne := conjEmbedding_ne D ι
  unfold ext
  rw [hm]
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · rw [he]
    have h2 : ¬ ι = cj D ι := fun h => hne h.symm
    simp only [h2, if_false, if_true, RingHom.coe_comp, Function.comp_apply]
  · rw [he, conjugate_eq_conjEmbedding]
    have : ¬ cj D ι = ι := hne
    simp [this]

lemma rawH_cj_eq_map_conj (ι ι' : D.K →+* ℂ) (hι : cj D ι = ι') (g : RamanujanSelberg.G D.K D.N) :
    rawH D ι' g = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (rawH D ι g) := by
  ext x y
  rw [embeddingCoord_apply, extendEmbedding_conjEmbedding D ι ι' hι]
  rfl

lemma twistedCoordHom_cj_eq_thGL_map_conj (ι ι' : D.K →+* ℂ) (hι : cj D ι = ι') (hP : Phi D j ι) (g : RamanujanSelberg.G D.K D.N) :
    twistedCoordHom D j ι' g = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (twistedCoordHom D j ι g)) := by
  have hP' : ¬ Phi D j ι' := fun h => not_both D j ι hP (hι ▸ h)
  simp only [twistedCoordHom, hP, hP', if_false, if_true, MonoidHom.comp_apply]
  rw [rawH_cj_eq_map_conj D ι ι' hι]

lemma all_complex (v : InfinitePlace D.K) : v.IsComplex := by
  rw [← InfinitePlace.mk_embedding v, InfinitePlace.isComplex_mk_iff, ComplexEmbedding.isReal_iff, conjugate_eq_conjEmbedding]
  exact conjEmbedding_ne D _

def psi (v : InfinitePlace D.K) : v.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (all_complex D v)

lemma extensionEmbedding_equiv_symm (v : InfinitePlace D.K) (z : ℂ) :
    InfinitePlace.Completion.extensionEmbedding v ((psi D v).symm z) = z := by
  rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply (all_complex D v)]
  exact (psi D v).apply_symm_apply z

def RawEmbeddingCoordinates (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) : GL (Fin D.N) ℂ :=
  if h : Phi D j ι then M ⟨ι, h⟩ else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (M ⟨cj D ι, at_least D j ι h⟩)

lemma map_conj_conj (X : GL (Fin D.N) ℂ) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) X) = X := by
  ext a b; simp

lemma map_conj_Rr_cj (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (RawEmbeddingCoordinates D j M (cj D ι)) = RawEmbeddingCoordinates D j M ι := by
  by_cases h : Phi D j ι
  · have h' : ¬ Phi D j (cj D ι) := fun h' => not_both D j ι h h'
    have hM : M ⟨cj D (cj D ι), at_least D j (cj D ι) h'⟩ = M ⟨ι, h⟩ := congrArg M (Subtype.ext (conjEmbedding_involution D ι))
    simp only [RawEmbeddingCoordinates, h, h', dif_pos, dif_neg, not_false_eq_true, hM, map_conj_conj]
  · have h' := at_least D j ι h
    simp only [RawEmbeddingCoordinates, h, h', dif_pos, dif_neg, not_false_eq_true]

def aOf (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) : GL (Fin D.N) (InfiniteAdeleRing D.K) :=
  glOfPiRings (fun v : InfinitePlace D.K => Matrix.GeneralLinearGroup.map (psi D v).symm.toRingHom (RawEmbeddingCoordinates D j M v.embedding))

def hOf (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N := pr (aOf D j M) (1 : FiniteAdelicGL₁₁ D)

lemma embeddingCoord_archElement (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) : rawH D ι (hOf D j M) = RawEmbeddingCoordinates D j M ι := by
  ext x y
  rw [embeddingCoord_apply]
  show ext D ι ((psi D (InfinitePlace.mk ι)).symm ((RawEmbeddingCoordinates D j M (InfinitePlace.mk ι).embedding : Matrix _ _ ℂ) x y)) = _
  unfold ext
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · simp only [he, if_true, extensionEmbedding_equiv_symm]
  · have h2 : ¬ cj D ι = ι := conjEmbedding_ne D ι
    rw [he, conjugate_eq_conjEmbedding]
    simp only [h2, if_false, RingHom.coe_comp, Function.comp_apply, extensionEmbedding_equiv_symm]
    rw [← map_conj_Rr_cj D j M ι]
    simp

lemma twistedCoordHom_hOf (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) (ι : EmbeddingsInPhi D j) : twistedCoordHom D j ι.1 (hOf D j M) = M ι := by
  simp only [twistedCoordHom, ι.2, if_true, embeddingCoord_archElement, RawEmbeddingCoordinates, dif_pos]

lemma finitePart_prod (a : GL (Fin D.N) (InfiniteAdeleRing D.K)) (g : FiniteAdelicGL₁₁ D) : adelicFinitePart D (pr a g) = g := by
  ext x y; rfl

lemma finitePart_archElement (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) : adelicFinitePart D (hOf D j M) = 1 := finitePart_prod D _ _

lemma infinite_entry_eq_of_embeddingCoord_eq (ι : D.K →+* ℂ) (g g' : RamanujanSelberg.G D.K D.N) (x y : Fin D.N)
    (h : rawH D ι g = rawH D ι g') :
    ((g : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) x y).1 (InfinitePlace.mk ι) =
      ((g' : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) x y).1 (InfinitePlace.mk ι) := by
  have := congrArg (fun u : GL (Fin D.N) ℂ => (u : Matrix _ _ ℂ) x y) h
  simp only [embeddingCoord_apply] at this
  exact (ext D ι).injective this

lemma eq_of_finitePart_twistedCoordHom (g g' : RamanujanSelberg.G D.K D.N) (hf : adelicFinitePart D g = adelicFinitePart D g')
    (ht : ∀ ι, Phi D j ι → twistedCoordHom D j ι g = twistedCoordHom D j ι g') : g = g' := by
  have hr : ∀ ι, rawH D ι g = rawH D ι g' := by
    intro ι
    by_cases h : Phi D j ι
    · simpa [twistedCoordHom, h] using ht ι h
    · have h1 := at_least D j ι h
      have := ht _ h1
      simp only [twistedCoordHom, h1, if_true] at this
      rw [rawH_cj_eq_map_conj D (cj D ι) ι (conjEmbedding_involution D ι), rawH_cj_eq_map_conj D (cj D ι) ι (conjEmbedding_involution D ι) g', this]
  refine Units.ext (Matrix.ext fun x y => Prod.ext ?_ ?_)
  · funext v
    obtain ⟨ι, rfl⟩ : ∃ ι, InfinitePlace.mk ι = v := ⟨v.embedding, InfinitePlace.mk_embedding v⟩
    exact infinite_entry_eq_of_embeddingCoord_eq D ι g g' x y (hr ι)
  · exact congrArg (fun u : FiniteAdelicGL₁₁ D => u.val x y) hf

lemma twistedCoordHom_of_fst (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N)
    (hh : ∀ a b, ((h : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).1 = if a = b then 1 else 0) :
    twistedCoordHom D j ι h = 1 := by
  have : rawH D ι h = 1 := by
    ext a b
    rw [embeddingCoord_apply, hh]
    by_cases hab : a = b
    · subst hab; simp only [if_true, Units.val_one, Matrix.one_apply_eq]; exact map_one (ext D ι)
    · simp only [hab, if_false, Units.val_one, ne_eq, not_false_eq_true, Matrix.one_apply_ne]; exact map_zero (ext D ι)
  unfold twistedCoordHom; split_ifs <;> simp [this]

lemma finitePart_eq_one_of_snd (h : RamanujanSelberg.G D.K D.N)
    (hh : ∀ a b, ((h : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).2 = if a = b then 1 else 0) :
    adelicFinitePart D h = 1 := by
  ext a b
  rw [Units.val_one, Matrix.one_apply, ← hh a b]
  rfl

lemma coe_eU_eq_exp (A : Matrix (Fin D.N) (Fin D.N) ℂ) :
    ((eU D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A := by
  unfold eU
  exact Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
    ⟨(Matrix.isUnit_exp A).unit, rfl⟩

lemma expUnit_zero₄ : eU D (0 : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 :=
  Units.ext (by rw [coe_eU_eq_exp, NormedSpace.exp_zero]; rfl)

lemma expUnit_inv (A : Matrix (Fin D.N) (Fin D.N) ℂ) : (eU D A)⁻¹ = eU D (-A) :=
  Units.ext (by rw [Matrix.coe_units_inv, coe_eU_eq_exp, coe_eU_eq_exp, Matrix.exp_neg])

lemma eU_add_smul_eq_mul (s t : ℂ) (A : Matrix (Fin D.N) (Fin D.N) ℂ) :
    eU D ((s + t) • A) = eU D (s • A) * eU D (t • A) :=
  Units.ext (by
    rw [Units.val_mul, coe_eU_eq_exp, coe_eU_eq_exp, coe_eU_eq_exp, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t))

lemma lieComponent_of_mem (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y ι = Matrix.of (Y ⟨ι, h⟩) := by
  unfold rl; rw [dif_pos h]

lemma rl_of_not_phi_eq_neg_conjTranspose (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : ¬ Phi D j ι) :
    rl D j Y ι = -(Matrix.of (Y ⟨cj D ι, at_least D j ι h⟩))ᴴ := by
  unfold rl; rw [dif_neg h, dif_pos (at_least D j ι h)]

lemma lieComponent_smul (c : ℝ) (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j (c • Y) ι = (c : ℂ) • rl D j Y ι := by
  by_cases h : Phi D j ι
  · rw [lieComponent_of_mem D j _ ι h, lieComponent_of_mem D j _ ι h]; ext a b; simp [Complex.real_smul]
  · rw [rl_of_not_phi_eq_neg_conjTranspose D j _ ι h, rl_of_not_phi_eq_neg_conjTranspose D j _ ι h]; ext a b; simp [Complex.real_smul, Matrix.conjTranspose_apply]

lemma lieComponent_zero (ι : D.K →+* ℂ) : rl D j 0 ι = 0 := by
  have := lieComponent_smul D j 0 0 ι
  simpa using this

lemma exists_inf (Y : RealLieAlgebraCoordinates D j) : ∃ h, IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) h := by
  refine ⟨hOf D j (fun ι => eU D (Matrix.of (Y ι))), fun a b => ?_, fun ι => ?_⟩
  · show (1 : FiniteAdelicGL₁₁ D).val a b = _
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  · show _ = NormedSpace.exp (rl D j Y ι)
    rw [twistedCoord_eq_twistedCoordHom]
    by_cases h : Phi D j ι
    · have := twistedCoordHom_hOf D j (fun ι => eU D (Matrix.of (Y ι))) ⟨ι, h⟩
      simp only at this
      rw [this, coe_eU_eq_exp, lieComponent_of_mem D j Y ι h]
    · have h1 := at_least D j ι h
      have := twistedCoordHom_hOf D j (fun ι => eU D (Matrix.of (Y ι))) ⟨cj D ι, h1⟩
      simp only at this
      rw [twistedCoordHom_cj_eq_thGL_map_conj D j (cj D ι) ι (conjEmbedding_involution D ι) h1, this, rl_of_not_phi_eq_neg_conjTranspose D j Y ι h]
      simp only [inverseTransposeHom₄, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.coe_units_inv]
      rw [Matrix.transpose_nonsing_inv, Matrix.exp_neg, Matrix.exp_conjTranspose, ← coe_eU_eq_exp]
      rfl

lemma ex_spec (Y : RealLieAlgebraCoordinates D j) : IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)) (ex D j Y) :=
  Classical.epsilon_spec (exists_inf D j Y)

lemma twistedCoordHom_ex (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : twistedCoordHom D j ι (ex D j Y) = eU D (rl D j Y ι) :=
  Units.ext (by rw [← twistedCoord_eq_twistedCoordHom, (ex_spec D j Y).2 ι, coe_eU_eq_exp])

lemma finitePart_archExp (Y : RealLieAlgebraCoordinates D j) : adelicFinitePart D (ex D j Y) = 1 := finitePart_eq_one_of_snd D _ (ex_spec D j Y).1

lemma ex_zero : ex D j 0 = 1 := by
  apply eq_of_finitePart_twistedCoordHom D j
  · rw [finitePart_archExp, map_one]
  · intro ι _
    rw [twistedCoordHom_ex, map_one]
    have : rl D j 0 ι = 0 := lieComponent_zero D j ι
    rw [this, expUnit_zero₄]

lemma ex_add (s t : ℝ) (Y : RealLieAlgebraCoordinates D j) : ex D j ((s + t) • Y) = ex D j (s • Y) * ex D j (t • Y) := by
  apply eq_of_finitePart_twistedCoordHom D j
  · rw [map_mul, finitePart_archExp, finitePart_archExp, finitePart_archExp, mul_one]
  · intro ι _
    rw [map_mul, twistedCoordHom_ex, twistedCoordHom_ex, twistedCoordHom_ex, lieComponent_smul, lieComponent_smul, lieComponent_smul]
    push_cast
    exact eU_add_smul_eq_mul D _ _ _

lemma finitePart_rationalPointsToAdelic (γ : GL (Fin D.N) D.K) : adelicFinitePart D (rationalPointsToAdelic D γ) = iK D γ := by
  ext x y; rfl

lemma ext_coe (ι : D.K →+* ℂ) (z : D.K) :
    ext D ι (algebraMap D.K (InfiniteAdeleRing D.K) z (InfinitePlace.mk ι)) = ι z := by
  unfold ext
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · simp only [he, if_true]
    rw [InfiniteAdeleRing.algebraMap_apply]
    erw [InfinitePlace.Completion.extensionEmbedding_coe]
    simp [he]
  · have h2 : ¬ cj D ι = ι := conjEmbedding_ne D ι
    rw [he, conjugate_eq_conjEmbedding]
    simp only [h2, if_false, RingHom.coe_comp, Function.comp_apply]
    rw [InfiniteAdeleRing.algebraMap_apply]
    erw [InfinitePlace.Completion.extensionEmbedding_coe]
    simp [he, conjugate_eq_conjEmbedding, cj]

lemma embeddingCoord_rationalPointsToAdelic (ι : D.K →+* ℂ) (γ : GL (Fin D.N) D.K) :
    rawH D ι (rationalPointsToAdelic D γ) = Matrix.GeneralLinearGroup.map ι γ := by
  ext x y
  rw [embeddingCoord_apply]
  exact ext_coe D ι _

lemma twistedCoordHom_iKA (ι : D.K →+* ℂ) (γ : GL (Fin D.N) D.K) :
    twistedCoordHom D j ι (rationalPointsToAdelic D γ) = if Phi D j ι then Matrix.GeneralLinearGroup.map ι γ
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map ι γ) := by
  unfold twistedCoordHom; split_ifs <;> simp [embeddingCoord_rationalPointsToAdelic]

end ArtinGaloisProofs.DeRhamAugmentation₂
