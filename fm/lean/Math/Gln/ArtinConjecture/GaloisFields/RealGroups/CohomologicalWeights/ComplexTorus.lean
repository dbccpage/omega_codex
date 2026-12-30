import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.ConjugateTorus
set_option autoImplicit false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateTorusFrobenius
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

def resE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

theorem resE_not_real (ι : D.K →+* ℂ) : ¬ ComplexEmbedding.IsReal (resE D ι) := by
  intro h
  have hc : (InfinitePlace.mk (resE D ι)).IsComplex := IsTotallyComplex.isComplex _
  exact (InfinitePlace.not_isReal_iff_isComplex.2 hc) (InfinitePlace.isReal_mk_iff.2 h)

theorem not_real (ι : D.K →+* ℂ) : ¬ ComplexEmbedding.IsReal ι := by
  intro h
  apply resE_not_real D ι
  rw [ComplexEmbedding.isReal_iff] at h ⊢
  ext y
  have := RingHom.congr_fun h (IntermediateField.inclusion D.hEK y)
  simpa [resE, ComplexEmbedding.conjugate_coe_eq] using this

theorem isComplex_mk (ι : D.K →+* ℂ) : (InfinitePlace.mk ι).IsComplex :=
  InfinitePlace.not_isReal_iff_isComplex.1 fun h => not_real D ι (InfinitePlace.isReal_mk_iff.1 h)

theorem isComplex (w : InfinitePlace D.K) : w.IsComplex := by
  rw [← InfinitePlace.mk_embedding w]; exact isComplex_mk D _

theorem conjEmbedding_eq_conjugate₂ (ι : D.K →+* ℂ) : cj D ι = ComplexEmbedding.conjugate ι :=
  RingHom.ext fun x => by simp [cj, ComplexEmbedding.conjugate_coe_eq]

theorem conjEmbedding_ne_self₃ (ι : D.K →+* ℂ) : cj D ι ≠ ι := fun h =>
  not_real D ι (ComplexEmbedding.isReal_iff.2 (by rw [← conjEmbedding_eq_conjugate₂]; exact h))

theorem infinitePlace_mk_conjEmbedding (ι : D.K →+* ℂ) : InfinitePlace.mk (cj D ι) = InfinitePlace.mk ι := by
  rw [conjEmbedding_eq_conjugate₂]; exact InfinitePlace.mk_conjugate_eq ι

theorem conjEmbedding_conjEmbedding₅ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := RingHom.ext fun x => by simp [cj]

theorem emb_cases (ι : D.K →+* ℂ) : (InfinitePlace.mk ι).embedding = ι ∨ (InfinitePlace.mk ι).embedding = cj D ι := by
  rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk ι)) with h | h
  · exact Or.inl h
  · right; rw [conjEmbedding_eq_conjugate₂, ← h]; ext x; simp [ComplexEmbedding.conjugate_coe_eq]

theorem phi_iff (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) :
    Phi D j ι ↔ resE D ι = j.comp (algebraMap B.E DworkFamily.St.Qb) := by
  constructor
  · intro h; ext y
    exact h (IntermediateField.inclusion D.hEK y) y.2
  · intro h x hx
    exact RingHom.congr_fun h ⟨x, hx⟩

theorem phi_conjEmbedding_iff_not (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) : Phi D j (cj D ι) ↔ ¬ Phi D j ι := by
  rw [phi_iff, phi_iff]
  have hre : resE D (cj D ι) = ComplexEmbedding.conjugate (resE D ι) :=
    RingHom.ext fun y => by simp [resE, cj, ComplexEmbedding.conjugate_coe_eq]
  have hnr := resE_not_real D ι
  rw [hre]
  have hne : ComplexEmbedding.conjugate (resE D ι) ≠ resE D ι := fun h => hnr (ComplexEmbedding.isReal_iff.2 h)
  constructor
  · intro h1 h2; exact hne (h1.trans h2.symm)
  · intro h1
    by_contra h2
    have h3 : ({resE D ι, ComplexEmbedding.conjugate (resE D ι), j.comp (algebraMap B.E DworkFamily.St.Qb)} :
        Finset (B.E →+* ℂ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne.symm, h1⟩
    have hle := Finset.card_le_univ ({resE D ι, ComplexEmbedding.conjugate (resE D ι),
      j.comp (algebraMap B.E DworkFamily.St.Qb)} : Finset (B.E →+* ℂ))
    rw [h3, NumberField.Embeddings.card, B.dE] at hle
    omega

theorem twistedComponent_eq_ite₂ (j : DworkFamily.St.Qb →+* ℂ) (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e) (h : RamanujanSelberg.G D.K D.N)
    (ι : D.K →+* ℂ) (w : AutomorphicRepresentationsGL.CP D.K) (hw : w.1 = InfinitePlace.mk ι) :
    twistedInfiniteCoordinate D j ι h = (if Phi D j ι then id else ArtinGalois.Fam.inverseTransposeHom₄)
      (if w.1.embedding = ι then (e h).1.2 w else cjG ((e h).1.2 w)) := by
  obtain ⟨w, hwc⟩ := w
  simp only at hw
  subst hw
  have base : Matrix.GeneralLinearGroup.map
      ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))) h =
      if (InfinitePlace.mk ι).embedding = ι then (e h).1.2 ⟨_, hwc⟩ else cjG ((e h).1.2 ⟨_, hwc⟩) := by
    rw [((he h).2.1 ⟨_, hwc⟩)]
    unfold ext
    split_ifs <;> ext a b <;> rfl
  unfold twistedInfiniteCoordinate
  rw [base]
  split_ifs <;> rfl

theorem map_eq_tC_of_finite_part_eq_one (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e) (h : RamanujanSelberg.G D.K D.N)
    (hf : ∀ a b, (h.val a b).2 = if a = b then 1 else 0) : e h = tC (fun w => (e h).1.2 w) := by
  have h2 : (e h).2 = 1 := by
    rw [(he h).2.2]
    apply Units.ext; apply Matrix.ext; intro a b
    show (h.val a b).2 = (1 : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b
    rw [hf, Matrix.one_apply]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · funext w; exact absurd (isComplex D w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)
  · rw [h2]; rfl

theorem symm_fin (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : AutomorphicRepresentationsGL.CP D.K → GL (Fin D.N) ℂ) (a b : Fin D.N) :
    ((e.symm (tC t)).val a b).2 = if a = b then 1 else 0 := by
  have h1 := (he (e.symm (tC t))).2.2
  rw [ContinuousMulEquiv.apply_symm_apply] at h1
  have h2 := congrArg (fun g : GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => (g : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b) h1
  change (1 : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b = ((e.symm (tC t)).val a b).2 at h2
  rw [← h2, Matrix.one_apply]

end ArtinGaloisProofs.ConjugateTorusFrobenius
