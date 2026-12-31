import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.FourierSupportCommutation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitePartSingle
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators InfinitePlace InfinitePlace.Completion

variable {k : Type} [Field k] [NumberField k]

lemma not_ringHom_complex_real₂ (f : ℂ →+* ℝ) : False := by
  have h : f I * f I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f I)]

lemma infinitePart_single_of_isReal (v : InfinitePlace k) (hv : v.IsReal) (z : v.Completion) :
    pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) v z, 0) : Ad k)
      = (Pi.single ⟨v, hv⟩ (extensionEmbeddingOfIsReal hv z), 0) := by
  have : pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) v z, 0) : Ad k)
      = (fun (w : {w : InfinitePlace k // IsReal w}) => extensionEmbeddingOfIsReal w.2 (Pi.single (M := fun w : InfinitePlace k => w.Completion) v z w.1),
         fun (w : {w : InfinitePlace k // IsComplex w}) => extensionEmbedding w.1 (Pi.single (M := fun w : InfinitePlace k => w.Completion) v z w.1)) := rfl
  rw [this]
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · obtain ⟨w, hw⟩ := w
    by_cases h : w = v
    · subst h; simp
    · have h' : (⟨w, hw⟩ : {w : InfinitePlace k // IsReal w}) ≠ ⟨v, hv⟩ := fun e => h (congrArg Subtype.val e)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  · obtain ⟨w, hw⟩ := w
    have h : w ≠ v := fun e => (not_isReal_iff_isComplex.2 hw) (e ▸ hv)
    simp [Pi.single_eq_of_ne h]

lemma infinitePart_single_of_isComplex (v : InfinitePlace k) (hv : v.IsComplex) (z : v.Completion) :
    pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) v z, 0) : Ad k)
      = (0, Pi.single ⟨v, hv⟩ (extensionEmbedding v z)) := by
  have : pinf ((Pi.single (M := fun w : InfinitePlace k => w.Completion) v z, 0) : Ad k)
      = (fun (w : {w : InfinitePlace k // IsReal w}) => extensionEmbeddingOfIsReal w.2 (Pi.single (M := fun w : InfinitePlace k => w.Completion) v z w.1),
         fun (w : {w : InfinitePlace k // IsComplex w}) => extensionEmbedding w.1 (Pi.single (M := fun w : InfinitePlace k => w.Completion) v z w.1)) := rfl
  rw [this]
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · obtain ⟨w, hw⟩ := w
    have h : w ≠ v := fun e => (not_isReal_iff_isComplex.2 hv) (e ▸ hw)
    simp [Pi.single_eq_of_ne h]
  · obtain ⟨w, hw⟩ := w
    by_cases h : w = v
    · subst h; simp
    · have h' : (⟨w, hw⟩ : {w : InfinitePlace k // IsComplex w}) ≠ ⟨v, hv⟩ := fun e => h (congrArg Subtype.val e)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

lemma extensionEmbedding_algebraMap₂ (v : InfinitePlace k) (x : k) : extensionEmbedding v (algebraMap k _ x) = v.embedding x :=
  extensionEmbedding_coe v ((WithAbs.equiv v.1).symm x)

lemma dens (v : InfinitePlace k) : DenseRange (algebraMap k v.Completion) := by
  have h := denseRange_coe v
  have : (algebraMap k v.Completion : k → v.Completion) ∘ (WithAbs.equiv v.1) = ((↑) : WithAbs v.1 → v.Completion) := rfl
  rw [← this] at h
  exact DenseRange.of_comp h

lemma agree (v : InfinitePlace k) (f g : v.Completion → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : k, f (algebraMap k _ x) = g (algebraMap k _ x)) : f = g :=
  (dens v).equalizer hf hg (funext h)

theorem main : ArchimedeanPlaceCoordinates := by
  intro k _ _ σ
  refine ⟨fun e t => ?_, fun e he hσ t => ?_⟩
  · by_cases hv : (InfinitePlace.mk σ).IsReal
    · rw [infinitePart_single_of_isReal _ hv, uS, dif_pos hv]
      have : ((extensionEmbeddingOfIsReal hv).comp e.symm.toRingHom) = RingHom.id ℝ := Subsingleton.elim _ _
      have h2 := congrArg (fun f : ℝ →+* ℝ => f t) this
      simp only [RingHom.comp_apply, RingHom.id_apply] at h2
      rw [ofReal_re]
      exact congrArg (fun a => (Pi.single _ a, 0)) h2
    · exact (not_ringHom_complex_real₂ (e.toRingHom.comp (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 hv)).symm.toRingHom)).elim
  · by_cases hv : (InfinitePlace.mk σ).IsReal
    · exact (not_ringHom_complex_real₂ ((ringEquivRealOfIsReal hv).toRingHom.comp e.symm.toRingHom)).elim
    · rw [infinitePart_single_of_isComplex _ (not_isReal_iff_isComplex.1 hv), uS, dif_neg hv]
      have hc := (isometry_extensionEmbedding (InfinitePlace.mk σ)).continuous
      congr 2
      split_ifs with h
      · have := agree _ (extensionEmbedding (InfinitePlace.mk σ)) e hc he (fun x => by rw [extensionEmbedding_algebraMap₂, hσ, h])
        rw [congrFun this, e.apply_symm_apply]
      · have h3 : ComplexEmbedding.conjugate (InfinitePlace.mk σ).embedding = σ :=
          ((InfinitePlace.embedding_mk_eq σ).resolve_left h ▸ by simp)
        have := agree _ (extensionEmbedding (InfinitePlace.mk σ)) (fun z => conj (e z)) hc
          (continuous_conj.comp he) (fun x => by
            rw [extensionEmbedding_algebraMap₂, hσ, ← h3]; simp)
        rw [congrFun this, e.apply_symm_apply]

end GeneralLinearForms.Proofs₂.InfinitePartSingle
