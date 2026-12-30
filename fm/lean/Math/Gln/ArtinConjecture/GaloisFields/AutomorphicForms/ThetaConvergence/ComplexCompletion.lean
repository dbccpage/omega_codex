import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ComplexPlaceBound
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.ThetaRegularity
abbrev arE {k : Type} [Field k] [NumberField k] [IsCMField k] (w : InfinitePlace k) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
def adeleSingleInfinitePlace {k : Type} [Field k] [NumberField k] (w : InfinitePlace k) (z : w.Completion) : RamanujanSelberg.Ad k :=
  ((Pi.single w z : InfiniteAdeleRing k), (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))
end ArtinGaloisProofs.ThetaRegularity

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity
variable {k : Type} [Field k] [NumberField k] [IsCMField k]

theorem fst_mul_apply (x y : RamanujanSelberg.Ad k) (w : InfinitePlace k) : (x * y).1 w = x.1 w * y.1 w := rfl
theorem fst_add_apply (x y : RamanujanSelberg.Ad k) (w : InfinitePlace k) : (x + y).1 w = x.1 w + y.1 w := rfl
theorem fst_zero_apply (w : InfinitePlace k) : (0 : RamanujanSelberg.Ad k).1 w = 0 := rfl
theorem fst_one_apply (w : InfinitePlace k) : (1 : RamanujanSelberg.Ad k).1 w = 1 := rfl
theorem snd_mul' (x y : RamanujanSelberg.Ad k) : (x * y).2 = x.2 * y.2 := rfl

theorem adeleSingleInfinitePlace_mul (w : InfinitePlace k) (a b : w.Completion) : adeleSingleInfinitePlace w (a * b) = adeleSingleInfinitePlace w a * adeleSingleInfinitePlace w b :=
  Prod.ext (Pi.single_mul w a b)
    (show (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) = 0 * 0 from (mul_zero 0).symm)
theorem adeleSingleInfinitePlace_add (w : InfinitePlace k) (a b : w.Completion) : adeleSingleInfinitePlace w (a + b) = adeleSingleInfinitePlace w a + adeleSingleInfinitePlace w b :=
  Prod.ext (Pi.single_add w a b)
    (show (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) = 0 + 0 from (add_zero 0).symm)
theorem adeleSingleInfinitePlace_zero (w : InfinitePlace k) : adeleSingleInfinitePlace w 0 = 0 := Prod.ext (Pi.single_zero w) rfl
theorem adeleSingleInfinitePlace_fst_self (w : InfinitePlace k) (z : w.Completion) : (adeleSingleInfinitePlace w z).1 w = z := Pi.single_eq_same w z
theorem adeleSingleInfinitePlace_one_mul (w : InfinitePlace k) (x : RamanujanSelberg.Ad k) : adeleSingleInfinitePlace w 1 * x = adeleSingleInfinitePlace w (x.1 w) := by
  refine Prod.ext ?_ (show (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) * x.2 = 0 from zero_mul _)
  funext w'
  show Pi.single w (1 : w.Completion) w' * x.1 w' = Pi.single w (x.1 w) w'
  by_cases h : w' = w
  · subst h; simp
  · simp [Pi.single_apply, h]
theorem continuous_adeleSingleInfinitePlace (w : InfinitePlace k) : Continuous (adeleSingleInfinitePlace w) := by
  refine Continuous.prodMk (continuous_pi fun w' => ?_) continuous_const
  by_cases h : w' = w
  · subst h; simpa using continuous_id'
  · simpa [h] using continuous_const
theorem continuous_completionEquivComplex (w : InfinitePlace k) : Continuous (arE w) := by
  show Continuous (InfinitePlace.Completion.extensionEmbedding w)
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
theorem continuous_completionEquivComplex_symm (w : InfinitePlace k) : Continuous (arE w).symm :=
  (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (K := k) (v := w)
    (IsTotallyComplex.isComplex w)).symm.continuous
theorem completionEquivComplex_algebraMap (w : InfinitePlace k) (a : k) : arE w ((algebraMap k (RamanujanSelberg.Ad k) a).1 w) = w.embedding a := by
  simp [arE]

def inducedComplexRingHom (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (w w' : InfinitePlace k) (h1 : (c (adeleSingleInfinitePlace w 1)).1 w' = 1) : ℂ →+* ℂ where
  toFun z := arE w' ((c (adeleSingleInfinitePlace w ((arE w).symm z))).1 w')
  map_one' := by simp [h1]
  map_mul' a b := by simp [adeleSingleInfinitePlace_mul, fst_mul_apply]
  map_zero' := by simp [adeleSingleInfinitePlace_zero, fst_zero_apply]
  map_add' a b := by simp [adeleSingleInfinitePlace_add, fst_add_apply]

theorem inducedComplexRingHom_apply (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (w w' : InfinitePlace k) (h1 : (c (adeleSingleInfinitePlace w 1)).1 w' = 1) (z : ℂ) :
    inducedComplexRingHom c w w' h1 z = arE w' ((c (adeleSingleInfinitePlace w ((arE w).symm z))).1 w') := rfl

theorem continuous_inducedComplexRingHom (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hcc : Continuous c) (w w' : InfinitePlace k)
    (h1 : (c (adeleSingleInfinitePlace w 1)).1 w' = 1) : Continuous (inducedComplexRingHom c w w' h1) := by
  have : Continuous fun z : ℂ => arE w' ((c (adeleSingleInfinitePlace w ((arE w).symm z))).1 w') :=
    (continuous_completionEquivComplex w').comp ((continuous_apply w').comp (continuous_fst.comp
      (hcc.comp ((continuous_adeleSingleInfinitePlace w).comp (continuous_completionEquivComplex_symm w)))))
  exact this

theorem inducedComplexMap_embedding_eq_conj (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k)
    (hck : ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (w w' : InfinitePlace k) (h1 : (c (adeleSingleInfinitePlace w 1)).1 w' = 1) (a : k) :
    inducedComplexRingHom c w w' h1 (w.embedding a) = starRingEnd ℂ (w'.embedding a) := by
  rw [inducedComplexRingHom_apply, ← completionEquivComplex_algebraMap w a, RingEquiv.symm_apply_apply, ← adeleSingleInfinitePlace_one_mul, map_mul, hck]
  show arE w' ((c (adeleSingleInfinitePlace w 1)).1 w' * (algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k a)).1 w') = _
  rw [h1, one_mul, completionEquivComplex_algebraMap, IsCMField.complexEmbedding_complexConj]

theorem inducedComplexMap_eq_conj (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hcc : Continuous c)
    (hck : ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (w w' : InfinitePlace k) (h1 : (c (adeleSingleInfinitePlace w 1)).1 w' = 1) :
    w' = w ∧ ∀ z, inducedComplexRingHom c w w' h1 z = starRingEnd ℂ z := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (continuous_inducedComplexRingHom c hcc w w' h1) with h | h
  · have e : w.embedding = ComplexEmbedding.conjugate w'.embedding := by
      ext a
      have := inducedComplexMap_embedding_eq_conj c hck w w' h1 a
      rw [h, RingHom.id_apply] at this
      rw [this, ComplexEmbedding.conjugate_coe_eq]
    have hw : w' = w := by
      rw [← InfinitePlace.mk_embedding w, e, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    subst hw
    exfalso
    have hr : ComplexEmbedding.IsReal w'.embedding := e.symm
    exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w'))
      (InfinitePlace.isReal_iff.2 hr)
  · refine ⟨?_, fun z => by rw [h]⟩
    have e : w.embedding = w'.embedding := by
      ext a
      have := inducedComplexMap_embedding_eq_conj c hck w w' h1 a
      rw [h] at this
      exact (starRingEnd ℂ).injective this
    rw [← InfinitePlace.mk_embedding w, e, InfinitePlace.mk_embedding]

theorem conj_adeleSingleInfinitePlace_one_apply_self (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hcc : Continuous c)
    (hck : ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (hc0 : ∀ x : RamanujanSelberg.Ad k, x.2 = 0 → (c x).2 = 0) (w : InfinitePlace k) : (c (adeleSingleInfinitePlace w 1)).1 w = 1 := by
  have hid : ∀ w', (c (adeleSingleInfinitePlace w 1)).1 w' * (c (adeleSingleInfinitePlace w 1)).1 w' = (c (adeleSingleInfinitePlace w 1)).1 w' := fun w' => by
    rw [← fst_mul_apply, ← map_mul, ← adeleSingleInfinitePlace_mul, one_mul]
  have h01 : ∀ w', (c (adeleSingleInfinitePlace w 1)).1 w' = 0 ∨ (c (adeleSingleInfinitePlace w 1)).1 w' = 1 := fun w' => by
    have h := hid w'
    by_cases h0 : (c (adeleSingleInfinitePlace w 1)).1 w' = 0
    · exact Or.inl h0
    · right
      have := mul_left_cancel₀ h0 (h.trans (mul_one _).symm)
      exact this
  by_contra hne
  have hz : c (adeleSingleInfinitePlace w 1) = 0 := by
    refine Prod.ext (funext fun w' => ?_) (hc0 _ rfl)
    rcases h01 w' with h | h
    · exact h
    · exact absurd ((inducedComplexMap_eq_conj c hcc hck w w' h).1 ▸ h) hne
  have : adeleSingleInfinitePlace w (1 : w.Completion) = 0 := c.injective (hz.trans c.map_zero.symm)
  have := congrArg (fun x : RamanujanSelberg.Ad k => x.1 w) this
  simp only [adeleSingleInfinitePlace_fst_self] at this
  exact one_ne_zero this

theorem c_inf (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hcc : Continuous c)
    (hck : ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (hc0 : ∀ x : RamanujanSelberg.Ad k, x.2 = 0 → (c x).2 = 0) (w : InfinitePlace k) (x : RamanujanSelberg.Ad k) :
    arE w ((c x).1 w) = starRingEnd ℂ (arE w (x.1 w)) := by
  have h1 := conj_adeleSingleInfinitePlace_one_apply_self c hcc hck hc0 w
  have e : (c x).1 w = (c (adeleSingleInfinitePlace w (x.1 w))).1 w := by
    rw [← adeleSingleInfinitePlace_one_mul, map_mul, fst_mul_apply, h1, one_mul]
  rw [e, ← (inducedComplexMap_eq_conj c hcc hck w w h1).2, inducedComplexRingHom_apply, RingEquiv.symm_apply_apply]
end ArtinGaloisProofs.ArchimedeanLieRegularity
