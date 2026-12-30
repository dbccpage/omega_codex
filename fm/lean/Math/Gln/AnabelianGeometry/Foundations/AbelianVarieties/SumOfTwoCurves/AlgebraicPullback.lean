import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.TranscendentalExchange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open scoped IntermediateField.algebraAdjoinAdjoin

theorem AlgebraicAscentPullback.alg_up {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M N : IntermediateField K Ω} (h : M ≤ N) {a : Ω} (ha : IsAlgebraic M a) : IsAlgebraic N a := by
  let N' : IntermediateField M Ω := IntermediateField.extendScalars h
  have : IsAlgebraic N' a := ha.extendScalars (algebraMap M N').injective
  exact this

theorem AlgebraicAscentPullback.pull {R E Ω : Type} [Field R] [Field E] [Field Ω] [Algebra R E] [Algebra R Ω]
    (g : E →ₐ[R] Ω) (S : Subalgebra R E) {e : E} (h : IsAlgebraic (S.map g) (g e)) :
    IsAlgebraic S e := by
  have hg : Function.Injective g := g.toRingHom.injective
  let φ : S ≃ₐ[R] S.map g := Subalgebra.equivMapOfInjective S g hg
  obtain ⟨q, hq0, hq⟩ := h
  refine ⟨q.map φ.symm.toRingHom, ?_, ?_⟩
  · intro h0
    apply hq0
    have := congrArg (Polynomial.map φ.toRingHom) h0
    rw [Polynomial.map_map, Polynomial.map_zero] at this
    have e : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ := by
      ext z; simp
    rwa [e, Polynomial.map_id] at this
  · apply hg
    rw [map_zero, ← hq, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    change g.toRingHom (Polynomial.eval₂ _ e q) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    ext z
    obtain ⟨w, hw⟩ := φ.surjective z
    subst hw
    simp only [RingHom.comp_apply]
    change g (algebraMap S E (φ.symm (φ w))) = ((φ w : S.map g) : Ω)
    rw [AlgEquiv.symm_apply_apply]
    rfl

end PadicSections.G.Mv
