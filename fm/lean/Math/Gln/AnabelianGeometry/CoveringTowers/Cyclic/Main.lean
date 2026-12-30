import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Model
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Monad
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Persistence
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Reduction
import Gln.AnabelianGeometry.CoveringTowers.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

theorem Cyclic.hasTrace_conj {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {f : Module.End S M} {t : S} (h : HasTrace f t) (e : M ≃ₗ[S] N) :
    HasTrace (e.conj f) t := by
  rw [HasTrace, ← h, ← LinearMap.trace_conj' _ (e.baseChange S (FractionRing S) M N)]
  congr 1
  ext
  simp [LinearEquiv.conj_apply]

theorem cyclicStep : CyclicStep := by
  intro p r _ T T₀ _ _ _ _ _ _ j σ c C _ K₀ r₀ τ hp hr hg hτ h
  have := c.isFree_up
  have := c.isFree_down
  obtain ⟨M, _, _, ⟨m⟩⟩ := Cyclic.Data.exists_model ⟨j, σ, c, K₀, r₀, τ, hp, hr, hg, hτ, h⟩
  obtain ⟨R⟩ := m.nonempty_reduction
  obtain ⟨K, e, f, hf⟩ := R.isCrowell
  refine ⟨K, e.conjRingEquiv.toMonoidHom.comp R.rep, f, fun n => Cyclic.hasTrace_conj (R.hasTrace n) e,
    R.isGood K e, fun n v => ?_⟩
  refine (hf (R.rep n (e.symm v))).trans ?_
  rw [R.hom_rep, ← hf, e.apply_symm_apply]

end MainClauses.AnabelianReciprocity.Tower
