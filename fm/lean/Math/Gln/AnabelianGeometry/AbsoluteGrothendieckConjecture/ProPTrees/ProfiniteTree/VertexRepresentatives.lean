import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.OrbitCount

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tr_reps_main : ExistsRepresentatives p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hT
  have : Finite (orbitRel.Quotient F V) := finite_vertex_orbits_of_tree p c o t hT
  let e := Finite.equivFin (orbitRel.Quotient F V)
  have hx : ∀ f : Fin k × Bool, ∃ x : F, x • (vertexOrbitClass F (baseEdgeEndpoint c o t f)).out = baseEdgeEndpoint c o t f := by
    intro f
    obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out F (baseEdgeEndpoint c o t f)
    exact ⟨x⁻¹, by rw [← hx, inv_smul_smul]⟩
  choose xs hxs using hx
  refine ⟨Nat.card (orbitRel.Quotient F V), fun ω => (e.symm ω).out,
    fun f => e (vertexOrbitClass F (baseEdgeEndpoint c o t f)), xs, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out F w
    refine ⟨e (vertexOrbitClass F w), x⁻¹, ?_⟩
    show x⁻¹ • (e.symm (e (vertexOrbitClass F w))).out = w
    rw [Equiv.symm_apply_apply, ← hx, inv_smul_smul]
  · intro ω ω' x h
    have h1 : vertexOrbitClass F (e.symm ω').out = vertexOrbitClass F (e.symm ω).out :=
      (orbitClass_eq_iff_exists_smul F _ _).mpr ⟨x, h⟩
    have h2 : ∀ q : orbitRel.Quotient F V, vertexOrbitClass F q.out = q := fun q => Quotient.out_eq q
    rw [h2, h2] at h1
    exact (e.symm.injective h1).symm
  · intro f
    show xs f • (e.symm (e (vertexOrbitClass F (baseEdgeEndpoint c o t f)))).out = _
    rw [Equiv.symm_apply_apply]
    exact hxs f
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
