import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Approximation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.CurveApproximationStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter IntermediateField AnabelianReciprocityLaw AnabelianReciprocityLaw.DeRham AnabelianReciprocityLaw.DeRham.Specialisation

theorem approximation : Approximation := by
  rintro p N _ τ ⟨k, C, θ, b, _, hτ⟩
  refine ⟨_, isRep_of_actsBy θ b hτ, fun ε hε => ?_⟩
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have e := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨ψ, hψ⟩ := exists_equivariant_embedding e
  obtain ⟨Y₀, close⟩ := exists_finset_close b hε
  obtain ⟨L, _, _, C', Y, φ, r, θ', e', hY, hφ, hr, hrN, h⟩ := exists_matching_curve C θ b e ψ
    (fun a => (hψ a).mono fun _ hn g => hn (g.restrictScalars ℚ_[p])) Y₀
  obtain ⟨b', hb'⟩ := close L C' Y φ r hY hφ hr hrN
  obtain ⟨ρ, hρ⟩ := exists_representation θ' b'
  refine ⟨L, inferInstance, inferInstance, ρ, e', ⟨C', θ', θ'.commutes, b', hρ⟩, fun g hg => ?_⟩
  obtain ⟨s, t, σ, hs, ht, hσ, hst⟩ := h (k.fixingSubgroupEquiv ⟨g, hg⟩)
  exact ⟨σ, hσ, hb' s t _ _ (hτ s g hs) (hρ t σ ht) hst⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
