import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.KernelNormalClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.AutomorphismRestriction

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω}

theorem isAlgClosure_algebraic_constants : IsAlgClosure k (AA k Ω) := ⟨ge_closed k Ω, inferInstance⟩

omit [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem ge_ιalg (z : Kb k) (hι : IsEmbeddingOverBase k ι) : IsAlgebraic k (ι z) := by
  obtain ⟨p, hp, hz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k) z)
  refine ⟨p, hp, ?_⟩
  have h : ((ι.comp (algebraMap k (Kb k))) : k →+* Ω) = algebraMap k Ω := by
    ext c; simp only [RingHom.comp_apply]; rw [hι c]; rfl
  rw [Polynomial.aeval_def, ← h, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hz, map_zero]

def geιA (hι : IsEmbeddingOverBase k ι) : Kb k →ₐ[k] AA k Ω where
  toFun z := ⟨ι z, mem_algebraicClosure_iff.2 (ge_ιalg z hι)⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' a b := Subtype.ext (map_mul ι a b)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' a b := Subtype.ext (map_add ι a b)
  commutes' c := Subtype.ext (by
    show ι (algebraMap k (Kb k) c) = _
    rw [hι c]; rfl)

theorem ge_ι_surj (hι : IsEmbeddingOverBase k ι) {z : Ω} (hz : IsAlgebraic k z) : ∃ w : Kb k, ι w = z := by
  have := isAlgClosure_algebraic_constants (k := k) (Ω := Ω)
  let J : Kb k ≃ₐ[k] AA k Ω := IsAlgClosure.equiv k (Kb k) (AA k Ω)
  have hb := Algebra.IsAlgebraic.algHom_bijective (J.symm.toAlgHom.comp (geιA hι))
  obtain ⟨v, hv⟩ := hb.2 (J.symm ⟨z, mem_algebraicClosure_iff.2 hz⟩)
  exact ⟨v, congrArg Subtype.val (J.symm.injective hv)⟩

theorem ge_res_geo (hι : IsEmbeddingOverBase k ι) {γ : Ω ≃ₐ[RatFunc k] Ω}
    (h : dn_res hι γ = 1) : γ ∈ Geo k Ω := fun z hz => by
  obtain ⟨w, rfl⟩ := ge_ι_surj hι hz
  rw [← dn_res_spec hι γ w, h]; rfl

end
end AbsoluteGrothendieck.GenusZeroProLGluing
