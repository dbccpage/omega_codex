import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerGenerator

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem isAlgebraic_of_closure_constants_eq_top {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k]
    [Algebra.IsAlgebraic ka k] [Algebra k L] [Algebra K L]
    (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a))
    (hcl : Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) = ⊤) :
    Algebra.IsAlgebraic K L := by
  have hsub : Set.range (algebraMap K L) ∪ Set.range (algebraMap k L) ⊆ ((algebraicClosure K L).toSubfield : Set L) := by
    rintro y (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact (algebraicClosure K L).algebraMap_mem a
    · show algebraMap k L c ∈ algebraicClosure K L
      rw [mem_algebraicClosure_iff]
      obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ka) c
      refine ⟨p.map (algebraMap ka K), (Polynomial.map_ne_zero_iff (algebraMap ka K).injective).2 hp0, ?_⟩
      have hcomp : (algebraMap K L).comp (algebraMap ka K) = (algebraMap k L).comp (algebraMap ka k) :=
        RingHom.ext hc
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp,
        map_zero]
  have htop : (algebraicClosure K L).toSubfield = ⊤ := top_le_iff.1 (hcl ▸ Subfield.closure_le.2 hsub)
  refine ⟨fun y => ?_⟩
  have : y ∈ (algebraicClosure K L).toSubfield := htop ▸ Subfield.mem_top y
  exact (mem_algebraicClosure_iff).1 this

theorem nonempty_algHom_closure_of_closure_constants_eq_top {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k]
    [Algebra.IsAlgebraic ka k] [Algebra k L] [Algebra K L]
    (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a))
    (hcl : Subfield.closure (Set.range (algebraMap K L) ∪ Set.range (algebraMap k L)) = ⊤) :
    Nonempty (L →ₐ[K] HE.Cl K) := by
  have := isAlgebraic_of_closure_constants_eq_top hc hcl
  exact ⟨IsAlgClosed.lift⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
