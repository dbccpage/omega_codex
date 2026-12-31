import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.PlaceOfSubfield

noncomputable section
open scoped Classical
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem place_value_isAlgebraic_adjoin_generator_value (hF : IsConstantCompositum k L κ F) (P : B.HPlace κ F) (hoff : ∀ f : L, algebraMap L F f ∈ P.1)
    (x0 : L) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x0}) L) (f : L) :
    IsAlgebraic (Algebra.adjoin k {vl P (algebraMap L F x0)}) (vl P (algebraMap L F f)) := by
  let ev := placeResidueOnSubfield hF.2.1 P hoff
  have hk : ∀ c : k, ev (algebraMap k L c) = algebraMap k κ c := by
    intro c
    show vl P (algebraMap L F (algebraMap k L c)) = _
    rw [hF.2.2.1]
    apply vl_eq_of_isFunField_of_valuation_lt_one hF.2.1
    simp
  set K1 := IntermediateField.adjoin k {ev x0}
  set A0 := IntermediateField.adjoin k {x0}
  have hA0 : A0.toSubfield ≤ Subfield.comap ev K1.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | hs)
    · show ev (algebraMap k L a) ∈ K1
      rw [hk]
      exact K1.algebraMap_mem _
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact IntermediateField.mem_adjoin_simple_self k (ev _)
  let ψ : A0 →+* K1 := RingHom.codRestrict (ev.comp (algebraMap A0 L)) K1 (fun y => hA0 y.2)
  obtain ⟨p, hp0, hpf⟩ := (Algebra.IsAlgebraic.isAlgebraic f : IsAlgebraic A0 f)
  have hK1 : IsAlgebraic K1 (ev f) := by
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap K1 κ).comp ψ = ev.comp (algebraMap A0 L) := RingHom.ext fun _ => rfl
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpf, map_zero]
  exact IntermediateField.isAlgebraic_adjoin_iff.mp hK1

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
