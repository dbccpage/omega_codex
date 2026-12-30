import Mathlib

namespace PadicSections
namespace G
namespace PrimitiveElementConjugates

open Polynomial IntermediateField

theorem exists_conj {F A : Type} [Field F] [Field A] [Algebra F A] (T : IntermediateField F A)
    [IsGalois F T] (M : IntermediateField F T) [FiniteDimensional F M] :
    ∃ θ : T, θ ∈ M ∧ ∃ σ : Fin (Module.finrank F M) → (T ≃ₐ[F] T),
      Function.Injective fun k => σ k θ := by
  classical
  have : Algebra.IsSeparable F M := Algebra.IsSeparable.of_algHom F T M.val
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F M
  have hintα : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hfin : Module.finrank F M = (minpoly F α).natDegree := by
    rw [← adjoin.finrank hintα, hα, finrank_top']
  set θ : T := M.val α with hθdef
  have hmp : minpoly F θ = minpoly F α := minpoly.algHom_eq M.val M.val.injective α
  have hint : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  set p := (minpoly F θ).map (algebraMap F T) with hp
  have hspl : p.Splits := Normal.splits inferInstance θ
  have hsep : (minpoly F θ).Separable := Algebra.IsSeparable.isSeparable F θ
  have hnd : p.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard : p.roots.toFinset.card = Module.finrank F M := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hspl.natDegree_eq_card_roots, hp,
      Polynomial.natDegree_map, hmp, hfin]
  let e := p.roots.toFinset.equivFin
  let r : Fin (Module.finrank F M) → T := fun k => (e.symm (Fin.cast hcard.symm k) : T)
  have hr : Function.Injective r := by
    intro a b h
    have := Subtype.ext h
    have := e.symm.injective this
    exact Fin.cast_injective _ this
  have hroot : ∀ k, minpoly F (r k) = minpoly F θ := by
    intro k
    have hm : r k ∈ p.roots := Multiset.mem_toFinset.mp (e.symm (Fin.cast hcard.symm k)).2
    rw [hp, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hm
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hm
      (minpoly.monic hint)).symm
  have ho : ∀ k, ∃ g : T ≃ₐ[F] T, g θ = r k := by
    intro k
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := T)).mp (hroot k)
    exact ⟨g, hg⟩
  choose σ hσ using ho
  refine ⟨θ, α.2, σ, ?_⟩
  intro a b h
  apply hr
  simp only at h
  rw [← hσ a, ← hσ b, h]

end PrimitiveElementConjugates
end G
end PadicSections
