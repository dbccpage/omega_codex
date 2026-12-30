import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

namespace PadicSections
namespace G

open Polynomial Cardinal

theorem grdOneK1Dep_holds : FunctionFieldTwoElementsDependent := by
  intro k₁ L E _ _ _ _ _ _ _ hF halg z y hz
  have h1 : Algebra.trdeg k₁ L = 1 := PadicSections.G.KummerReductionSourceData.trdeg_eq_one_of_isFunField₂ hF
  have h0 : Algebra.trdeg L E = 0 := trdeg_eq_zero
  have hE : Algebra.trdeg k₁ E = 1 := by
    rw [← trdeg_add_eq k₁ L, h1, h0, add_zero]
  have hx : AlgebraicIndependent k₁ (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.2 hz
  have hB : IsTranscendenceBasis k₁ (fun _ : Unit => z) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hE]; simp)
  have halgZ := hB.isAlgebraic
  have hadj : Algebra.adjoin k₁ (Set.range fun _ : Unit => z) = (aeval z).range := by
    rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval]
  let e : k₁[X] ≃ₐ[k₁] Algebra.adjoin k₁ (Set.range fun _ : Unit => z) :=
    (AlgEquiv.ofInjective (aeval z) ((transcendental_iff_injective).1 hz)).trans
      (Subalgebra.equivOfEq _ _ hadj.symm)
  have he : ∀ a, aeval z (e.symm a) = (a : E) := by
    intro a
    have h2 := congrArg Subtype.val (e.apply_symm_apply a)
    rw [← h2]
    rfl
  obtain ⟨p, hp0, hpy⟩ := (halgZ.isAlgebraic y)
  refine ⟨p.map e.symm.toAlgHom.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_injective _ e.symm.injective).ne_iff.2 hp0 |>.trans_eq (Polynomial.map_zero _)
  · rw [eval₂_map]
    have hc : (aeval z).toRingHom.comp e.symm.toAlgHom.toRingHom =
        algebraMap (Algebra.adjoin k₁ (Set.range fun _ : Unit => z)) E := by
      ext a
      exact he a
    rw [hc]
    exact hpy

end G
end PadicSections
