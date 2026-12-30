import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.DegreeOneDatum

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem tower_descent_degree_one_holds : DegreeOneGoodReduction := by
  intro E _ O F _ _ Fb _ _ S _ R F' _ _ _ _ hF
  refine ⟨Fb, inferInstance, Algebra.id Fb, inferInstance, IsScalarTower.right,
    ReductionDatumOfDegreeOne R hF, ?_, ?_, ?_, ?_, inferInstance, Module.finrank_self Fb, ?_⟩
  · ext x
    rw [ValuationSubring.mem_comap, ← algEquivOfFinrankEqOne_apply (E := E) hF]
    exact apply_mem_goodReductionMapAlgEquiv_iff R.Gr _ x
  · intro P' W' P W hP hW hR
    have hP2 : P = PlaceMapAlgEquiv (AlgEquivOfFinrankEqOne (E := E) hF).symm P' :=
      Subtype.ext (hP.trans (placeMapAlgEquiv_of_finrank_eq_one hF P').symm)
    have hW2 : W = W' := Subtype.ext (by rw [hW]; ext y; rfl)
    subst hP2 hW2
    change (GoodReductionMapAlgEquiv R.Gr (AlgEquivOfFinrankEqOne hF)).RedAt P' W at hR
    rw [← placeMapAlgEquiv_apply_symm_apply (AlgEquivOfFinrankEqOne (E := E) hF) P',
      goodReductionMapAlgEquiv_redAt_iff] at hR
    exact hR
  · intro B hB
    ext y
    change y ∈ B ↔ (AlgEquivOfFinrankEqOne (E := E) hF).symm y ∈ R.Gr.A
    rw [← hB, ValuationSubring.mem_comap, ← algEquivOfFinrankEqOne_apply (E := E) hF,
      AlgEquiv.apply_symm_apply]
  · intro x _
    rw [← algEquivOfFinrankEqOne_apply (E := E) hF]
    exact goodReductionMapAlgEquiv_red R.Gr _ x
  · intro W V _ hc t ht
    have : W = V := Subtype.ext (by rw [hc]; ext y; rfl)
    subst this
    exact ht

end G
end PadicSections
