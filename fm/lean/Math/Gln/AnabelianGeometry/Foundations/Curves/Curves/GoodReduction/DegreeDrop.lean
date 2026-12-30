import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.TranscendentalLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDropLinearIndependence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDropPolynomialRelations

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

theorem RDegDrop_all : RCore0_DegDrop.{u} := by
  intro E _ O F _ _ Fb _ _ _ G _ x hx htr
  have hxt : Transcendental E x := RDegDropT_tr G x hx htr
  have hfd : FiniteDimensional (IntermediateField.adjoin E ({x} : Set F)) F :=
    PadicSections.Y.Fin_fd G.fun_F hxt
  refine ⟨Module.finrank_pos, ?_⟩
  by_cases hb : FiniteDimensional
    (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb
  · set b := Module.finBasis
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb
    choose a ha using fun j => G.res_surj (b j)
    have hy : ∀ j, ((a j : G.A) : F) ∈ G.A := fun j => (a j).2
    have hred : (fun j => G.red ((a j : G.A) : F)) = fun j => b j := by
      funext j
      rw [Defs_red_mem G (hy j)]
      exact ha j
    have hind : LinearIndependent
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb))
        (fun j => G.red ((a j : G.A) : F)) := by
      rw [hred]; exact b.linearIndependent
    have hli := RDegDropL_lin x (fun j => ((a j : G.A) : F))
      (RDegDropP_poly G x hx htr _ hy hind)
    simpa using hli.fintype_card_le_finrank
  · rw [Module.finrank_of_not_finite hb]
    exact Nat.zero_le _

theorem RDegDrop_main : RCore0_DegDrop.{0} := RDegDrop_all

end K
end PadicSections
