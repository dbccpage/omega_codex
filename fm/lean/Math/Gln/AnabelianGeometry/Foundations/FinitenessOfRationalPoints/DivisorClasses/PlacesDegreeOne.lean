import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.PlacesComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

namespace PadicSections
namespace B

theorem Bridge_degOne : PlaceDegreeOneOfAlgClosed := fun k _ _ _ F _ _ _ _ _ V => by
  unfold HPlace.deg
  set M := (V.max).comap V.ring.subtype
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hv : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) : V.ring ⧸ M) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    rw [map_one]
    exact lt_irrefl 1
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun w => ?_
  induction w using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_value_thm (Bridge_place k F V) (g := (a : F)) a.2
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    change V.1.valuation ((a : F) - c • (1 : F)) < 1
    rw [Algebra.smul_def, mul_one]
    exact hc

end B
end PadicSections
