import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem isDivisorDivisibleOff_residue_of_valuation_eq_one (hRU : Api_RedUnit5G.{0}) {E : Type} [Field E]
    {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F] {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] {S : Set (HPlace E F)} (hE : IsClosedEquicharRankOneValuedField E O)
    (R : GoodReductionWithPlaces E O F Fb S) (l : ℕ) (f : F) (hf : f ∈ R.Gr.A) (hv : R.Gr.A.valuation f = 1)
    (hU : IsDivisorDivisibleOff S l f) : IsDivisorDivisibleOff R.redSet l (R.Gr.res ⟨f, hf⟩) := by
  have : IsAlgClosed E := hE.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hE.2.2.1
  have hperf : PerfectField (IsLocalRing.ResidueField O) := inferInstance
  obtain ⟨-, D, hD, hl⟩ := hU
  have hall : AllDegOne E F := (CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1
  have hdiv := hRU E O F Fb (isClosedEquicharValuedField_iff_closedRankOne.1 hE) hperf R.Gr R.nd R.h f D hf hv hD
    (fun V _ => hall V)
  rw [Defs_red_mem R.Gr hf] at hdiv
  have hres0 : R.Gr.res ⟨f, hf⟩ ≠ 0 := by
    rw [Ne, R.Gr.res_eq_zero, not_lt]; exact hv.ge
  refine ⟨hres0, _, hdiv, fun W hW => ?_⟩
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  classical
  apply Finset.dvd_sum
  intro V _
  split_ifs with hdeg
  · rw [Finsupp.singleAddHom_apply, Finsupp.single_apply]
    split_ifs with heq
    · apply hl
      intro hVS
      apply hW
      refine ⟨V, hVS, ?_⟩
      rw [← heq]
      exact ((R.h V hdeg).1.choose_spec).1
    · exact dvd_zero _
  · simp

end G
end PadicSections
