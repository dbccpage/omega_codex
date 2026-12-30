import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements


noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem RedDiv0_main : ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F]
    [Algebra E F] (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique), AllDegOne E F →
    ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb := by
  intro E _ O F _ _ Fb _ _ G h hA D hD
  have key : (degHom (IsLocalRing.ResidueField O) Fb).comp (G.redDiv2 h) = degHom E F := by
    refine Finsupp.addHom_ext fun V n => ?_
    have hV : V.deg = 1 := hA V
    have hW : (G.redPt2 h V hV).deg = 1 := ((h V hV).1.choose_spec).2
    have e1 : G.redDiv2 h (Finsupp.single V n) = Finsupp.single (G.redPt2 h V hV) n := by
      simp only [GoodRed.redDiv2, Finsupp.liftAddHom_apply_single, dif_pos hV,
        Finsupp.singleAddHom_apply]
    rw [AddMonoidHom.comp_apply, e1]
    show HDiv.deg _ = HDiv.deg _
    simp only [HDiv.deg, Finsupp.sum_single_index, zero_mul, hV, hW]
  rw [DegreeZeroDivisors, AddMonoidHom.mem_ker] at hD ⊢
  rw [← hD, ← key]
  rfl


theorem reduction_degreeZero_holds : Api_RedDiv02.{u} := RedDiv0_main

end V
end PadicSections
