import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.IsotropyFromPairing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.ResidueNorm
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem Sec4IsoVal_val (hd : PlacesHaveDegreeOne.{u}) (hu : ExistsUniformizerAnyField.{u}) :
    FunctionValueNeZeroOffDivisor.{u} := by
  intro E F _ _ _ _ hF f D hf hD P hP
  obtain ⟨t, ht⟩ := hu E F hF P
  have h0 : D P = 0 := by simpa [Finsupp.mem_support_iff] using hP
  have hv : P.1.valuation f = 1 := by rw [hD P t ht, h0, zpow_zero]
  have hf1 : f ∈ P.1 := (P.1.valuation_le_one_iff f).1 hv.le
  obtain ⟨c, hc⟩ := PadicSections.K.RiemannRochSubspace₂.resid P (hd E F hF P) f hf1
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [map_zero, sub_zero, hv] at hc
  exact lt_irrefl _ hc

end V
end PadicSections
