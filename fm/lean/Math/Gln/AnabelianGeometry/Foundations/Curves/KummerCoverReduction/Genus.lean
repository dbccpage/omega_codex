import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus

namespace PadicSections
namespace G
namespace Z



open PadicSections.B

theorem unramifiedKummerCoverGenus_of_hurwitzCyclicCover (hK : PadicSections.V.HurwitzCyclicCover) : UnramifiedKummerCoverGenus.{0} := by
  intro k F F' _ _ _ _ _ _ _ N y f D _ hN hy hD hadj hfin hF hF' g hg
  have hB := PadicSections.V.CBaseT_base
  let c : PadicSections.O.CycCov (k := k) (F := F) N F' := ⟨y, f, D, hy, hD, hadj, hfin⟩
  obtain ⟨g0, hg0⟩ := (hB k F hF).1
  obtain ⟨g1, hg1⟩ := (hB k F' hF').1
  have e := hK k F F' hF hF' N hN c g0 g1 hg0 hg1
  have hgg : g = (g0 : ℤ) := PadicSections.H.isGenus_unique₁₂ hg hg0
  have h1 : ((g1 : ℕ) : ℤ) = (N : ℤ) * (g - 1) + 1 := by rw [hgg]; linarith
  rw [← h1]
  exact hg1

end Z
end G
end PadicSections
