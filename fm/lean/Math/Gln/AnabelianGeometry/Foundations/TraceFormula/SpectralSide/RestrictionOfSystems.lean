import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem restrictionOfSystems_of_reciprocity : E0 → PointsAreDegreeOnePlaces → Rec → B2 := by
  intro hE hP hR l _ ka K _ _ _ C _ S j sq h hl hs X ta T hT hX a b c
  obtain ⟨χ, p, q⟩ := spectralSide_lemma_of_reciprocity hE hP hR l ka K C S j sq h hl hs X ta T hT hX a b c
  exact ⟨⟨_, rfl, rfl, extensionChart_ok hE h hX⟩, χ, p, fun A A' hB n hn => (q A A' hB n hn).1⟩

theorem b2_and_b3_of_e0_pt_rec : E0 → PointsAreDegreeOnePlaces → Rec → B2 ∧ B3 := fun a b c => ⟨restrictionOfSystems_of_reciprocity a b c, spectralSide_lemma_of_reciprocity a b c⟩

theorem bh_of_e0 : E0 → ExistsChartOverExtension := fun hE _ _ _ _ _ _ _ _ _ h _ _ hX => ⟨_, rfl, rfl, extensionChart_ok hE h hX⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
