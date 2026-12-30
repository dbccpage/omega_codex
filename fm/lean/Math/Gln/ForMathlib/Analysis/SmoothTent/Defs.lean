import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Science.ContourModels.Lines

def tent (u : ℝ) : ℝ := Real.smoothTransition (u + 1) - Real.smoothTransition u

end Science.ContourModels.Lines
