import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
theorem frobeniusTrace_two_of_fundamentalIdentity (h1 : E1) : T2 := by
  intro l p _ ka K _ _ _ hB H H₁ Z d f F n hT
  refine ⟨ex_tt hT, fun r hr => ?_⟩
  have hT' := isUnramifiedNormalTower_refl hT
  obtain ⟨r', F', hC⟩ := cs hB hT'.1
  obtain rfl : r = r' := Nat.pow_right_injective hB.1.two_le (hr.symm.trans hC.2.1)
  rw [fs_self hB hT']
  exact (main h1 hB hT'.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1 hC).2
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
