import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
theorem heckeRelation_of_constantTerm_of_weightedSum : LegRelationFirstReduction → LegRelationSecondReduction → CuspidalLegRelation := by
  intro a b ka K Om _ _ _ _ gen K0 om ψ k F sq N hs hN
  induction k using Nat.strong_induction_on with
  | _ k ih => exact a ka K Om gen K0 om ψ k F sq N hs hN fun j h1 h2 => b ka K Om gen K0 om ψ j F sq N hs hN h1 (ih j h2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
