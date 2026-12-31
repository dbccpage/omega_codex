import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.FiniteOrderOnUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterAtPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → HeckeCharacterLocalComponentFiniteOrder := by
  intro hbas hcmp hl hl2 hchf k _ _ χ hχ l
  have Bs := hbas k
  have C := hcmp k 1
  have hc := (hchf k χ hχ).1.cont
  obtain ⟨t, ht, hs⟩ := GeneralLinearForms.Proofs₂.CuspFormsOnGL1.small Bs C (φ := fun g : G k 1 => χ (Matrix.GeneralLinearGroup.det g)) hc (χ := χ)
    (fun y g => by simp only [map_mul]; ring) (g₀ := 1) (by simp) l
  obtain ⟨μ, hμ⟩ := (hl k l).2.1
  exact ⟨⟨t, ht, hs⟩, GeneralLinearForms.Proofs₂.CuspFormsOnGL1.fin_ord Bs C l ((hl2 k l μ hμ).cpt 1).1 ht hs⟩

end GeneralLinearForms.Proofs₂.HeckeCharacterAtPlaces
