import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.PlaneCurveField
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.SecondGeneratorDegree
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.PlaneCurveGenus

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveFunctionField

open Polynomial

theorem planeCurveFunctionFieldStatement_holds : SpecialisationStatements.PlaneCurveFunctionFieldStatement := by
  intro k0 _ hk G e hG h1 hcoef
  obtain ⟨L0, _, _, t, y, ht, hr, htop⟩ := PlaneCurveFieldExistence.exists_field G hG h1
  obtain ⟨hint, hfr, hd1, hdG⟩ := PlaneCurveGeneratorDegree.fin_le t y G ht hG hr htop
  have hye := PlaneCurveSecondGenerator.fdeg_second_generator_le hk t y G e hG hcoef ht hr htop
  have hF := PlaneCurveSecondGenerator.funField hk t y G hG ht hr htop
  have hli : LinearIndependent (IntermediateField.adjoin k0 ({t} : Set L0))
      (fun b : Fin (UltralimitFunctionField.functionDegree₂ k0 L0 t) => y ^ (b : ℕ)) := by
    rw [hfr]; exact linearIndependent_pow y
  have := hk
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k0 L0 hF
  have hgb := PlaneCurveGenusBound.genus_le hk hF t y ht hli hd1 (g : ℤ) hg
  refine ⟨L0, inferInstance, inferInstance, t, y, hF, ht, hr, htop, hd1, hdG, hye, hli, g, hg, ?_⟩
  have h3 : ((UltralimitFunctionField.functionDegree₂ k0 L0 t : ℤ) - 1) * (UltralimitFunctionField.functionDegree₂ k0 L0 y : ℤ) ≤
      (G.natDegree : ℤ) * (e : ℤ) := by
    have a1 : (UltralimitFunctionField.functionDegree₂ k0 L0 t : ℤ) - 1 ≤ G.natDegree := by
      have : (UltralimitFunctionField.functionDegree₂ k0 L0 t : ℤ) ≤ G.natDegree := by exact_mod_cast hdG
      omega
    have a2 : (UltralimitFunctionField.functionDegree₂ k0 L0 y : ℤ) ≤ e := by exact_mod_cast hye
    have a3 : (0 : ℤ) ≤ (UltralimitFunctionField.functionDegree₂ k0 L0 t : ℤ) - 1 := by
      have : (1 : ℤ) ≤ UltralimitFunctionField.functionDegree₂ k0 L0 t := by exact_mod_cast hd1
      omega
    have a4 : (0 : ℤ) ≤ (UltralimitFunctionField.functionDegree₂ k0 L0 y : ℤ) := Int.natCast_nonneg _
    nlinarith
  have : (g : ℤ) ≤ (G.natDegree : ℤ) * (e : ℤ) := hgb.trans h3
  exact_mod_cast this

end PlaneCurveFunctionField
end G
end PadicSections
