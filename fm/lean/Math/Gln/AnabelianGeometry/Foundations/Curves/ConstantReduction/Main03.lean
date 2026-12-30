import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueDisc
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FiniteExceptionalSet

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem constantReduction_holds : ConstantReductionExists₂ := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop _
  refine ⟨fun w hw hk => ?_, constantReduction_exists_finset_of_ne_zero hL hF htr hcomp htop⟩
  let _ := residueFieldAlgebraViaConstants L w hw hk htr
  obtain ⟨G, hGL, hND, h, -, hxi, hover⟩ := constantReduction_good hL hF htr hcomp htop w hw hk
  have hres := residueFieldAlgebraViaConstants_res L w hw hk htr
  refine ⟨G.A, G.res, reducedPlace hF hL htr hcomp w hw hk, ?_, ?_, hGL, G.val_surj, ?_, ?_, ?_⟩
  · ext c
    exact G.int_iff c
  · refine ⟨fun a ha => (G.A.valuation_eq_one_iff a).2 ?_⟩
    by_contra hne
    exact ha.ne_zero ((G.res_eq_zero a).2 (lt_of_le_of_ne ((G.A.valuation_le_one_iff _).2 a.2) hne))
  · intro x f hf
    exact hf
  · intro f hf
    exact constantReduction_div hF hL htr hcomp w hw hk hres G hND h hxi hover f hf
  · intro f y hy
    exact constantReduction_disc hF hL htr hcomp w hw hk hres G hGL hND h hxi hover f y hy

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
