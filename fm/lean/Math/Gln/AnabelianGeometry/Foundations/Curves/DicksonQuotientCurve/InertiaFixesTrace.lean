import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Involution
import Gln.AnabelianGeometry.Foundations.Curves.DoubleCovers.Main
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Fibre
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionClosure.Main
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem dicksonQuotientPushPull_holds : DicksonQuotientPushPull := by
  intro l _ hl F _ _ _ hF c d hd Y _ _ z y σ κ io hG n
  obtain ⟨pu, pl, h1, h2⟩ := quadraticCoverPushPull_holds (RatFuncClosure F) (DicksonQuotientField io z y) Y (isFunField_dicksonQuotientField hG) hG.1
    (finrank_dicksonQuotientField_eq_two hG) (InvolutionOverDicksonQuotient hG) (involutionOverDicksonQuotient_ne hG) (l ^ n)
  have hC : IsDicksonGenericCurve c d (DicksonQuotientCoordW io z y) (DicksonQuotientCoordY io z y) (DicksonQuotientGaloisAction hG) :=
    ⟨isFunField_dicksonQuotientField hG, (PadicSections.V.CBaseT_base _ _ (isFunField_dicksonQuotientField hG)).1, dicksonQuotientCoordY_sq_add_eq_eval hG,
      mem_adjoin_pair_of_adjoin_pair (K := RatFuncClosure F) (z + io z) y,
      fun g c' => Subtype.ext (hG.2.2.2.2.2.1 g c'),
      fun g => ⟨Subtype.ext (galois_fixes_add_involution hG g), Subtype.ext (galois_fixes_genericCurve_y hG g)⟩⟩
  refine ⟨DicksonQuotientField io z y, inferInstance, inferInstance, DicksonQuotientCoordW io z y,
    DicksonQuotientCoordY io z y, DicksonQuotientGaloisAction hG, hC, pu, pl, fun x => ?_, fun g x => ?_⟩
  · rw [h1 x, constAut_involutionOverDicksonQuotient hG]
  · exact h2 _ _ (fun _ => rfl) x

theorem kloostermanInertiaFixesTrace_holds : KloostermanInertiaFixesTrace :=
  inertiaFixesTrace_of_quotient_unramified dicksonQuotientPushPull_holds
    (quotientCurve_unramified_of_goodReduction dicksonGoodReduction_holds dicksonFibreExists_holds ratFuncClosure_valuation_rings)

end G
end PadicSections
