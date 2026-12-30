import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.WellDefined
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Properties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

universe u

namespace PadicSections
namespace K

open B V

theorem ClPair_gen : WeilPairingExistsOfReciprocity.{u} := by
  intro hBase hWR hMove _ k F _ _ _ _ hF N _ _
  obtain ⟨-, hU, -, hL, -, hD1, -⟩ := hBase k F hF
  have hC : ∀ f : F, IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c :=
    fun _ hf => exists_eq_const_of_isDivOf_zero hL hf
  have hwd := ClPairW2_wd hF hWR hMove hU hD1 hC N
  exact ⟨ClPair_e N, ClPairE_isPair hwd,
    fun x y hx hy => ClPairP1_pow hF hWR hMove hU hD1 hwd x y hx hy,
    fun x x' y hx hx' hy => ClPairP2_add hF hWR hMove hU hD1 hwd x x' y hx hx' hy,
    fun x y hx hy => ClPairP3_skew hF hWR hMove hD1 hwd x y hx hy,
    fun hd s τ hτ x y hx hy => ClPairP4_push hF hWR hMove hU hD1 hwd hd s τ hτ x y hx hy⟩

end K
end PadicSections
