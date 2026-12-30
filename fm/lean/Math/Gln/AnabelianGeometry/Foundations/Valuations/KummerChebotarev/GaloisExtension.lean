import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.FiniteFieldModel
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.GaloisElement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem kummer_galois_element_exists : KummerGaloisElementExists := by
  intro p l _ hl hpl E L' hEL' h hh0 hsep c₀ hc hc0 b m ω hω hmb hdeg hroots
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hlΩ : (l : HE.Cl (RatFunc (ZMod p))) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff _ p] at h0
    exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h0)
  have : Algebra.IsIntegral E (HE.Cl (RatFunc (ZMod p))) :=
    Algebra.IsIntegral.tower_top (RatFunc (ZMod p))
  have hc0' : (⟨c₀, hc⟩ : E) ≠ 0 := fun h0 => hc0 (congrArg Subtype.val h0)
  exact exists_finite_galois_intermediateField_algEquiv l hl hlΩ (IntermediateField.extendScalars hEL') h hh0 hsep ⟨c₀, hc⟩ hc0'
    b m ω hω hdeg (fun r hr => ⟨(hroots r hr).1, fun v hv => (hroots r hr).2 v hv⟩)

end G
end PadicSections
