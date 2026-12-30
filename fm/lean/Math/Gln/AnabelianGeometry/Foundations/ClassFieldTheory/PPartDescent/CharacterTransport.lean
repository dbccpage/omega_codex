import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Statements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem unramifiedCharacterTransport_of_transportFinite (hA : GaloisCharacterTransportFinite) : UnramifiedCharacterTransport := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi n ch K1 hfd ka1 _ _ _ _ hK1 pi1 hpi1 ch1 hrel et2
    het2 hG2
  obtain ⟨et1', ho, hu, hval, hrelA⟩ := hA l p hp hlp ka K hK K1 hfd ka1 hK1 pi1 hpi1 ∅ ∅
    (fun w hw => absurd hw (Finset.notMem_empty w)) ch1 et2 hG2
  refine ⟨et1', ho, fun w hw i hi => hu w hw (by simp) i hi, fun h => ?_, fun x F hF r hr => ?_⟩
  · obtain ⟨g, hg⟩ := hval h
    rw [hg]
    exact het2.2.2 g
  · obtain ⟨w1, hw1x, k, hck, hv⟩ := hrelA x (Finset.notMem_empty x) F hF r hr
    obtain ⟨r0, hr0c, hr0⟩ := hrel w1 (Finset.notMem_empty w1) x hw1x
    have hr0' : ch1 (piE pi1 (Finsupp.single w1 1)) = ch (piE pi (Finsupp.single x 1)) ^ r0 := hr0
    have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
    have hdeg : 0 < x.deg := place_deg_pos_of_isFunField hp hK x
    have e1 : Nat.card ka ^ (x.deg * r) = Nat.card ka ^ (x.deg * (r0 * k)) := by
      rw [← hck, pow_mul, hr0c, ← pow_mul, mul_assoc]
    have e2 := Nat.pow_right_injective hq e1
    have e3 : r = r0 * k := Nat.eq_of_mul_eq_mul_left hdeg e2
    rw [hv, hr0', ← pow_mul, e3]

end FunctionFieldLFunctionRoots
end G
end PadicSections
