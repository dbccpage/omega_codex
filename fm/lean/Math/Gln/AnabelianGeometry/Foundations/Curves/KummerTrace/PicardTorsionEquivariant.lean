import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]

theorem iQ_push_eq_sX (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ k F) {Sf : Finset (HPlace k F)} (hK : Keeps s Sf)
    (n : ℕ) (hn : 0 < n) (x : Pic0Tors k F n) :
    iQ hB hF hdeg Sf n hn (Pic0Tors.push hd s n x) = sX s hK n (iQ hB hF hdeg Sf n hn x) := by
  have hex := (hB k F hF).2.1
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective ((e1 hB hF hdeg n hn).symm (Multiplicative.ofAdd x))
  have hx : rootDivisorClassHom hex hdeg hn f = Multiplicative.ofAdd x := by
    rw [← e1_mk hB hF hdeg n hn, hf, MulEquiv.apply_symm_apply]
  set E := rootDivisor f with hEdef
  have hE := rootDivisor_spec f
  have hE0 := mem_degreeZero_of_isDivOf_nsmul hdeg hn (f : Fˣ).ne_zero hE
  have hsE : IsDivOf k F (s.σ ((f : Fˣ) : F)) (n • HDiv.push s E) := by
    rw [← map_nsmul]; exact isDivOf_push s hE
  let f' : divisibleDivisorUnits k F n := ⟨Units.map s.σ.toRingHom.toMonoidHom (f : Fˣ), ⟨HDiv.push s E, hsE⟩⟩
  have hpE0 : HDiv.push s E ∈ DegreeZeroDivisors k F := (DegreeZeroDivisors.push hd s ⟨E, hE0⟩).2
  have hx' : rootDivisorClassHom hex hdeg hn f' = Multiplicative.ofAdd (Pic0Tors.push hd s n x) := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change rootDivisorClass hdeg hn f' = PicardZero.push hd s (Multiplicative.toAdd (Multiplicative.ofAdd x)).1
    rw [toAdd_ofAdd, ← toAdd_ofAdd x, ← hx]
    change rootDivisorClass hdeg hn f' = PicardZero.push hd s (rootDivisorClass hdeg hn f)
    rw [rootDivisorClass_eq hex hdeg hn f' hsE hpE0, rootDivisorClass_eq hex hdeg hn f hE hE0]
    rfl
  have hf' : (e1 hB hF hdeg n hn).symm (Multiplicative.ofAdd (Pic0Tors.push hd s n x)) =
      ((f' : divisibleDivisorUnits k F n) : divisibleDivisorUnits k F n ⧸ (twPow F n).subgroupOf (divisibleDivisorUnits k F n)) := by
    rw [MulEquiv.symm_apply_eq, e1_mk, hx']
  show Additive.ofMul (unitsModPowersInclusion Sf n _) = sX s hK n (Additive.ofMul (unitsModPowersInclusion Sf n _))
  rw [hf', ← hf, unitsModPowersInclusion_mk, unitsModPowersInclusion_mk, sX_mk_eq_mk_sUn]
  congr 2

end SUnitsModPowers
end G
end PadicSections
