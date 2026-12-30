import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.ActiveCaseStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.PairsEqualDegree
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G

open HE

theorem partnerFixesConstants_holds : PadicSections.G.PartnerFixesConstants := by
  intro p l _ K _ _ D io ch m t e1 MD _ g _ hgc x hx
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hg : HE.CDegIs p (g : HE.GK K) (ProfiniteInteger.ofNat 0) := by
    intro n c hc _
    simp [ProfiniteInteger.ofNat, hgc c hc]
  have hxd := GeneratorPairDegreeEq.gen D e1 t _ _ hx (ProfiniteInteger.ofNat 0) hg
  refine ⟨Subgroup.mem_top x, ?_⟩
  intro c hc
  obtain ⟨n, hn, hcn⟩ := hc
  have h := hxd ⟨n, hn⟩ c ⟨n, hn, hcn⟩ hcn
  simp only [ProfiniteInteger.ofNat, Nat.cast_zero] at h
  rwa [ZMod.val_zero, pow_zero, pow_one] at h

end G
end PadicSections

end
