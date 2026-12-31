import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.CuspCount
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ProLKernel
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open HE

theorem cx_holds₄ : MoreConstantsStatement := by
  intro p l _ _ hpl ka K _ _ _ _ _ hFF X hX
  haveI : CharP ka p := (RingHom.charP_iff_charP (algebraMap ka K) p).2 inferInstance
  obtain ⟨a₀, ha₀, h0⟩ := constantsAreFrobeniusRoots_holds p ka K hFF X.F hX
  have h0' : ∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a₀ = c :=
    fun c hc => ⟨fun h => (h0 c).1 ⟨h, hc⟩, fun h => ((h0 c).2 h).1⟩
  refine ⟨a₀, ha₀, h0', fun a ha hd => ⟨constantExtCurve p X a, constantExtField_sub p X.F a, gd_constantExtCurve_iff p X a,
    geometricProLKernelSet_constantExtCurve p l X ha hX (finiteDimensional_constantExtField p X a hX ha), fun hS h3 => ?_⟩⟩
  haveI := finiteDimensional_constantExtField p X a hX ha
  exact ⟨finiteDimensional_constantExtField p X a hX ha, constantExtCurve_excluded_finite p X a hS, ha, constants_constantExtField p X ha hd h0', three_le_encard_cusps_constantExtCurve p X a h3⟩

end AffineCurveCorrespondences
end G
end PadicSections
