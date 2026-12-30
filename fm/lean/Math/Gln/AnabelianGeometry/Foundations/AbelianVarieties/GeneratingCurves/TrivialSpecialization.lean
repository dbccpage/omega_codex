import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.FixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.LinearCombinationMap
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.TrivialSpecialization₅

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def trivialSpecialization₆ (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).toSubring.subtype
  loc := ⟨fun a ha => by
    have ha0 : (a : Ω) ≠ 0 := ha.ne_zero
    refine ⟨⟨a, ⟨(a : Ω)⁻¹, trivial⟩, Subtype.ext (mul_inv_cancel₀ ha0),
      Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩⟩

theorem jGr_of (hXt : PlaceDivisorEleventhStatement) : PadicSections.G.JacobianGeneratingPoints.JGr := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hMd P hP Q
  have hs₀ : (trivialSpecialization₆ Ω).IsSpecializationOver (k0 K k Ω) := fun c _ => ⟨trivial, rfl⟩
  obtain ⟨s, hss, hrp⟩ := (hXt p K k Ω hp hU C hMd.1 (k0 K k Ω) P le_rfl hP).1 (trivialSpecialization₆ Ω) Q hs₀
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hss c hc c (hs₀ c hc)
  refine ⟨s, hs, fun u rd rp hRj => ⟨hrp u rd rp hRj, ?_⟩⟩
  have hinf : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    rationalPlace_of_rationalPlace_bot placeDivisorSecondStatement_holds p K k Ω hp hU C hMd.1 C.inf hMd.1.2.2.2.2.2.2.2.1
  exact reduction_place_eq_self_of_rational gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hMd.1 s u rd rp hs hRj C.inf hinf

end PadicSections.G.TrivialSpecialization₅
