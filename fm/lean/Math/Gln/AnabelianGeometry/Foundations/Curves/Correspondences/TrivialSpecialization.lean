import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.GenericPointStatement
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.RigidRepresentativeStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.LinearCombinationMap
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.TrivialSpecialization₇

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {Ω : Type} [Field Ω]

def spT : Sp Ω where
  w := ⊤
  ρ := { toFun := fun x => x.1, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
         map_add' := fun _ _ => rfl }
  loc := ⟨fun a ha => by
    have ha0 : (a : Ω) ≠ 0 := ha.ne_zero
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, ?_⟩
    apply Subtype.ext
    show (a : Ω) * (a : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ ha0⟩

theorem trivial_specialization_to_self (c : Ω) : (spT : Sp Ω).SpecializesTo₂ c c := ⟨ValuationSubring.mem_top _, rfl⟩

theorem finsupp_mapDomain_sub_int {α β : Type} (f : α → β) (x y : α →₀ ℤ) :
    Finsupp.mapDomain f (x - y) = Finsupp.mapDomain f x - Finsupp.mapDomain f y :=
  map_sub (Finsupp.mapDomain.addMonoidHom f) x y

theorem mapDomain_nInf {K : Type} [Field K] [Algebra K Ω] {C : Cv K Ω} (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (h : rp C.inf = C.inf) (N : ℤ) : Finsupp.mapDomain rp (C.nInf N) = C.nInf N := by
  unfold Cv.nInf
  have h1 := map_zsmul (Finsupp.mapDomain.addMonoidHom (M := ℤ) rp) N (Finsupp.single C.inf (1 : ℤ))
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, h] at h1
  exact h1

end PadicSections.G.TrivialSpecialization₇
