import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Layers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.TowerStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open Towers

theorem eigenformsAreCurves_of_proPReciprocity (riemann : AnabelianReciprocityLaw.TypeOfModel) (reciprocity : ProPReciprocity) (unique : CurveIsUnique)
    (towers : Tower.TowerTheorem) (curves : Tower.CurveTheorem) : EigenformsAreCurves := by
  intro K _ _ p g _ ι ρ hg hp hρ
  have odd : p ≠ 2 := by omega
  obtain ⟨limit, image, injective⟩ := towers K p g ι ρ hg hp hρ
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨Φ, c, lies, -⟩ := limit T
    obtain ⟨C, hC⟩ := (reciprocity p g K Φ.toLaw odd hg (isProSurfaceGroup_toLaw Φ) rfl).1.2
      ((image Φ).1 ⟨T, hT, ⟨c⟩⟩).2.2
    exact ⟨C, ⟨Φ, hC, lies⟩, Φ, hC, ⟨c⟩⟩
  · rintro C ⟨Φ, hC, lies⟩
    obtain ⟨Y, type, curve, quotient⟩ := exists_surjection_of_isCurve riemann hg (isProSurfaceGroup_toLaw Φ) ⟨C, hC⟩
    obtain ⟨T, hT, c⟩ := (curves K p g Y hg hp type curve).2 Φ ι ρ quotient hρ lies
    exact ⟨T, hT, Φ, hC, c⟩
  · rintro T T' C C' hT hT' ⟨Φ, hC, c⟩ ⟨Φ', hC', c'⟩
    refine (injective T T' Φ Φ' hT hT' c c').trans ⟨fun ⟨u, hu⟩ => ?_, fun ⟨e⟩ => ?_⟩
    · exact unique p g K Φ.toLaw C C' odd hg (isProSurfaceGroup_toLaw Φ) hC
        (isGroupOf_of_bijective hC' u.hom ⟨hu, u.surjective⟩ u.proj_hom)
    · obtain ⟨u, hu, proj⟩ := exists_bijective_of_iso hC' hC e.symm
      exact ⟨⟨u, hu.2, proj⟩, hu.1⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
