import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem degreeTwoFunctionOfPencil_of_riemannRoch (q : ℕ) (hU : UniformizersExist.{u}) (hP : PoleDegreeEqFieldDegree.{u}) (hR : RiemannRochLargeDegreeUpperBound.{u}) :
    DegreeTwoFunctionOfPencil.{u} q := by
  intro k F _ _ _ _ _ _ _ hF g hg hg2 D hD0 hDd hl
  obtain ⟨f, hfL, hfc⟩ := exists_inL_not_mem_range_of_two_le_finrank hl
  have hft : Transcendental k f := fun ha => hfc (hF.2.2 f ha)
  obtain ⟨⟨Df, hDf⟩, hf2⟩ := hP k F hF f hft
  obtain ⟨hfin, hdeg⟩ := hf2 Df hDf
  refine ⟨f, ?_⟩
  have hPD : ∀ V, DivisorPolePart₂ Df V ≤ D V := fun V => by
    obtain ⟨t, ht⟩ := hU k F hF V
    have h1 := le_of_inL hDf hfL V t ht
    rw [poleDivisor_apply₃]
    exact max_le (by linarith) (hD0 V)
  have hle := hDiv_deg_mono hPD
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {f}) F := Module.finrank_pos
  have hne1 : Module.finrank (IntermediateField.adjoin k {f}) F ≠ 1 := fun h1 =>
    no_deg1 hR hF hg (by omega) hft hDf (by rw [← hdeg, h1]; rfl)
  omega

end O
end PadicSections
