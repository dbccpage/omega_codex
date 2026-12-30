import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

namespace VDegOne

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem pole_single [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) :
    ∃ f : F, Transcendental k f ∧ ∃ D : HDiv k F, IsDivOf k F f D ∧
      ∃ m : ℤ, DivisorPolePart₂ D = Finsupp.single V m := by
  classical
  obtain ⟨⟨g, hg⟩, hU, hDiv, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  set E : HDiv k F := Finsupp.single V ((g : ℤ) + 1) with hEdef
  have hE : E.deg = g + 1 := by
    rw [hEdef]
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg V]
    simp
  have h2 : 2 ≤ Module.finrank k (LSp E) := by
    have := (hg.1 E).2
    rw [hE] at this
    omega
  obtain ⟨f, hfL, hfc⟩ := exists_inL_not_mem_range_of_two_le_finrank h2
  have htr : Transcendental k f := fun ha => hfc (hF.2.2 f ha)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hfc ⟨0, map_zero _⟩
  obtain ⟨D, hD⟩ := hDiv f hf0
  refine ⟨f, htr, D, hD, max (-D V) 0, ?_⟩
  ext W
  simp only [DivisorPolePart₂, Finsupp.mapRange_apply]
  by_cases hW : W = V
  · subst hW
    simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hW)]
    obtain ⟨t, ht⟩ := hU W
    have h1 := hfL W t ht
    rw [hD W t ht] at h1
    have hEW : E W = 0 := by simp [hEdef, Ne.symm hW]
    rw [hEW, neg_zero] at h1
    have := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero W ht)) ht.1).1 h1
    omega

end VDegOne

end G
end PadicSections

end
