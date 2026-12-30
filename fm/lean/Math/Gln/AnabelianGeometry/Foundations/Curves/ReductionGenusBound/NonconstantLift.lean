import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs

noncomputable section

namespace PadicSections
namespace G

open B Classical

theorem grdOne2D2Lift_holds : GoodReductionHasNonconstant := by
  intro k₁ F _ _ _ O w g hg
  obtain ⟨h, hff, -⟩ := hg
  letI := (grdOneResHom (algebraMap k₁ F) O w h).toAlgebra
  obtain ⟨t, ht, -⟩ := hff.2.1
  obtain ⟨y0, rfl⟩ := IsLocalRing.residue_surjective t
  have hv : ∀ c ∈ O, w.valuation ((y0 : F) - algebraMap k₁ F c) = 1 := by
    intro c hc
    have hcw : algebraMap k₁ F c ∈ w := (h c).2 hc
    have hcomp : IsLocalRing.residue w ⟨_, hcw⟩ = algebraMap (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField w) (IsLocalRing.residue O ⟨c, hc⟩) := by
      rw [RingHom.algebraMap_toAlgebra]
      rfl
    have hres : IsLocalRing.residue w (y0 - ⟨_, hcw⟩) ≠ 0 := by
      intro h0
      rw [map_sub, sub_eq_zero, hcomp] at h0
      apply ht
      rw [h0]
      exact isAlgebraic_algebraMap _
    have hu : IsUnit (y0 - ⟨_, hcw⟩) := by
      by_contra hn
      exact hres ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
    exact (w.valuation_eq_one_iff _).1 hu
  refine ⟨y0, ?_, y0.2, hv⟩
  rintro ⟨c, hc⟩
  have hcO : c ∈ O := (h c).1 (by rw [hc]; exact y0.2)
  have h1 := hv c hcO
  rw [hc, sub_self, map_zero] at h1
  exact zero_ne_one h1

end G
end PadicSections
