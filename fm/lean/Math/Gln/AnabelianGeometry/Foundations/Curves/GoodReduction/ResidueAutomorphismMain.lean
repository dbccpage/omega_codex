import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueAutomorphism

noncomputable section

namespace PadicSections
namespace G

theorem residueAutomorphismInduced_holds₂ : ResidueAutomorphismInduced := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ _ _ S z _ _ O _ G io R a _ haB
  let e := ValuationSubringRestrictAut R.B a haB
  have key : ∀ b, InducedResidueAut R.B R.r R.r_surj R.r_ker e (R.r b) = R.r (e b) :=
    inducedResidueAut_r R.B R.r R.r_surj R.r_ker e
  refine ⟨InducedResidueAut R.B R.r R.r_surj R.r_ker e, fun b => ⟨(haB b).2 b.2, ?_⟩, ?_⟩
  · rw [key]; rfl
  · intro g g' hg y
    obtain ⟨c, hc⟩ := R.r_surj ((InducedResidueAut R.B R.r R.r_surj R.r_ker e).symm y)
    have hy : y = R.r (e c) := by rw [← key, hc, RingEquiv.apply_symm_apply]
    obtain ⟨h1, h1'⟩ := R.red_r g c
    obtain ⟨h2, h2'⟩ := R.red_r g' (e c)
    rw [← hc, ← h1', key, hy, ← h2']
    congr 1
    apply Subtype.ext
    show g' (a c) = a (g c)
    rw [hg]
    simp

end G
end PadicSections
