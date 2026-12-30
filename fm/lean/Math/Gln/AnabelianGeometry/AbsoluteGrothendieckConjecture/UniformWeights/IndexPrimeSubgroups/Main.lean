import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.SecondCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.TensorInduction

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_main : Core_Cut p := by
  intro hTI hNrm hp2 F _ _ _ _ _ _ g n a b N hP hS hn H1 H2
  have hH : co_H p n N := ⟨H1, H2⟩
  by_contra hg
  push Not at hg
  have hS1 : IsProPSurfaceQuotient p ⊤ (N ⊤) (1 + n) := by
    have := (H1 ⊤ co_top_open).2.2.2; rwa [Subgroup.index_top, one_mul] at this
  obtain ⟨t, htl, y, hyN, hty⟩ := co_chi p hS hS1 hg
  let χ : F →* Multiplicative (ZMod p) :=
    { toFun := fun f => t ⟨f, trivial⟩
      map_one' := map_one t
      map_mul' := fun f g => map_mul t ⟨f, trivial⟩ ⟨g, trivial⟩ }
  have hχ : IsLocallyConstant χ := htl.comp_continuous (continuous_id.subtype_mk (fun _ => trivial))
  have hy0 : χ (y : F) ≠ 1 := hty
  by_cases hc : ∃ z, χ z ≠ 1 ∧ z ^ p ∈ N χ.ker
  · obtain ⟨z, hz, hzp⟩ := hc
    exact co_case2 p hNrm hp2 hH hn hP χ hχ hyN hy0 hz hzp
  · push Not at hc
    exact co_case1 p hTI hNrm hp2 hH hn hP χ hχ hyN hy0 hy0 (fun z hz => hc z hz)

end
end AbsoluteGrothendieck.UniformWeights.Core
