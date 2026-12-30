import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Equidistribution
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.ReadingInjective
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.ConditionalEquidistribution

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset Filter KummerReductionSourceData

theorem box_holds {K : Type} [Field K] : Box (K := K) := by
  intro hF p X hS hq hFar hI wep wj f1 f2 hwep0 hwj0 hwep hwj hf1 hf2 hbg N hN ε hε
  obtain ⟨i1, hi1⟩ := PadicSections.G.DigitBoxEventualBound.ev1 p X hS hq hI hF wep hwep (blkOf X wj f1 f2 N) ε hε
  have hev : ∀ j ∈ (univ : Finset (Fin X.J)), ∀ᶠ i in atTop, ∀ ta : ℕ,
      PositionsAdmissible X wep.length (blkOf X wj f1 f2 N).length i.factorial ta →
      frac (q := qq X) (i := i) (fun h => ¬ ∃ c < N,
        CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep (blkOf X wj f1 f2 N) i ta h) j c) ≤
        (1 - et X (wj j).length) ^ N + ε := by
    intro j _
    obtain ⟨i0, hi0⟩ := PadicSections.G.DigitBoxFinalEstimate.ev2j p X hS hq hI hF PadicSections.G.ArcCopyPositions.copiesEndInBlock_holds
      PadicSections.G.ArcCopyPositions.rhoInj_holds PadicSections.G.ArcCopyPositions.rhoOff_holds wep wj f1 f2 j (hwj j)
      (fun l hl j' hj' => hbg j l hl j' hj') N ε hε
    exact Filter.eventually_atTop.2 ⟨i0, hi0⟩
  rw [← Filter.eventually_all_finset] at hev
  obtain ⟨i2, hi2⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max i1 i2, fun i hi ta hpos => ⟨hi1 i (le_of_max_le_left hi) ta hpos.1, fun j => ?_⟩⟩
  exact hi2 i (le_of_max_le_right hi) j (mem_univ _) ta hpos

end DigitBackgroundSet
end G
end PadicSections
