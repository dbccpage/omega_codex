import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.WeylLemma
import Gln.AnabelianGeometry.RiemannExistence.Analysis.WeylLemmaTransfer

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem weyl_Y {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (W : Set Y) (hW : IsOpen W) (F : Y → ℂ) (hF : LocIntY p W F)
    (h : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a → tsupport a ⊆ W →
      ∫ z, fibreTrace₂ p (fun y => F y * dbarOnCover p a y) z = 0) :
    ∃ f : Y → ℂ, IsHolomorphicOnCover p W f ∧
      ∀ V s, IsLocSec p V s → s '' V ⊆ W → F ∘ s =ᵐ[volume.restrict V] f ∘ s :=
  weyl_Y_of (fun G hG F hF h => weyl_C G hG F hF h) hc W hW F hF h

end NonPolarizableAndCovers

end
