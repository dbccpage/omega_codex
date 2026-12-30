import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (act : OpenInertiaAction p h)

theorem OpenInertiaAction.fn_mem {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) : act σ = act.hom ⟨σ, hσ⟩ := dif_pos hσ

theorem OpenInertiaAction.fn_not {σ : padicInertiaSubgroup p} (hσ : σ ∉ act.G) : act σ = 1 := dif_neg hσ

theorem OpenInertiaAction.fn_one : act 1 = 1 := by
  rw [act.fn_mem act.G.one_mem]
  exact map_one act.hom

theorem OpenInertiaAction.fn_mul {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) :
    act (σ * τ) = act σ * act τ := by
  rw [act.fn_mem hσ, act.fn_mem hτ, act.fn_mem (act.G.mul_mem hσ hτ), ← map_mul]
  rfl

end AbsoluteGrothendieck.SenSplittingMarkedGroup
