import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem sl_of (tt : TT) (kl : StableSubspacesSplitAlongLines) : SL := by
  intro p _ I _ U w W hp h k v hv
  have n : ∀ σ : padicAbsGaloisGroup p, zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ≠ 0 := fun σ => ((padicCyclotomicChar σ).isUnit.map (zC p)).ne_zero
  have := kl ℂ_[p] U I ⊤ (fun σ => MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] σ.1) (fun σ i => Units.mk0 _ (zpow_ne_zero (w i) (n σ.1))) W {i | w i = k}
    (Eventually.of_forall fun σ v hv => h σ.1 σ.2 v hv) (fun i hi j hj f hf => (tt p U f hp).1 (w j - w i) (fun σ hσ => ?_) fun e => hj ((sub_eq_zero.1 e).trans hi)) v hv
  · convert this using 3
    rfl
  · have a : zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ w i * σ • f = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ w j * f := eventually_top.1 hf ⟨σ, hσ⟩
    rw [zpow_sub₀ (n σ), div_mul_eq_mul_div, ← a, mul_div_cancel_left₀ _ (zpow_ne_zero _ (n σ))]
end ProPGrothendieck.HyperbolicCurves
