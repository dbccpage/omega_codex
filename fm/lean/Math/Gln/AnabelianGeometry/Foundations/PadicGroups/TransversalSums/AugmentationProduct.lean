import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.SumDivisible
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.PrimitiveDirection

noncomputable section

open Classical

namespace PadicSections.G.CommutingOperators

open PadicSections.G.PeriodicSumBox PadicSections.G.PadicShearMap PadicSections.G.TransversalBoxEmbedding PadicSections.G.TransversalSumDivisible PadicSections.G.DivisibilityFromNorm

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

def th {Y : Type} [AddCommGroup Y] [Module ℤ_[l] Y]
    (α : Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] Y)
    (L : List (Multiplicative (Fin r → ℤ_[l]))) : Module.End ℤ_[l] Y :=
  (L.map fun t => α t - 1).prod

theorem th_comm {Y : Type} [AddCommGroup Y] [Module ℤ_[l] Y]
    (α : Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] Y)
    (L : List (Multiplicative (Fin r → ℤ_[l]))) (γ : Multiplicative (Fin r → ℤ_[l])) (y : Y) :
    α γ (th α L y) = th α L (α γ y) := by
  have hc : Commute (α γ) (th α L) := by
    apply Commute.list_prod_right
    intro b hb
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hb
    exact ((Commute.all γ t).map α).sub_right (Commute.one_right _)
  rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply]

theorem map_augmentationProduct {Y Y' : Type} [AddCommGroup Y] [Module ℤ_[l] Y] [AddCommGroup Y'] [Module ℤ_[l] Y']
    (α : Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] Y)
    (α' : Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] Y') (p : Y →ₗ[ℤ_[l]] Y')
    (hp : ∀ γ, p.comp (α γ) = (α' γ).comp p) (L : List (Multiplicative (Fin r → ℤ_[l]))) (y : Y) :
    p (th α L y) = th α' L (p y) := by
  induction L generalizing y with
  | nil => simp [th]
  | cons t L ih =>
    simp only [th, List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_sub] at ih ⊢
    rw [ih]
    have h1 := LinearMap.congr_fun (hp t) ((L.map fun t => α t - 1).prod y)
    simp only [LinearMap.comp_apply] at h1
    rw [h1, ih]

end PadicSections.G.CommutingOperators
