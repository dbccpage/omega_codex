import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FunctionFieldStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.FrobeniusPowerOnTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.LayerRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.PeriodicOrbits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem layerFrobenius_over (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    ∀ (V : HPlace k (towerLayerField H)) (W : ValuationSubring (twT k L A l S)),
      W.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
      (V ∈ layerPlaces₂ H ↔ twOverSet k L S _ W) := by
  let _ := layerConstantAlgebra H
  intro V W hW
  have e : W.comap (algebraMap L (twT k L A l S)) = V.1.comap (algebraMap L (towerLayerField H)) := by
    rw [← hW]; rfl
  show (∃ V₀ ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = V₀.1) ↔
    ∃ V₀ ∈ S, W.comap (algebraMap L (twT k L A l S)) = V₀.1
  rw [e]

theorem coe_iterate_towerLayerField (H : Subgroup (towerGaloisGroup₂ k L A l S)) (Ψ : twT k L A l S ≃+* twT k L A l S)
    (τ : towerLayerField H ≃+* towerLayerField H) (hτ : ∀ x : towerLayerField H, ((τ x : towerLayerField H) : twT k L A l S) = Ψ x)
    (m : ℕ) (x : towerLayerField H) :
    (((⇑τ)^[m] x : towerLayerField H) : twT k L A l S) = (⇑Ψ)^[m] (x : twT k L A l S) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hτ, ih]

theorem finite_orbit_towerLayerField (H : Subgroup (towerGaloisGroup₂ k L A l S)) (Ψ : twT k L A l S ≃+* twT k L A l S)
    (τ : towerLayerField H ≃+* towerLayerField H) (hτ : ∀ x : towerLayerField H, ((τ x : towerLayerField H) : twT k L A l S) = Ψ x)
    (hper : ∀ y : twT k L A l S, ∃ n : ℕ, 0 < n ∧ (⇑Ψ)^[n] y = y) (x : towerLayerField H) :
    {y | ∃ m : ℕ, (⇑τ)^[m] x = y}.Finite := by
  classical
  obtain ⟨n, hn, hx⟩ := hper (x : twT k L A l S)
  have hp : Function.IsPeriodicPt (⇑τ) n x :=
    Subtype.ext (by rw [coe_iterate_towerLayerField H Ψ τ hτ n x]; exact hx)
  refine ((Finset.range n).image fun m => (⇑τ)^[m] x).finite_toSet.subset ?_
  rintro _ ⟨m, rfl⟩
  rw [Finset.coe_image]
  exact ⟨m % n, Finset.mem_range.2 (Nat.mod_lt _ hn), hp.iterate_mod_apply m⟩

end G
end PadicSections

end
