import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.CocycleOnCommutators

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

variable {p : ℕ} [Fact p.Prime]

theorem cup_wt (hT : TateTwistNoInvariants p) (hp2 : p ≠ 2) {H1 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] (ρ : H1 →* MulAut V) {g : ℕ} (α β : Fin g → V) (y : Fin 1 → V)
    (hrel : rel α β y = 1) (hMk : Marked p ρ y) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hle : H ≤ H1) {ψ ψ' m : V → ℂ_[p]}
    (hc : Continuous ψ) (hc' : Continuous ψ') (hmc : Continuous m)
    (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v)
    (hm : ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v)
    (hw : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ v)
    (hw' : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ' (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ' v) :
    ∑ i, (ψ (α i) * ψ' (β i) - ψ (β i) * ψ' (α i)) = 0 := by
  have hy := cupCocycle_cusp_eq_neg_sum ha ha' hm α β y hrel
  suffices h0 : m (y 0) = 0 by linear_combination hy - h0
  obtain ⟨e, he, he1, hσe⟩ := hMk 0
  have hψe : ∀ a, ψ (e (Multiplicative.ofAdd a)) = 0 := fun a => by
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.map_ofAdd_eq_mul_map_ofAdd_one hc ha e he a, he1, additive_cusp_eq_zero_of_rel ha α β y hrel, mul_zero]
  have hψe' : ∀ a, ψ' (e (Multiplicative.ofAdd a)) = 0 := fun a => by
    rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.map_ofAdd_eq_mul_map_ofAdd_one hc' ha' e he a, he1, additive_cusp_eq_zero_of_rel ha' α β y hrel, mul_zero]
  have hme : ∀ a, m (e (Multiplicative.ofAdd a)) = (rankOneBaseCp p).ι a * m (y 0) := by
    intro a
    have hadd : ∀ u v : Multiplicative ℤ_[p], m (e (u * v)) = m (e u) + m (e v) := by
      intro u v
      rw [map_mul, hm, show u = Multiplicative.ofAdd (Multiplicative.toAdd u) from rfl, hψe,
        zero_mul, add_zero]
    have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.map_ofAdd_eq_mul_map_ofAdd_one (hmc.comp he) hadd (MonoidHom.id _) continuous_id a
    simpa [he1] using this
  refine hT hp2 H (-1) (m (y 0)) hH (by norm_num) ?_
  intro σ hσ
  set σ1 : H1 := ⟨σ, hle hσ⟩
  obtain ⟨t, ht⟩ := hσe σ1
  have hwσ : ∀ v, ψ (ρ σ1 v) = σ • ψ v := hw σ1 hσ
  have hwσ' : ∀ v, ψ' (ρ σ1 v) = σ • ψ' v := hw' σ1 hσ
  have hsa : ∀ x z : ℂ_[p], σ • (x + z) = σ • x + σ • z := fun x z => by
    exact map_add (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) x z
  have hsm : ∀ x z : ℂ_[p], σ • (x * z) = σ • x * σ • z := fun x z => by
    exact map_mul (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) x z
  have hD : ∀ u v, (fun w => m (ρ σ1 w) - σ • m w) (u * v) =
      (fun w => m (ρ σ1 w) - σ • m w) u + (fun w => m (ρ σ1 w) - σ • m w) v := by
    intro u v
    simp only
    rw [map_mul, hm, hm, hwσ, hwσ', hsa, hsa, hsm]
    ring
  have hD0 : m (ρ σ1 (y 0)) - σ • m (y 0) = 0 :=
    additive_cusp_eq_zero_of_rel (ψ := fun w => m (ρ σ1 w) - σ • m w) hD α β y hrel
  rw [ht, cup_conj ha ha' hm (hψe _) (hψe' _), hme, sub_eq_zero] at hD0
  have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
    have := chiPow_ne σ 1
    rwa [chiPow_eq, zpow_one] at this
  rw [chiPow_eq, ← hD0, zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
