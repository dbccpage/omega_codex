import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.InducedCrossedHomomorphism

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable {Φ : Type} [Group Φ] {M : Type} [AddCommGroup M]

open Classical in
def subgroupTransfer (W V : Subgroup Φ) [W.Normal] (η : Φ → M) (g : Φ) : M :=
  if h : g ∈ V then ∑ᶠ t : V ⧸ W.subgroupOf V, η (transversalCocycle₂ (W.subgroupOf V) ⟨g, h⟩ t : V) else 0

variable (W V : Subgroup Φ) [W.Normal]

theorem transfer_coe_eq_sum [Fintype (V ⧸ W.subgroupOf V)] (η : Φ → M) (g : V) :
    subgroupTransfer W V η g = ∑ t : V ⧸ W.subgroupOf V, η (transversalCocycle₂ (W.subgroupOf V) g t : V) := by
  unfold subgroupTransfer
  rw [dif_pos g.2, finsum_eq_sum_of_fintype]

theorem transferFactor_mem (g : V) (t : V ⧸ W.subgroupOf V) : ((transversalCocycle₂ (W.subgroupOf V) g t : V) : Φ) ∈ W :=
  Subgroup.mem_subgroupOf.1 (transversalCocycle_mem _ g t)

theorem transfer_mul_eq_add [Finite (V ⧸ W.subgroupOf V)] {η : Φ → M}
    (hη : ∀ a ∈ W, ∀ b ∈ W, η (a * b) = η a + η b) {g h : Φ} (hg : g ∈ V) (hh : h ∈ V) :
    subgroupTransfer W V η (g * h) = subgroupTransfer W V η g + subgroupTransfer W V η h := by
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  have e := transfer_coe_eq_sum W V η (⟨g, hg⟩ * ⟨h, hh⟩)
  have e1 := transfer_coe_eq_sum W V η ⟨g, hg⟩
  have e2 := transfer_coe_eq_sum W V η ⟨h, hh⟩
  refine e.trans ?_
  rw [e1, e2, ← Equiv.sum_comp (Equiv.mulLeft ((⟨g, hg⟩ : V) : V ⧸ W.subgroupOf V)⁻¹)
    (fun t => η (transversalCocycle₂ (W.subgroupOf V) ⟨h, hh⟩ t : V)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [transversalCocycle_mul, Subgroup.coe_mul]
  exact hη _ (transferFactor_mem W V _ _) _ (transferFactor_mem W V _ _)

theorem transfer_map₂ [Finite (V ⧸ W.subgroupOf V)] {M' : Type} [AddCommGroup M'] (f : M →+ M')
    (η : Φ → M) {g : Φ} (hg : g ∈ V) : subgroupTransfer W V (fun y => f (η y)) g = f (subgroupTransfer W V η g) := by
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  rw [transfer_coe_eq_sum W V η ⟨g, hg⟩, transfer_coe_eq_sum W V _ ⟨g, hg⟩, map_sum]

theorem transfer_eq_corestriction (hWV : W ≤ V) (β : Φ → M) {r : Φ} (hr : r ∈ W) :
    subgroupTransfer W V β r = cor V W β r := by
  unfold subgroupTransfer cor
  rw [dif_pos (hWV hr)]
  refine finsum_congr fun t => ?_
  rw [transversalCocycle_of_mem _ (Subgroup.mem_subgroupOf.2 hr)]
  rfl

variable [TopologicalSpace Φ] [IsTopologicalGroup Φ]

theorem continuous_transferFactor (hWo : IsOpen (W : Set Φ)) (t : V ⧸ W.subgroupOf V) :
    Continuous fun g : V => ((transversalCocycle₂ (W.subgroupOf V) g t : V) : Φ) := by
  have ho : IsOpen ((W.subgroupOf V : Subgroup V) : Set V) := hWo.preimage continuous_subtype_val
  have := QuotientGroup.discreteTopology ho
  have h1 : Continuous fun q : V ⧸ W.subgroupOf V => (Quotient.out (q⁻¹ * t) : V) :=
    continuous_of_discreteTopology
  exact continuous_subtype_val.comp
    ((continuous_const.mul continuous_id).mul (h1.comp QuotientGroup.continuous_mk))

theorem transfer_hom_of_isOpen [TopologicalSpace M] [ContinuousAdd M] [Finite (V ⧸ W.subgroupOf V)]
    (hWo : IsOpen (W : Set Φ)) {η : Φ → M} (hη : IsContinuousHomOn W η) : IsContinuousHomOn V (subgroupTransfer W V η) := by
  refine ⟨?_, fun _ hg _ hh => transfer_mul_eq_add W V hη.2 hg hh⟩
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (V : Set Φ).domRestrict (subgroupTransfer W V η) = fun g : V =>
      ∑ t : V ⧸ W.subgroupOf V, η (transversalCocycle₂ (W.subgroupOf V) g t : V) :=
    funext fun g => transfer_coe_eq_sum W V η g
  rw [e]
  exact continuous_finset_sum _ fun t _ =>
    hη.1.comp_continuous (continuous_transferFactor W V hWo t) fun g => transferFactor_mem W V g t

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
