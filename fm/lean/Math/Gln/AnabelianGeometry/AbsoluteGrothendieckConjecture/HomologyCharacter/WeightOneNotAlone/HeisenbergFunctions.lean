import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.SenOperatorDepthTwo
noncomputable section
variable {G : Type} [Group G] {A : Type} [CommRing A]

def tw_Hs (l l' f : G → A) : Prop :=
  (∀ u v : G, l (u * v) = l u + l v) ∧ (∀ u v : G, l' (u * v) = l' u + l' v) ∧
    ∀ u v : G, f (u * v) = f u + f v + l u * l' v

theorem tw_add_one {l : G → A} (h : ∀ u v : G, l (u * v) = l u + l v) : l 1 = 0 := by
  have e := h 1 1
  rw [mul_one] at e
  linear_combination -e

theorem tw_add_inv {l : G → A} (h : ∀ u v : G, l (u * v) = l u + l v) (u : G) : l u⁻¹ = - l u := by
  have e := h u u⁻¹
  rw [mul_inv_cancel, tw_add_one h] at e
  linear_combination -e

theorem tw_add_comm {l : G → A} (h : ∀ u v : G, l (u * v) = l u + l v) (u v : G) :
    l (u * v * u⁻¹ * v⁻¹) = 0 := by
  rw [h, h, h, tw_add_inv h, tw_add_inv h]; ring

theorem tw_hs_one {l l' f : G → A} (h : tw_Hs l l' f) : f 1 = 0 := by
  have e := h.2.2 1 1
  rw [mul_one, tw_add_one h.1] at e
  linear_combination -e

theorem tw_hs_inv {l l' f : G → A} (h : tw_Hs l l' f) (u : G) : f u⁻¹ = - f u + l u * l' u := by
  have e := h.2.2 u u⁻¹
  rw [mul_inv_cancel, tw_hs_one h, tw_add_inv h.2.1] at e
  linear_combination -e

theorem tw_hs_comm {l l' f : G → A} (h : tw_Hs l l' f) (u v : G) :
    f (u * v * u⁻¹ * v⁻¹) = l u * l' v - l v * l' u := by
  obtain ⟨h1, h2, h3⟩ := id h
  simp only [h1, h3, tw_hs_inv h, tw_add_inv h1, tw_add_inv h2]
  ring

def tw_K {l l' f : G → A} (h : tw_Hs l l' f) : Subgroup G where
  carrier := {v | l v = 0 ∧ l' v = 0 ∧ f v = 0}
  one_mem' := ⟨tw_add_one h.1, tw_add_one h.2.1, tw_hs_one h⟩
  mul_mem' := fun {u v} hu hv => by
    refine ⟨?_, ?_, ?_⟩
    · rw [h.1, hu.1, hv.1, add_zero]
    · rw [h.2.1, hu.2.1, hv.2.1, add_zero]
    · rw [h.2.2, hu.2.2, hv.2.2, hu.1]; ring
  inv_mem' := fun {u} hu => by
    refine ⟨?_, ?_, ?_⟩
    · rw [tw_add_inv h.1, hu.1, neg_zero]
    · rw [tw_add_inv h.2.1, hu.2.1, neg_zero]
    · rw [tw_hs_inv h, hu.2.2, hu.1]; ring

theorem tw_K_normal {l l' f : G → A} (h : tw_Hs l l' f) : (tw_K h).Normal := by
  refine ⟨fun v hv u => ⟨?_, ?_, ?_⟩⟩
  · rw [h.1, h.1, tw_add_inv h.1, hv.1]; ring
  · rw [h.2.1, h.2.1, tw_add_inv h.2.1, hv.2.1]; ring
  · rw [h.2.2, h.2.2, tw_hs_inv h, h.1, tw_add_inv h.2.1, hv.1, hv.2.1, hv.2.2]; ring

theorem tw_R_le [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [T2Space A]
    {l l' f : G → A} (h : tw_Hs l l' f) (hl : Continuous l) (hl' : Continuous l') (hf : Continuous f)
    {g : ℕ} (gen : Fin g × Fin 2 → G)
    (hi : ∀ i : Fin g, l (gen (i, 0)) * l' (gen (i, 1)) - l (gen (i, 1)) * l' (gen (i, 0)) = 0)
    (v : G) (hv : v ∈ DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) : l v = 0 ∧ l' v = 0 ∧ f v = 0 := by
  have hN := tw_K_normal h
  have hx : w21_x gen ∈ tw_K h := by
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨tw_add_comm h.1 _ _, tw_add_comm h.2.1 _ _, (tw_hs_comm h _ _).trans (hi i)⟩
  have hc : IsClosed (tw_K h : Set G) :=
    (isClosed_eq hl continuous_const).inter
      ((isClosed_eq hl' continuous_const).inter (isClosed_eq hf continuous_const))
  have hle : DepthThreeHigherOrderDivision.surfaceRelatorClosure gen ≤ tw_K h :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hx)) hc
  exact hle hv

theorem tw_desc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (π : X → Y) (hc : Continuous π) (hs : Function.Surjective π)
    (φ : X → Z) (hφ : Continuous φ) (hf : ∀ u v : X, π u = π v → φ u = φ v) :
    ∃ ψ : Y → Z, Continuous ψ ∧ ∀ u : X, ψ (π u) = φ u := by
  have e : ∀ u : X, φ (Function.surjInv hs (π u)) = φ u :=
    fun u => hf _ _ (Function.surjInv_eq hs _)
  refine ⟨fun y => φ (Function.surjInv hs y), ?_, e⟩
  rw [(Topology.IsQuotientMap.of_surjective_continuous hs hc).continuous_iff]
  exact hφ.congr fun u => (e u).symm

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
