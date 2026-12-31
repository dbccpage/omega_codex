import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
section
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [Fintype G] (ρ : G →* Module.End R M) (u : Subgroup G → R)
def relativeAverageProjection (B C : Subgroup G) : Module.End R M := subgroupAverage₂ ρ u B - subgroupAverage₂ ρ u C
variable {ρ u} {B B' C : Subgroup G}
theorem relativeAverageProjection_mem_of_stable {S : Submodule R M} (h : ∀ c ∈ C, ∀ x ∈ S, ρ c x ∈ S) (hB : B ≤ C) {x : M} (hx : x ∈ S) : relativeAverageProjection ρ u B C x ∈ S := by
  have k : ∀ A ≤ C, subgroupAverage₂ ρ u A x ∈ S := fun A hA => by
    unfold subgroupAverage₂
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    exact S.smul_mem _ (S.sum_mem fun b _ => h b (hA b.2) x hx)
  exact S.sub_mem (k B hB) (k C le_rfl)
theorem relativeAverageProjection_selfAdjoint (ω : LinearMap.BilinForm R M) (h : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (x y : M) : ω (relativeAverageProjection ρ u B C x) y = ω x (relativeAverageProjection ρ u B C y) := by
  unfold relativeAverageProjection
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, LinearMap.sub_apply, v1_ad ω h, v1_ad ω h]
variable (hu : ∀ B : Subgroup G, u B * (Nat.card B : R) = 1)
include hu
theorem relativeAverageProjection_idempotent (hB : B ≤ C) : relativeAverageProjection ρ u B C * relativeAverageProjection ρ u B C = relativeAverageProjection ρ u B C := by
  unfold relativeAverageProjection
  rw [sub_mul, mul_sub, mul_sub, (v1_le hu (le_refl B)).1, (v1_le hu (le_refl C)).1, (v1_le hu hB).1, (v1_le hu hB).2]; abel
theorem relativeAverageProjection_mul_eq_zero (hB : B ≤ C) (hB' : B' ≤ C) (s : B ⊔ B' = C) (hc : ∀ b ∈ C, ∀ b' ∈ C, b' * b = b * b') : relativeAverageProjection ρ u B C * relativeAverageProjection ρ u B' C = 0 := by
  unfold relativeAverageProjection
  rw [sub_mul, mul_sub, mul_sub, v1_sup hu fun b hb b' hb' => hc b (hB hb) b' (hB' hb'), s, (v1_le hu (le_refl C)).1, (v1_le hu hB').1, (v1_le hu hB).2]; abel
theorem relativeAverageProjection_eq_self_iff (hB : B ≤ C) {x : M} : relativeAverageProjection ρ u B C x = x ↔ (∀ b ∈ B, ρ b x = x) ∧ subgroupAverage₂ ρ u C x = 0 := by
  refine ⟨fun h => ⟨fun b hb => ?_, ?_⟩, fun h => ?_⟩
  · rw [← h, ← Module.End.mul_apply]
    unfold relativeAverageProjection
    rw [mul_sub, v1_l hb, v1_l (hB hb)]
  · rw [← h, ← Module.End.mul_apply]
    unfold relativeAverageProjection
    rw [mul_sub, (v1_le hu hB).1, (v1_le hu (le_refl C)).1, sub_self, LinearMap.zero_apply]
  · unfold relativeAverageProjection
    rw [LinearMap.sub_apply, subgroupAverage_eq_self_of_fixed hu h.1, h.2, sub_zero]
theorem v1_e0 (hB : B ≤ C) {x : M} (h : ∀ c ∈ C, ρ c x = x) : relativeAverageProjection ρ u B C x = 0 := by
  unfold relativeAverageProjection
  rw [LinearMap.sub_apply, subgroupAverage_eq_self_of_fixed hu fun b hb => h b (hB hb), subgroupAverage_eq_self_of_fixed hu h, sub_self]
theorem relativeAverageProjection_mem_of_sub_mem {D : Submodule R M} (hB : B ≤ C) {x : M} (h : ∀ c ∈ C, ρ c x - x ∈ D) : relativeAverageProjection ρ u B C x ∈ D := by
  have k : ∀ A ≤ C, subgroupAverage₂ ρ u A x - x ∈ D := fun A hA => by
    have : subgroupAverage₂ ρ u A x - x = u A • ∑ b : A, (ρ b x - x) := by
      unfold subgroupAverage₂
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_sub, smul_smul, hu, one_smul, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [this]
    exact D.smul_mem _ (D.sum_mem fun b _ => h b (hA b.2))
  have : relativeAverageProjection ρ u B C x = (subgroupAverage₂ ρ u B x - x) - (subgroupAverage₂ ρ u C x - x) := by unfold relativeAverageProjection; rw [LinearMap.sub_apply]; abel
  rw [this]
  exact D.sub_mem (k B hB) (k C le_rfl)
theorem v1_fam {ι : Type} (s : Finset ι) (β : ι → Subgroup G) (h1 : ∀ i ∈ s, β i ≤ C) (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ⊔ β j = C) (hc : ∀ b ∈ C, ∀ b' ∈ C, b' * b = b * b') {i : ι} (hi : i ∈ s) :
    relativeAverageProjection ρ u (β i) C * ∑ j ∈ s, relativeAverageProjection ρ u (β j) C = relativeAverageProjection ρ u (β i) C := by
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j hj n => relativeAverageProjection_mul_eq_zero hu (h1 i hi) (h1 j hj) (h2 i hi j hj n.symm) hc) fun n => (n hi).elim, relativeAverageProjection_idempotent hu (h1 i hi)]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
