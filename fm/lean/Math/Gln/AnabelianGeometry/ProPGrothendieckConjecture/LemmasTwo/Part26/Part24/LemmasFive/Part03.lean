import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
section
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [Fintype G] (ρ : G →* Module.End R M) (u : Subgroup G → R)
def subgroupAverage₂ (B : Subgroup G) : Module.End R M := u B • ∑ b : B, ρ b
variable {ρ u} {B C : Subgroup G}
theorem v1_l {b : G} (hb : b ∈ B) : ρ b * subgroupAverage₂ ρ u B = subgroupAverage₂ ρ u B := by
  unfold subgroupAverage₂
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨b, hb⟩ : B)) _ _ fun c => (map_mul ρ b c).symm
theorem v1_r {b : G} (hb : b ∈ B) : subgroupAverage₂ ρ u B * ρ b = subgroupAverage₂ ρ u B := by
  unfold subgroupAverage₂
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight (⟨b, hb⟩ : B)) _ _ fun c => (map_mul ρ (c : G) b).symm
theorem v1_cm {g : G} (h : ∀ b ∈ B, g * b = b * g) : ρ g * subgroupAverage₂ ρ u B = subgroupAverage₂ ρ u B * ρ g := by
  unfold subgroupAverage₂
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [← map_mul, ← map_mul, h c c.2]
variable (hu : ∀ B : Subgroup G, u B * (Nat.card B : R) = 1)
include hu
theorem subgroupAverage_eq_self_of_fixed {x : M} (h : ∀ b ∈ B, ρ b x = x) : subgroupAverage₂ ρ u B x = x := by
  unfold subgroupAverage₂
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun (c : B) _ => h c c.2, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, hu, one_smul]
theorem v1_le (h : B ≤ C) : subgroupAverage₂ ρ u C * subgroupAverage₂ ρ u B = subgroupAverage₂ ρ u C ∧ subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u C = subgroupAverage₂ ρ u C :=
  ⟨by
    show subgroupAverage₂ ρ u C * (u B • ∑ b : B, ρ b) = _
    rw [mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun (c : B) _ => v1_r (ρ := ρ) (u := u) (h c.2), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_smul, hu, one_smul],
   LinearMap.ext fun x => subgroupAverage_eq_self_of_fixed hu fun b hb => by rw [← Module.End.mul_apply, v1_l (h hb)]⟩
theorem v1_sup {B' : Subgroup G} (hc : ∀ b ∈ B, ∀ b' ∈ B', b' * b = b * b') : subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B' = subgroupAverage₂ ρ u (B ⊔ B') := LinearMap.ext fun x => by
  let St : Subgroup G :=
    { carrier := {g | ρ g ((subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B') x) = (subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B') x}
      mul_mem' := fun {a b} ha hb => by rw [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have s : B ⊔ B' ≤ St := sup_le (fun b hb => by
    show ρ b ((subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B') x) = _
    rw [← Module.End.mul_apply, ← mul_assoc, v1_l hb]) fun b' hb' => by
    show ρ b' ((subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B') x) = _
    rw [← Module.End.mul_apply, ← mul_assoc, v1_cm fun b hb => hc b hb b' hb', mul_assoc, v1_l hb']
  have := subgroupAverage_eq_self_of_fixed hu (B := B ⊔ B') (x := (subgroupAverage₂ ρ u B * subgroupAverage₂ ρ u B') x) fun g hg => s hg
  rw [← this, ← Module.End.mul_apply, ← mul_assoc, (v1_le hu le_sup_left).1, (v1_le hu le_sup_right).1]
omit hu in
theorem v1_ad (ω : LinearMap.BilinForm R M) (h : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (x y : M) : ω (subgroupAverage₂ ρ u B x) y = ω x (subgroupAverage₂ ρ u B y) := by
  unfold subgroupAverage₂
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun b => ?_
  rw [← h (b : G)⁻¹ (ρ b x) y, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rfl
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
