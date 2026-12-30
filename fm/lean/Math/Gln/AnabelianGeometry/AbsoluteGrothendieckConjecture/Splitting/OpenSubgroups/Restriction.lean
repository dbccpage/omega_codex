import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.RestrictedTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hom_eq_zero_of_vanishes_on_preimage {F G : Type} [Group F] [Group G] (ι : G →* F) (N : Subgroup F) [N.Normal]
    (hNi : N.index ≠ 0) (f : G → ℂ_[p]) (hf : ∀ x y, f (x * y) = f x + f y)
    (h0 : ∀ x, ι x ∈ N → f x = 0) (x : G) : f x = 0 := by
  have h1 : f 1 = 0 := by
    have := hf 1 1
    rw [mul_one] at this
    linear_combination -this
  have hpow : ∀ n : ℕ, f (x ^ n) = n * f x := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring
  have hmem : ι (x ^ N.index) ∈ N := by rw [map_pow]; exact Subgroup.pow_index_mem N (ι x)
  have := h0 _ hmem
  rw [hpow] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hNi)

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} (M : Subgroup V) (N : Subgroup F)
  (hNB : N ≤ M.map V.subtype)

def normalSubgroupInclusion (n : N) : M := ofMapSubtype M ⟨n, hNB n.2⟩

theorem J_coe (n : N) : (((normalSubgroupInclusion M N hNB n : M) : V) : F) = n := rfl

theorem normalSubgroupInclusion_mul (a b : N) : normalSubgroupInclusion M N hNB (a * b) = normalSubgroupInclusion M N hNB a * normalSubgroupInclusion M N hNB b := rfl

theorem continuous_normalSubgroupInclusion : Continuous (normalSubgroupInclusion M N hNB) :=
  Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

theorem normalSubgroupInclusion_mk (x : M) (h : ((x : V) : F) ∈ N) : normalSubgroupInclusion M N hNB ⟨_, h⟩ = x := rfl

def homRestrictToNormal : ContinuousPadicComplexHoms p M →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p N where
  toFun φ := ⟨fun n => (φ : M → ℂ_[p]) (normalSubgroupInclusion M N hNB n),
    ⟨φ.2.1.comp (continuous_normalSubgroupInclusion M N hNB), fun a b => by
      show (φ : M → ℂ_[p]) (normalSubgroupInclusion M N hNB (a * b)) = _
      rw [normalSubgroupInclusion_mul]; exact φ.2.2 _ _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homRestrictToNormal_apply (φ : ContinuousPadicComplexHoms p M) (n : N) :
    (homRestrictToNormal p M N hNB φ : N → ℂ_[p]) n = (φ : M → ℂ_[p]) (normalSubgroupInclusion M N hNB n) := rfl

theorem homRestrictToNormal_injective [N.Normal] (hNi : N.index ≠ 0) : Function.Injective (homRestrictToNormal p M N hNB) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  refine Subtype.ext (funext fun x => ?_)
  refine hom_eq_zero_of_vanishes_on_preimage p (V.subtype.comp M.subtype) N hNi (φ : M → ℂ_[p]) φ.2.2 (fun y hy => ?_) x
  have := congrFun (congrArg Subtype.val hφ) ⟨_, hy⟩
  exact this
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
