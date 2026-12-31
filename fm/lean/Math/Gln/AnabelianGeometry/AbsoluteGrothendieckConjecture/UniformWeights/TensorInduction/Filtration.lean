import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.ProjectorNormCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.SmoothRepresentations

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)
  (ρ : Representation (ZMod p) G M) (P : Finset (ZMod p) → Module.End (ZMod p) M)

def isGradedProjectorFamily : Prop := (∀ S T, P S * P T = if S = T then P S else 0) ∧ (∑ S, P S = 1) ∧
  ∀ (g : G) (S S' : Finset (ZMod p)), ¬ translateFinsetZMod (F.χ g) S ⊆ S' → P S' * ρ g * P S = 0

variable {F ρ P}
variable (hP : isGradedProjectorFamily F ρ P)
include hP

theorem projector_projector_eq_ite (S T : Finset (ZMod p)) (m : M) : P S (P T m) = if S = T then P S m else 0 := by
  have := LinearMap.congr_fun (hP.1 S T) m
  rw [Module.End.mul_apply] at this
  rw [this]; split_ifs <;> rfl

theorem eq_sum_gradedProjector_apply (m : M) : m = ∑ S, P S m := by
  have := LinearMap.congr_fun hP.2.1 m
  rw [LinearMap.sum_apply] at this
  rw [this]; rfl

theorem projector_action_projector_eq_zero (g : G) (S S' : Finset (ZMod p)) (h : ¬ translateFinsetZMod (F.χ g) S ⊆ S') (m : M) :
    P S' (ρ g (P S m)) = 0 := by
  have := LinearMap.congr_fun (hP.2.2 g S S' h) m
  simpa using this

omit hP in
def factorFiltration (P : Finset (ZMod p) → Module.End (ZMod p) M) (j : ℕ) : Submodule (ZMod p) M where
  carrier := {m | ∀ S : Finset (ZMod p), S.card < j → P S m = 0}
  add_mem' := by
    intro a b ha hb S hS
    simp only [Set.mem_setOf_eq] at ha hb
    rw [map_add, ha S hS, hb S hS, add_zero]
  zero_mem' := by intro S _; simp
  smul_mem' := by
    intro c a ha S hS
    simp only [Set.mem_setOf_eq] at ha
    rw [map_smul, ha S hS, smul_zero]

omit hP in
theorem mem_factorFiltration_iff (j : ℕ) (m : M) : m ∈ factorFiltration P j ↔ ∀ S : Finset (ZMod p), S.card < j → P S m = 0 :=
  Iff.rfl

theorem projector_mem_factorFiltration (j : ℕ) (S : Finset (ZMod p)) (m : M) (hm : m ∈ factorFiltration P j) : P S m ∈ factorFiltration P j := by
  intro T hT
  rw [projector_projector_eq_ite hP]
  split_ifs with h
  · subst h; exact hm T hT
  · rfl

theorem action_mem_factorFiltration (j : ℕ) (g : G) (m : M) (hm : m ∈ factorFiltration P j) : ρ g m ∈ factorFiltration P j := by
  intro S' hS'
  rw [eq_sum_gradedProjector_apply hP m, map_sum, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card < j
  · rw [hm S hS, map_zero, map_zero]
  · apply projector_action_projector_eq_zero hP
    intro hsub
    have := Finset.card_le_card hsub
    rw [card_translateFinsetZMod] at this
    omega

omit hP in
theorem factorFiltration_succ_le (j : ℕ) : factorFiltration P (j + 1) ≤ factorFiltration P j := fun _ hm S hS => hm S (by omega)

theorem translateFinsetZMod_injective (c : ZMod p) (S R : Finset (ZMod p)) (h : translateFinsetZMod c R = translateFinsetZMod c S) : R = S := by
  have := congrArg (translateFinsetZMod (-c)) h
  rwa [translateFinsetZMod_translateFinsetZMod, translateFinsetZMod_translateFinsetZMod, add_neg_cancel, translateFinsetZMod_zero, translateFinsetZMod_zero] at this

theorem tensorInduction_key1 (j : ℕ) (g : G) (S : Finset (ZMod p)) (hS : S.card = j) (m : M) (hm : m ∈ factorFiltration P j) :
    ρ g (P S m) - P (translateFinsetZMod (F.χ g) S) (ρ g m) ∈ factorFiltration P (j + 1) := by
  intro T hT
  rw [map_sub]
  rcases Nat.lt_or_ge T.card j with hlt | hge
  · rw [action_mem_factorFiltration hP j g _ (projector_mem_factorFiltration hP j S m hm) T hlt,
      projector_mem_factorFiltration hP j _ _ (action_mem_factorFiltration hP j g m hm) T hlt, sub_zero]
  have hTj : T.card = j := by omega
  by_cases hTS : T = translateFinsetZMod (F.χ g) S
  · subst hTS
    rw [projector_projector_eq_ite hP, if_pos rfl, sub_eq_zero]
    conv_rhs => rw [eq_sum_gradedProjector_apply hP m, map_sum, map_sum]
    rw [Finset.sum_eq_single S]
    · intro R _ hRS
      by_cases hR : R.card < j
      · rw [hm R hR, map_zero, map_zero]
      · apply projector_action_projector_eq_zero hP
        intro hsub
        have hc := Finset.card_le_card hsub
        rw [card_translateFinsetZMod, card_translateFinsetZMod] at hc
        have := Finset.eq_of_subset_of_card_le hsub (by rw [card_translateFinsetZMod, card_translateFinsetZMod]; omega)
        exact hRS (translateFinsetZMod_injective hP _ _ _ this)
    · intro h; exact absurd (Finset.mem_univ S) h
  · rw [projector_projector_eq_ite hP, if_neg hTS, sub_zero]
    apply projector_action_projector_eq_zero hP
    intro hsub
    exact hTS (Finset.eq_of_subset_of_card_le hsub (by rw [card_translateFinsetZMod]; omega)).symm

theorem tensorInduction_key2 (j : ℕ) (m : M) (hm : m ∈ factorFiltration P j) :
    ∑ S ∈ Finset.powersetCard j Finset.univ, P S m - m ∈ factorFiltration P (j + 1) := by
  classical
  intro T hT
  rw [map_sub, map_sum]
  simp only [projector_projector_eq_ite hP]
  rw [Finset.sum_ite_eq]
  rcases Nat.lt_or_ge T.card j with hlt | hge
  · rw [if_neg (by rw [Finset.mem_powersetCard]; omega), hm T hlt, sub_zero]
  · rw [if_pos (by rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, by omega⟩), sub_self]

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
