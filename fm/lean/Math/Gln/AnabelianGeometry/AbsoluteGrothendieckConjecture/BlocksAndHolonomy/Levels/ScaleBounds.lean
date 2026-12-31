import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Levels.ExponentsAndScales

namespace AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
variable (M : Dat p) (G : GaussField₂ p g) (lv : Fin g → ℕ) (c : Fin g → Fin M.h → ℂ_[p]) (m0 B : ℝ)

theorem levelScale_le_of_le {j k : ℕ} (h : j ≤ k) : levelScale₂ M G lv c m0 B k ≤ levelScale₂ M G lv c m0 B j :=
  antitone_nat_of_succ_le (levelScale_succ_le₂ M G lv c m0 B) h

theorem levelScale_lt_mul_zpow₂ (hm : 0 < m0) (j : ℕ) :
    levelScale₂ M G lv c m0 B j < m0 * (p : ℝ) ^ (-(levelExponent₃ M G lv c m0 B j : ℤ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  cases j with
  | zero => rw [levelScale_zero₂, levelExponent_zero₂]; simp; linarith
  | succ j =>
    rw [levelScale_succ₂]
    have : 0 < m0 * (p : ℝ) ^ (-(levelExponent₃ M G lv c m0 B (j + 1) : ℤ)) := by positivity
    exact (min_le_right _ _).trans_lt (by linarith)

variable (hD : T0.ThickLeafPointLemma p) (hL : M.L1) (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c)
  (h0 : ∃ l, lv l = 0) (hm : 0 < m0)
include hD hL hw hli h0 hm

theorem levelExponent_succ_spec₂ (j : ℕ) :
    B * (p : ℝ) ^ (-(levelExponent₃ M G lv c m0 B (j + 1) : ℤ)) ≤ levelScale₂ M G lv c m0 B j ∧ ∀ k, k ≤ j → ∀ x,
      (M.ln G (pt lv c (levelExponent₃ M G lv c m0 B) (j + 1))).mul (levelScale₂ M G lv c m0 B k) x =
        (M.ln G (pt lv c (levelExponent₃ M G lv c m0 B) j)).mul (levelScale₂ M G lv c m0 B k) x := by
  have hex := exists_isAdmissibleNextExponent₂ M G lv c B hD hL hw hli h0 (exponentScaleRecursion M G lv c m0 B j).1 (exponentScaleRecursion M G lv c m0 B j).2 j
    (fun k hk => by rw [(exponentScaleRecursion_apply_of_le M G lv c m0 B hk).2]; exact levelScale_pos₂ M G lv c m0 B hm k)
  have hs : isAdmissibleNextExponent₂ M G lv c B (exponentScaleRecursion M G lv c m0 B j).1 (exponentScaleRecursion M G lv c m0 B j).2 j (levelExponent₃ M G lv c m0 B (j + 1)) := by
    rw [levelExponent_succ₂]; exact Classical.epsilon_spec hex
  obtain ⟨h1, h2⟩ := hs
  refine ⟨by rwa [(exponentScaleRecursion_apply_of_le M G lv c m0 B (le_refl j)).2] at h1, fun k hk x => ?_⟩
  have h3 := h2 k hk x
  rw [(exponentScaleRecursion_apply_of_le M G lv c m0 B hk).2] at h3
  have e1 : pt lv c (Function.update (exponentScaleRecursion M G lv c m0 B j).1 (j + 1) (levelExponent₃ M G lv c m0 B (j + 1))) (j + 1) =
      pt lv c (levelExponent₃ M G lv c m0 B) (j + 1) := by
    refine pt_congr_exponents lv c fun t ht => ?_
    by_cases htj : t = j + 1
    · subst htj; rw [Function.update_self]
    · rw [Function.update_of_ne htj, (exponentScaleRecursion_apply_of_le M G lv c m0 B (by omega : t ≤ j)).1]
  have e2 : pt lv c (exponentScaleRecursion M G lv c m0 B j).1 j = pt lv c (levelExponent₃ M G lv c m0 B) j :=
    pt_congr_exponents lv c fun t ht => (exponentScaleRecursion_apply_of_le M G lv c m0 B ht).1
  rw [e1, e2] at h3
  exact h3

theorem mul_zpow_levelExponent_le_levelScale₂ (j k : ℕ) (hkj : k < j) :
    B * (p : ℝ) ^ (-(levelExponent₃ M G lv c m0 B j : ℤ)) ≤ levelScale₂ M G lv c m0 B k := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact (levelExponent_succ_spec₂ M G lv c m0 B hD hL hw hli h0 hm j).1.trans (levelScale_le_of_le M G lv c m0 B (by omega))

theorem line_mul_levelScale_eq_of_le (k j : ℕ) (hkj : k ≤ j) (x : G.CC) :
    (M.ln G (pt lv c (levelExponent₃ M G lv c m0 B) j)).mul (levelScale₂ M G lv c m0 B k) x =
      (M.ln G (pt lv c (levelExponent₃ M G lv c m0 B) k)).mul (levelScale₂ M G lv c m0 B k) x := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih => rw [(levelExponent_succ_spec₂ M G lv c m0 B hD hL hw hli h0 hm j).2 k hkj x, ih]

end
end AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
