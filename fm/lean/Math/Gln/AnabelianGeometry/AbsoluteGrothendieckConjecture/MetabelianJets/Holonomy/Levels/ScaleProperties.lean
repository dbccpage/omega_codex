import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.ExponentsAndScales

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
variable (M : Dat p) (G : GaussField₂ p g) (lv : Fin g → ℕ) (c : Fin g → Fin M.h → ℂ_[p]) (m0 B : ℝ)

theorem levelScale_antitone {j k : ℕ} (h : j ≤ k) : levelScale M G lv c m0 B k ≤ levelScale M G lv c m0 B j :=
  antitone_nat_of_succ_le (levelScale_succ_le M G lv c m0 B) h

theorem levelScale_lt_mul_zpow (hm : 0 < m0) (j : ℕ) :
    levelScale M G lv c m0 B j < m0 * (p : ℝ) ^ (-(levelExponent₂ M G lv c m0 B j : ℤ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  cases j with
  | zero => rw [levelScale_zero, levelExponent_zero]; simp; linarith
  | succ j =>
    rw [levelScale_succ]
    have : 0 < m0 * (p : ℝ) ^ (-(levelExponent₂ M G lv c m0 B (j + 1) : ℤ)) := by positivity
    exact (min_le_right _ _).trans_lt (by linarith)

variable (hD : T0.ThickLeafPointLemma p) (hL : M.L1) (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c)
  (h0 : ∃ l, lv l = 0) (hm : 0 < m0)
include hD hL hw hli h0 hm

theorem levelExponent_succ_spec (j : ℕ) :
    B * (p : ℝ) ^ (-(levelExponent₂ M G lv c m0 B (j + 1) : ℤ)) ≤ levelScale M G lv c m0 B j ∧ ∀ k, k ≤ j → ∀ x,
      (M.ln G (pt lv c (levelExponent₂ M G lv c m0 B) (j + 1))).mul (levelScale M G lv c m0 B k) x =
        (M.ln G (pt lv c (levelExponent₂ M G lv c m0 B) j)).mul (levelScale M G lv c m0 B k) x := by
  have hex := exists_isAdmissibleNextExponent M G lv c B hD hL hw hli h0 (exponentScaleRec M G lv c m0 B j).1 (exponentScaleRec M G lv c m0 B j).2 j
    (fun k hk => by rw [(exponentScaleRec_apply_of_le M G lv c m0 B hk).2]; exact levelScale_pos M G lv c m0 B hm k)
  have hs : isAdmissibleNextExponent M G lv c B (exponentScaleRec M G lv c m0 B j).1 (exponentScaleRec M G lv c m0 B j).2 j (levelExponent₂ M G lv c m0 B (j + 1)) := by
    rw [levelExponent_succ]; exact Classical.epsilon_spec hex
  obtain ⟨h1, h2⟩ := hs
  refine ⟨by rwa [(exponentScaleRec_apply_of_le M G lv c m0 B (le_refl j)).2] at h1, fun k hk x => ?_⟩
  have h3 := h2 k hk x
  rw [(exponentScaleRec_apply_of_le M G lv c m0 B hk).2] at h3
  have e1 : pt lv c (Function.update (exponentScaleRec M G lv c m0 B j).1 (j + 1) (levelExponent₂ M G lv c m0 B (j + 1))) (j + 1) =
      pt lv c (levelExponent₂ M G lv c m0 B) (j + 1) := by
    refine levelPoint_congr lv c fun t ht => ?_
    by_cases htj : t = j + 1
    · subst htj; rw [Function.update_self]
    · rw [Function.update_of_ne htj, (exponentScaleRec_apply_of_le M G lv c m0 B (by omega : t ≤ j)).1]
  have e2 : pt lv c (exponentScaleRec M G lv c m0 B j).1 j = pt lv c (levelExponent₂ M G lv c m0 B) j :=
    levelPoint_congr lv c fun t ht => (exponentScaleRec_apply_of_le M G lv c m0 B ht).1
  rw [e1, e2] at h3
  exact h3

theorem mul_zpow_levelExponent_le_levelScale (j k : ℕ) (hkj : k < j) :
    B * (p : ℝ) ^ (-(levelExponent₂ M G lv c m0 B j : ℤ)) ≤ levelScale M G lv c m0 B k := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact (levelExponent_succ_spec M G lv c m0 B hD hL hw hli h0 hm j).1.trans (levelScale_antitone M G lv c m0 B (by omega))

theorem multiplicity_levelPoint_eq_of_le (k j : ℕ) (hkj : k ≤ j) (x : G.CC) :
    (M.ln G (pt lv c (levelExponent₂ M G lv c m0 B) j)).mul (levelScale M G lv c m0 B k) x =
      (M.ln G (pt lv c (levelExponent₂ M G lv c m0 B) k)).mul (levelScale M G lv c m0 B k) x := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih => rw [(levelExponent_succ_spec M G lv c m0 B hD hL hw hli h0 hm j).2 k hkj x, ih]

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
