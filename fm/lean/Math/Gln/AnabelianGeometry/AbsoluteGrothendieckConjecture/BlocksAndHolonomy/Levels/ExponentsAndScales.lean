import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Levels.Points

namespace AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
variable (M : Dat p) (G : GaussField₂ p g) (lv : Fin g → ℕ) (c : Fin g → Fin M.h → ℂ_[p]) (m0 B : ℝ)

def isAdmissibleNextExponent₂ (n : ℕ → ℕ) (μ : ℕ → ℝ) (j N : ℕ) : Prop :=
  B * (p : ℝ) ^ (-(N : ℤ)) ≤ μ j ∧ ∀ k, k ≤ j → ∀ x,
    (M.ln G (pt lv c (Function.update n (j + 1) N) (j + 1))).mul (μ k) x = (M.ln G (pt lv c n j)).mul (μ k) x

theorem exists_isAdmissibleNextExponent₂ (hD : T0.ThickLeafPointLemma p) (hL : M.L1) (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c)
    (h0 : ∃ l, lv l = 0) (n : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) (hμ : ∀ k, k ≤ j → 0 < μ k) :
    ∃ N, isAdmissibleNextExponent₂ M G lv c B n μ j N := by
  have hD' : ∀ k ∈ Finset.range (j + 1), ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ x,
      (M.ln G (pt lv c n j + (p : ℂ_[p]) ^ N • formsOfLevel₂ lv c (j + 1))).mul (μ k) x = (M.ln G (pt lv c n j)).mul (μ k) x :=
    fun k hk => hD M g G (pt lv c n j) (formsOfLevel₂ lv c (j + 1)) (μ k) hL (isPt_pt_of_linearIndependent M hw hli h0 n j)
      (fun N => isPt_pt_add_pow_smul_formsOfLevel M hw hli h0 n j N) (hμ k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  choose! f hf using hD'
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨NB, hNB⟩ := pow_unbounded_of_one_lt (B / μ j) hp1
  refine ⟨max NB ((Finset.range (j + 1)).sup f), ?_, fun k hk x => ?_⟩
  · have hμj := hμ j le_rfl
    have h1 : (p : ℝ) ^ NB ≤ (p : ℝ) ^ (max NB ((Finset.range (j + 1)).sup f)) :=
      pow_le_pow_right₀ hp1.le (le_max_left _ _)
    have h2 := (div_lt_iff₀ hμj).1 hNB
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← pt_add_pow_smul_formsOfLevel]
    exact hf k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)) _
      ((Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).trans (le_max_right _ _)) x

def exponentScaleStep₂ (q : (ℕ → ℕ) × (ℕ → ℝ)) (j : ℕ) : (ℕ → ℕ) × (ℕ → ℝ) :=
  (Function.update q.1 (j + 1) (Classical.epsilon (isAdmissibleNextExponent₂ M G lv c B q.1 q.2 j)),
    Function.update q.2 (j + 1)
      (min (q.2 j) (m0 * (p : ℝ) ^ (-((Classical.epsilon (isAdmissibleNextExponent₂ M G lv c B q.1 q.2 j) : ℕ) : ℤ)) / 2)))

def exponentScaleRecursion : ℕ → (ℕ → ℕ) × (ℕ → ℝ)
  | 0 => (fun _ => 0, fun _ => m0 / 2)
  | j + 1 => exponentScaleStep₂ M G lv c m0 B (exponentScaleRecursion j) j

def levelExponent₃ (k : ℕ) : ℕ := (exponentScaleRecursion M G lv c m0 B k).1 k
def levelScale₂ (k : ℕ) : ℝ := (exponentScaleRecursion M G lv c m0 B k).2 k

theorem exponentScaleRecursion_apply_of_le {k j : ℕ} (hkj : k ≤ j) :
    (exponentScaleRecursion M G lv c m0 B j).1 k = levelExponent₃ M G lv c m0 B k ∧ (exponentScaleRecursion M G lv c m0 B j).2 k = levelScale₂ M G lv c m0 B k := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ j hkj ih =>
    have hne : k ≠ j + 1 := by omega
    show (Function.update _ (j + 1) _ k) = _ ∧ (Function.update _ (j + 1) _ k) = _
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact ih

theorem levelExponent_zero₂ : levelExponent₃ M G lv c m0 B 0 = 0 := rfl
theorem levelScale_zero₂ : levelScale₂ M G lv c m0 B 0 = m0 / 2 := rfl

theorem levelExponent_succ₂ (j : ℕ) : levelExponent₃ M G lv c m0 B (j + 1) =
    Classical.epsilon (isAdmissibleNextExponent₂ M G lv c B (exponentScaleRecursion M G lv c m0 B j).1 (exponentScaleRecursion M G lv c m0 B j).2 j) := by
  show Function.update _ (j + 1) _ (j + 1) = _
  rw [Function.update_self]

theorem levelScale_succ₂ (j : ℕ) : levelScale₂ M G lv c m0 B (j + 1) =
    min (levelScale₂ M G lv c m0 B j) (m0 * (p : ℝ) ^ (-(levelExponent₃ M G lv c m0 B (j + 1) : ℤ)) / 2) := by
  rw [levelExponent_succ₂, ← (exponentScaleRecursion_apply_of_le M G lv c m0 B (le_refl j)).2]
  show Function.update _ (j + 1) _ (j + 1) = _
  rw [Function.update_self]

theorem levelScale_pos₂ (hm : 0 < m0) (j : ℕ) : 0 < levelScale₂ M G lv c m0 B j := by
  induction j with
  | zero => rw [levelScale_zero₂]; linarith
  | succ j ih =>
    rw [levelScale_succ₂]
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    exact lt_min ih (by positivity)

theorem levelScale_succ_le₂ (j : ℕ) : levelScale₂ M G lv c m0 B (j + 1) ≤ levelScale₂ M G lv c m0 B j := by
  rw [levelScale_succ₂]; exact min_le_left _ _

end
end AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
