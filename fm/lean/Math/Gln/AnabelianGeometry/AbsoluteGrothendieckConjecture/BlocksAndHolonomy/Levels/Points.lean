import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Levels.Basic

namespace AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g h : ℕ}

def formsOfLevel₂ (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (j : ℕ) : Fin g → Fin h → ℂ_[p] :=
  fun l => if lv l = j then c l else 0

theorem pt_eq_natCast_smul (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (n : ℕ → ℕ) (k : ℕ) :
    pt lv c n k = fun l => (((if lv l ≤ k then p ^ n (lv l) else 0 : ℕ)) : ℂ_[p]) • c l := by
  funext l
  unfold pt
  split_ifs <;> simp

theorem pt_congr_exponents (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) {n n' : ℕ → ℕ} {k : ℕ}
    (hn : ∀ t, t ≤ k → n t = n' t) : pt lv c n k = pt lv c n' k := by
  funext l
  unfold pt
  split_ifs with h1
  · rw [hn _ h1]
  · rfl

theorem pt_add_pow_smul_formsOfLevel (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (n : ℕ → ℕ) (j N : ℕ) :
    pt lv c n j + (p : ℂ_[p]) ^ N • formsOfLevel₂ lv c (j + 1) = pt lv c (Function.update n (j + 1) N) (j + 1) := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, pt, formsOfLevel₂]
  by_cases h1 : lv l ≤ j
  · have h2 : lv l ≠ j + 1 := by omega
    rw [if_pos h1, if_neg h2, if_pos (by omega), Function.update_of_ne h2, smul_zero, add_zero]
  · by_cases h2 : lv l = j + 1
    · rw [if_neg h1, if_pos h2, if_pos (by omega), h2, Function.update_self, zero_add]
    · rw [if_neg h1, if_neg h2, if_neg (by omega), smul_zero, add_zero]

variable (M : Dat p) {lv : Fin g → ℕ} {c : Fin g → Fin M.h → ℂ_[p]}

theorem isPt_pt_of_linearIndependent (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c) (h0 : ∃ l, lv l = 0)
    (n : ℕ → ℕ) (k : ℕ) : M.IsPt (pt lv c n k) Fin.elim0 Fin.elim0 := by
  refine isPt_of_natCast_smul M hw hli _ (fun l => ⟨_, congrFun (pt_eq_natCast_smul lv c n k) l⟩) ?_
  obtain ⟨l0, hl0⟩ := h0
  intro h
  have h1 := congrFun h l0
  simp only [pt, hl0, Nat.zero_le, if_true, Pi.zero_apply] at h1
  exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (hli.ne_zero l0) h1

theorem isPt_pt_add_pow_smul_formsOfLevel (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c) (h0 : ∃ l, lv l = 0)
    (n : ℕ → ℕ) (j N : ℕ) : M.IsPt (pt lv c n j + (p : ℂ_[p]) ^ N • formsOfLevel₂ lv c (j + 1)) Fin.elim0 Fin.elim0 := by
  rw [pt_add_pow_smul_formsOfLevel]
  exact isPt_pt_of_linearIndependent M hw hli h0 _ _

end
end AbsoluteGrothendieck.HolonomyTower.HolonomyLevels₂
