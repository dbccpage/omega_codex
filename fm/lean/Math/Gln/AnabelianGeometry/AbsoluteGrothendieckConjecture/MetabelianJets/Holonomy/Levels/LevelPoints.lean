import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.Basic

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g h : ℕ}

def formsOfLevel (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (j : ℕ) : Fin g → Fin h → ℂ_[p] :=
  fun l => if lv l = j then c l else 0

theorem levelPoint_eq_natCast_smul (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (n : ℕ → ℕ) (k : ℕ) :
    pt lv c n k = fun l => (((if lv l ≤ k then p ^ n (lv l) else 0 : ℕ)) : ℂ_[p]) • c l := by
  funext l
  unfold pt
  split_ifs <;> simp

theorem levelPoint_congr (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) {n n' : ℕ → ℕ} {k : ℕ}
    (hn : ∀ t, t ≤ k → n t = n' t) : pt lv c n k = pt lv c n' k := by
  funext l
  unfold pt
  split_ifs with h1
  · rw [hn _ h1]
  · rfl

theorem levelPoint_add_formsOfLevel (lv : Fin g → ℕ) (c : Fin g → Fin h → ℂ_[p]) (n : ℕ → ℕ) (j N : ℕ) :
    pt lv c n j + (p : ℂ_[p]) ^ N • formsOfLevel lv c (j + 1) = pt lv c (Function.update n (j + 1) N) (j + 1) := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, pt, formsOfLevel]
  by_cases h1 : lv l ≤ j
  · have h2 : lv l ≠ j + 1 := by omega
    rw [if_pos h1, if_neg h2, if_pos (by omega), Function.update_of_ne h2, smul_zero, add_zero]
  · by_cases h2 : lv l = j + 1
    · rw [if_neg h1, if_pos h2, if_pos (by omega), h2, Function.update_self, zero_add]
    · rw [if_neg h1, if_neg h2, if_neg (by omega), smul_zero, add_zero]

variable (M : Dat p) {lv : Fin g → ℕ} {c : Fin g → Fin M.h → ℂ_[p]}

theorem isPt_levelPoint (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c) (h0 : ∃ l, lv l = 0)
    (n : ℕ → ℕ) (k : ℕ) : M.IsPt (pt lv c n k) Fin.elim0 Fin.elim0 := by
  refine isPt_of_natCast_smul_of_linearIndependent M hw hli _ (fun l => ⟨_, congrFun (levelPoint_eq_natCast_smul lv c n k) l⟩) ?_
  obtain ⟨l0, hl0⟩ := h0
  intro h
  have h1 := congrFun h l0
  simp only [pt, hl0, Nat.zero_le, if_true, Pi.zero_apply] at h1
  exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (hli.ne_zero l0) h1

theorem isPt_levelPoint_add_formsOfLevel (hw : ∀ l, WtF p M.act 1 (c l)) (hli : LinearIndependent ℂ_[p] c) (h0 : ∃ l, lv l = 0)
    (n : ℕ → ℕ) (j N : ℕ) : M.IsPt (pt lv c n j + (p : ℂ_[p]) ^ N • formsOfLevel lv c (j + 1)) Fin.elim0 Fin.elim0 := by
  rw [levelPoint_add_formsOfLevel]
  exact isPt_levelPoint M hw hli h0 _ _

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
