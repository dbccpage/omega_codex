import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.CoverLaws.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FiniteCoverTheory.DivisibilityMarkings.Gate
open Shtuka₂ FiniteCoverTheory.Flags
variable (S : System) {Ω Ω' A : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite A] [AddCommGroup A]

@[simp] theorem gate_zero_eq_refl : gate (0 : Ω → A) = .refl _ := by ext <;> simp

theorem move_gate_comp (f g : Ω → A) (y) : S.move (gate g) (S.move (gate f) y) = S.move (gate fun x => f x + g x) y := by
  rw [S.move_move]; congr 1; ext <;> simp [add_assoc]

theorem move_gate_comm (f g : Ω → A) (y) : S.move (gate g) (S.move (gate f) y) = S.move (gate f) (S.move (gate g) y) := by
  simp only [move_gate_comp, add_comm]

theorem move_gate_oplus_move (e : Ω ≃ Ω') (f : Ω' → A) (y l) :
    S.move (gate f) (S.oplus (S.move e y) l) = S.move (e.prodCongr (.refl A)) (S.move (gate fun x => f (e x)) (S.oplus y l)) := by
  conv_lhs => rw [← S.move_refl l, ← S.move_oplus]
  rw [S.move_move, S.move_move]; congr 1; ext <;> rfl

theorem move_gate_snd_oplus (h : S.Exact) (f : Ω' → A) (x : S.Flag Ω) (y l) : S.move (gate fun x : Ω × Ω' => f x.2) (S.oplus (S.oplus x y) l) =
    S.move (Equiv.prodAssoc ..).symm (S.oplus x (S.move (gate f) (S.oplus y l))) := by
  conv_rhs => rw [← S.move_refl x, ← S.move_oplus]
  rw [← S.oplus_assoc_symm _ _ h, S.move_move, S.move_move]; rfl

def middle (Ω' Ω A : Type) : Ω' × Ω × A ≃ (Ω × Ω') × A :=
  (Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).prodCongr (.refl A))

theorem move_gate_fst_oplus (h : S.Exact) (f : Ω → A) (x) (y : S.Flag Ω') (l) : S.move (gate fun x : Ω × Ω' => f x.1) (S.oplus (S.oplus x y) l) =
    S.move (middle ..) (S.oplus y (S.move (gate f) (S.oplus x l))) := by
  rw [← S.oplus_comm y x, move_gate_oplus_move, middle, ← S.move_move, ← move_gate_snd_oplus S h]; rfl

theorem move_gate_fixes_oplus_whole (f : Ω × Ω' → A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Function.IsFixedPt (S.move (gate f)) (S.oplus (S.oplus (S.whole Ω a) (S.whole Ω' b)) 0) := by
  have h := (isChart_bot (Ω := Ω)).sum (isChart_bot (Ω := Ω'))
  have k := h.sum (isChart_bot (Ω := A))
  rw [Function.IsFixedPt, ← S.whole_zero]
  simp only [Spaces.whole]
  rw [S.oplus_chart _ _ isChart_bot isChart_bot, S.oplus_chart _ _ h isChart_bot, S.move_chart _ _ k]
  refine S.chart_congr (k.comap _) k fun t ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ => ?_
  by_cases l : t ≤ 0
  · simp +contextual [Setoid.comap_rel, l, l.trans ha, l.trans hb]
  · simp [Setoid.comap_rel, l]

end FiniteCoverTheory.DivisibilityMarkings.Gate
