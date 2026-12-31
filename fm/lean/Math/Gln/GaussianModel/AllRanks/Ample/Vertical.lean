import Gln.GaussianModel.AllRanks.Ample.TimeFunctions
namespace Grand.Ample.Inner.Regime
open Limit Real
variable {ι X : Type} [Divisors X]

abbrev Vertical (S : Regime ι X) (z : X → ℝ) := Ord S.R fun i x => z x + S.ε i * majorant x

namespace Fibre
variable {S : Regime ι X} {z : X → ℝ} {u : ι → X → ℝ} {a b : ι → ℝ}
theorem vertical_of_le (F : S.Fibre z) (ha : Bounded S.R a) (hb : Bounded S.R b) (h : ∀ i x, |u i x| ≤ a i * z x + b i * (S.ε i * majorant x)) :
    S.Vertical z u :=
  .of_le (fun i x => add_nonneg (F.nonneg x) (S.εh_nonneg i x)) (ha.max hb) fun i x => (h i x).trans <| by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (F.nonneg x)) (mul_le_mul_of_nonneg_right (le_max_right ..) (S.εh_nonneg i x))

theorem vertical (F : S.Fibre z) : S.Vertical z fun _ => z := F.vertical_of_le (.const 1) (.const 0) fun _ x => by simp [abs_of_nonneg (F.nonneg x)]

theorem thin (F : S.Fibre z) (h : S.Vertical z u) : S.Thin u := h.trans (F.mem.2.add (thin_of_small (.refl S.εh_nonneg)))

theorem log_div (F : S.Fibre z) (hb : Bounded S.R b) (l : ∀ i, 1 ≤ b i) : Bounded S.R fun i => Real.log (b i / S.ε i) :=
  ((hb.log l).sub F.log).congr fun i => (Real.log_div (by linarith [l i]) (S.ε_pos i).ne').symm

theorem exists_modulus (F : S.Fibre z) (hb : Bounded S.R b) (l : ∀ i, 1 ≤ b i) (k : ℕ) :
    ∃ d : ι → ℕ, (Bounded S.R fun i => Real.log (d i)) ∧ ∀ i, d i ≠ 0 ∧ b i ≤ d i ∧ b i / d i ≤ S.ε i ^ k := by
  have p (i) := pow_pos (S.ε_pos i) k
  have h (i) : b i ≤ b i / S.ε i ^ k := le_div_self (by linarith [l i]) (p i) (pow_le_one₀ (S.ε_pos i).le (S.ε_le i))
  have h' (i) := (h i).trans (Nat.le_ceil _)
  refine ⟨fun i => ⌈b i / S.ε i ^ k⌉₊, (((Bounded.const (Real.log 2)).add ((hb.log l).sub ((Bounded.const (k : ℝ)).mul F.log)))).of_nonneg
    (fun _ => log_natCast_nonneg _) fun i => ?_, fun i => ⟨(Nat.ceil_pos.2 (by linarith [l i, h i])).ne', h' i,
      (div_le_comm₀ (by linarith [l i, h' i]) (p i)).2 (Nat.le_ceil _)⟩⟩
  rw [← log_pow, ← Real.log_div (by linarith [l i]) (p i).ne', ← log_mul two_ne_zero (by linarith [l i, h i])]
  exact log_le_log (by linarith [l i, h' i]) (Nat.ceil_le_two_mul (by linarith [l i, h i]))

theorem exists_shallow (F : S.Fibre z) : ∃ A : Alg S.R S.ε fun i => {x | S.ε i * majorant x ≤ z x},
    ∀ {u}, S.Vertical z u → (S.Mem u ↔ A.Mem fun i x => u i x / z x) := by
  have pos {i x} (h : S.ε i * majorant x ≤ z x) : 0 < z x := (mul_pos (S.ε_pos i) (majorant_pos x)).trans_le h
  have K {u} (h : S.Vertical z u) : S.Mem u ↔ S.Mem fun i x => if S.ε i * majorant x ≤ z x then u i x else 0 := by
    have s : S.Small fun i x => u i x - if S.ε i * majorant x ≤ z x then u i x else 0 := AuxOrderCondition.poly h (fun M => 2 * M) fun i M _ h M' _ x => by
      have := S.εh_nonneg i x
      beta_reduce; split_ifs <;> simp <;> nlinarith [h x]
    exact ⟨fun h => h.close (s.neg.congr (by simp)), fun h => h.close s⟩
  rw [show (fun i => {x | S.ε i * majorant x ≤ z x}) = fun i => {x | (if S.ε i * majorant x ≤ z x then z x else 0) ≠ 0} by
    ext i x; simpa using fun h => (pos (i := i) (x := x) h).ne']
  refine ⟨((K F.vertical).1 F.mem).labels fun i x => by have := F.nonneg x; positivity, fun {u} h => (K h).trans (.trans ?_ (and_iff_right ?_).symm)⟩
  · refine iff_of_eq (congrArg S.Mem (funext₂ fun i x => ?_))
    beta_reduce; split_ifs with k
    exacts [(mul_div_cancel₀ _ (pos k).ne').symm, by simp]
  refine AuxOrderCondition.poly h (fun M => 2 * M) fun i M _ h M' _ x m => ?_
  have k := (ite_ne_right_iff.1 m).1
  rw [abs_div, abs_of_pos (pos k), div_le_iff₀ (pos k)]; nlinarith [h x, pos k]
end Fibre
end Grand.Ample.Inner.Regime
