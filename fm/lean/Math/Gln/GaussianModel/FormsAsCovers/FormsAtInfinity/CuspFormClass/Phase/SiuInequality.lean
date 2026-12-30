import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.ReesSiuInequality
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.ToricScaling

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
variable {d j j' : ℕ} {P : Type} [Meets d P] {Q H K : P → ℝ} {x x' y : Graph.Cycle P} {α β : ℝ}

theorem Hodge.reverse' (h : Hodge P) (n : Nef x) (q : IsConvex Q) (a : IsConvex H) (b : IsConvex K) (pK : 0 < dot x Q K) :
    dot x Q Q * dot x H K ≤ 2 * dot x Q H * dot x Q K := by
  obtain z | pH := (dot_nonneg n q a).eq_or_lt'; swap
  · exact h.reverse n q a b pH pK
  rw [z, mul_zero, zero_mul]
  by_contra! pos
  obtain ⟨t, e⟩ : ∃ t, t * (dot x Q Q * dot x H K) = dot x Q K ^ 2 := ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  have l := h.index n q (u := t • H + K) ((a.isDivisor.const_mul _).add b.isDivisor)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm K H, z] at l
  linarith [mul_nonneg (dot_nonneg n q q) (mul_nonneg (sq_nonneg t) (dot_nonneg n a a)), mul_nonneg (dot_nonneg n q q) (dot_nonneg n b b), pow_pos pK 2]

theorem continuous_deg (u : Fin j → Graph.Cycle P) (v w : Graph.Cycle P) : Continuous fun ε : ℝ => deg (w * ∏ i, (u i + ε • v)) := by
  induction j generalizing w with
  | zero => simp [continuous_const]
  | succ j ih =>
    refine ((ih (u ·.succ) (w * u 0)).add (continuous_id.mul (ih (u ·.succ) (w * v)))).congr fun ε => ?_
    simp [Fin.prod_univ_succ, add_mul, mul_add, mul_assoc]

theorem Hodge.siu_theorem (h : Hodge P) (q : IsConvex Q) (big : 0 < deg (cl Q ^ (d + 1))) (a : IsConvex H) (n : Nef y) :
    deg (cl Q ^ (d + 1)) * deg (cl H * y) ≤ 2 ^ d * deg (cl H * cl Q ^ d) * deg (cl Q * y) := by
  obtain e | ⟨K, k, rfl⟩ := n.cases
  · simp [e]
  have key {ε : ℝ} (pε : 0 < ε) (j : ℕ) : ∀ l, j + l = d → ∀ K : Fin j → P → ℝ, (∀ i, IsConvex (K i)) → ∀ y, y = (∏ i, (cl (K i) + ε • cl Q)) * cl Q ^ l →
      0 < deg (cl Q * y) ∧ deg (cl Q ^ (d + 1)) * deg (cl H * y) ≤ 2 ^ j * deg (cl H * cl Q ^ d) * deg (cl Q * y) := by
    induction j with
    | zero =>
      rintro l e K - _ rfl
      obtain rfl : l = d := by omega
      simpa [pow_succ', mul_comm (deg (cl H * _))] using big
    | succ j ih =>
      rintro l e K k _ rfl
      have c (i) : IsConvex (K i + ε • Q) := (k i).add (q.const_mul pε.le)
      obtain ⟨x, hx⟩ : ∃ x, (∏ i : Fin j, (cl (K i.succ) + ε • cl Q)) * cl Q ^ l = x := ⟨_, rfl⟩
      have n : Nef x := by simpa only [map_add, map_smul, hx] using (Made.prod (s := .univ) fun i : Fin j => c i.succ).mul (.pow q l)
      obtain ⟨pos : 0 < dot x Q Q, le : _ * dot x H Q ≤ _ * dot x Q Q⟩ := ih (l + 1) (by omega) (K ·.succ) (k ·.succ) (cl Q * x) (by rw [← hx]; ring)
      have pK : 0 < dot x Q (K 0 + ε • Q) := by rw [map_add, map_smul]; exact add_pos_of_nonneg_of_pos (dot_nonneg n q (k 0)) (mul_pos pε pos)
      rw [Fin.prod_univ_succ, mul_assoc (_ + _), hx, ← map_smul, ← map_add]
      refine ⟨pK, le_of_mul_le_mul_left ?_ pos⟩
      rw [dot_comm] at le
      simp only [← dot_apply, pow_succ (2 : ℝ)]
      linarith [mul_le_mul_of_nonneg_left (h.reverse' n q a (c 0) pK) big.le, mul_le_mul_of_nonneg_left le pK.le]
  have lim (c : ℝ) (w) := (((continuous_deg (cl <| K ·) (cl Q) w).tendsto 0).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).const_mul c
  simpa using le_of_tendsto_of_tendsto (lim _ _) (lim _ _) (eventually_nhdsWithin_of_forall fun ε pε => (key pε d 0 rfl K k _ (by rw [pow_zero, mul_one])).2)

theorem _root_.FormsAsCovers.Graph.Made.deg_nonneg' (n : Nef x) : 0 ≤ deg x := by
  cases n with
  | one => simpa using (Meets.graded (P := P) ![] (by simp)).ge
  | @cons H x c n =>
    obtain ⟨C, l⟩ := exists_bound_one n
    refine neg_nonpos.1 (le_zero_of_small (C := C) fun ε pε _ => ?_)
    obtain ⟨K, k, near⟩ := Meets.dense c ε pε
    obtain ⟨s, ⟨u, m⟩, unit, e⟩ := id k
    have a := n.nonneg (k.convex.isDivisor.sub (.of_unit (unit u m))) fun p => sub_nonneg.2 ((s.le_sup' (· p) m).trans_eq (e p).symm)
    have b := neg_le_of_abs_le (l pε (c.isDivisor.sub k.convex.isDivisor) near)
    simp only [cl_sub, cl_unit (unit u m), sub_zero, sub_mul, map_sub] at a b
    linarith

structure BoundedAgainstNefCost (Q : P → ℝ) (x : Graph.Cycle P) (j : ℕ) (α : ℝ) : Prop where
  nef : Nef x
  nonneg : 0 ≤ α
  le {y : Graph.Cycle P} : Nef y → deg (x * y) ≤ α * deg (cl Q ^ j * y)

theorem Hodge.exists_boundedAgainstNefCost (h : Hodge P) (q : IsConvex Q) (big : 0 < deg (cl Q ^ (d + 1))) :
    ∃ C, ∀ {H α}, IsConvex H → deg (cl H * cl Q ^ d) ≤ α → BoundedAgainstNefCost Q (cl H) 1 (C * α) := by
  refine ⟨2 ^ d / deg (cl Q ^ (d + 1)), fun {H α} a l => ⟨by simpa using Made.pow a 1, ?_, fun {y} n => ?_⟩⟩
  · exact mul_nonneg (by positivity) ((((Made.pow q d).cons a).deg_nonneg').trans l)
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' big, pow_one, ← mul_assoc]
  have := (n.cons q).deg_nonneg'
  grw [h.siu_theorem q big a n, l]

namespace BoundedAgainstNefCost

protected theorem mul (q : IsConvex Q) (a : BoundedAgainstNefCost Q x j α) (b : BoundedAgainstNefCost Q x' j' β) : BoundedAgainstNefCost Q (x * x') (j + j') (α * β) := by
  refine ⟨a.nef.mul b.nef, mul_nonneg a.nonneg b.nonneg, fun n => ?_⟩
  have := a.nonneg
  grw [mul_assoc, a.le (b.nef.mul n), mul_left_comm _ x', b.le ((Made.pow q j).mul n)]
  apply le_of_eq; ring_nf

protected theorem pow (q : IsConvex Q) (a : BoundedAgainstNefCost Q x 1 α) : ∀ j, BoundedAgainstNefCost Q (x ^ j) j (α ^ j)
  | 0 => ⟨by simpa using Made.one, by simp, by simp⟩
  | j + 1 => by simpa only [pow_succ] using (a.pow q j).mul q a

protected theorem trans (a : BoundedAgainstNefCost H x 1 α) (b : BoundedAgainstNefCost Q (cl H) 1 β) : BoundedAgainstNefCost Q x 1 (α * β) :=
  ⟨a.nef, mul_nonneg a.nonneg b.nonneg, fun n => by have := a.nonneg; grw [a.le n, pow_one, b.le n, mul_assoc]⟩

theorem deg_le (a : BoundedAgainstNefCost Q x j α) (e : j = d + 1) : deg x ≤ α * deg (cl Q ^ (d + 1)) := by simpa [e] using a.le .one

end BoundedAgainstNefCost
end FormsAsCovers.Infinity.Phase
