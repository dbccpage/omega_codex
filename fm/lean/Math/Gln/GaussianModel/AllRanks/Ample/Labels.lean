import Gln.GaussianModel.AllRanks.Ample.Regular
import Gln.GaussianModel.AllRanks.Ample.QuadraticallyDifferentiable
namespace Grand.Ample.Inner.Regime
open Limit
variable {ι X : Type} [Divisors X] {S : Regime ι X} {E E' f : ι → X → ℝ}

theorem ord_mul_of_bdd (h : Bdd S.R (fun i => {x | E i x ≠ 0}) f) : Ord S.R (fun i x => |E i x|) fun i x => E i x * f i x :=
  AuxOrderCondition.mono h fun i M _ h x => by
    by_cases e : E i x = 0
    · simp [e]
    · grw [abs_mul, h x e, mul_comm]

theorem Mem.mul_convex (hE : S.Mem E) (E0 : ∀ i x, 0 ≤ E i x) {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (hJ : Bounded S.R fun i => (Fintype.card (J i) : ℝ)) {m : ∀ i, J i → X → ℝ} (hm : ∀ s : ∀ i, J i, S.Mem fun i x => E i x * m i (s i) x)
    {b : ι → ℝ} (hb : Bounded S.R b) (b1 : ∀ i, 1 ≤ b i) (bJ : ∀ i, Fintype.card (J i) ≤ b i) (bE : ∀ i x, |E i x| ≤ b i * majorant x)
    (bm : ∀ i j x, E i x ≠ 0 → |m i j x| ≤ b i) (F : ι → X → ℝ) (H : ∀ i x, E i x ≠ 0 → |F i x| ≤ b i ∧ ∃ c : J i → ℝ, (∀ j, |c j| ≤ b i) ∧
      ∀ y, E i y ≠ 0 → |F i y - F i x - ∑ j, c j * (m i j y - m i j x)| ≤ b i * (∑ j, (m i j y - m i j x) ^ 2 + S.ε i)) :
    S.Mem fun i x => E i x * (F i x + b i + b i * ∑ j, m i j x ^ 2) := by
  have Q (i x) (e : E i x ≠ 0) : |F i x + b i + b i * ∑ j, m i j x ^ 2| ≤ 2 * b i + b i ^ 4 := by
    have := b1 i
    grw [abs_add_three, (H i x e).1, abs_mul, abs_sum_le (a := b i ^ 2) (bJ i) (by positivity) fun j => by grw [abs_pow, bm i j x e],
      abs_of_nonneg (by positivity)]
    linarith
  refine Up.mem ?_ ((ord_mul_of_bdd (.of_bounded (b := fun i => 2 * b i + b i ^ 4) (by fun_prop) fun i _ _ l x e => (Q i x e).trans l)).trans hE.2.abs)
  refine .of_subgradient (J := fun i => Option (J i)) (by simpa using hJ.add (.const 1)) (fun i j x => E i x * j.elim 1 (m i · x)) (fun s => ?_)
    (b := fun i => 2 * b i + b i ^ 4 + (1 + b i ^ 2) * (b i + 2 * b i ^ 2)) (by fun_prop) fun i x => ?_
  · refine ((hE.smul (b := fun i => if (s i).isSome then 0 else 1) (.ite (.const _) (.const _))).add
      ((hm fun i => (s i).getD (Classical.arbitrary _)).smul (b := fun i => if (s i).isSome then 1 else 0) (.ite (.const _) (.const _)))).1.congr fun i x => ?_
    cases s i <;> simp
  have := b1 i
  have := S.ε_pos i
  have p (k : ℕ) : 0 ≤ b i ^ k := by positivity
  by_cases e : E i x = 0
  · refine ⟨0, fun _ => by simp; positivity, by simp [e], fun y => ?_⟩
    have := h_nonneg y
    by_cases e : E i y = 0
    · simp [e]; positivity
    have := E0 i y
    have : 0 ≤ F i y + b i := by linarith [(abs_le.1 (H i y e).1).1]
    simp; positivity
  obtain ⟨-, c, hc, H⟩ := H i x e
  have k (j) : |c j + 2 * b i * m i j x| ≤ b i + 2 * b i ^ 2 := by
    grw [abs_add_le, hc, abs_mul, bm i j x e, abs_of_nonneg (by positivity)]; linarith
  have K (y) : ∑ j : Option (J i), j.elim (F i x + b i + b i * ∑ j, m i j x ^ 2 - ∑ j, (c j + 2 * b i * m i j x) * m i j x)
      (fun j => c j + 2 * b i * m i j x) * (E i y * j.elim 1 (m i · y)) =
      E i y * (F i x + b i + b i * ∑ j, m i j y ^ 2 + ∑ j, c j * (m i j y - m i j x) - b i * ∑ j, (m i j y - m i j x) ^ 2) := by
    have : ∑ j, (c j + 2 * b i * m i j x) * (E i y * m i j y) = E i y * (b i * ∑ j, m i j y ^ 2 + ∑ j, c j * (m i j y - m i j x) -
        b i * ∑ j, (m i j y - m i j x) ^ 2 - b i * ∑ j, m i j x ^ 2 + ∑ j, (c j + 2 * b i * m i j x) * m i j x) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Fintype.sum_option, Option.elim, this]; ring
  refine ⟨_, ?_, (K x).ge.trans' (by simp), fun y => (K y).trans_le ?_⟩
  · refine Option.rec ?_ fun j => (k j).trans (by linarith [p 3, p 4])
    grw [Option.elim_none, abs_sub, Q i x e, abs_sum_le (a := (b i + 2 * b i ^ 2) * b i) (bJ i) (by positivity) fun j => by grw [abs_mul, k, bm i j x e]]
    linarith [p 2]
  have := h_nonneg y
  by_cases e : E i y = 0
  · simp [e]; positivity
  grw [← show b i ^ 2 ≤ 2 * b i + b i ^ 4 + (1 + b i ^ 2) * (b i + 2 * b i ^ 2) by linarith [p 2, p 3, p 4]]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 (H y e)).1 (E0 i y),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bE i y)) (show 0 ≤ b i * S.ε i by positivity)]

def Mem.labels (hE : S.Mem E) (E0 : ∀ i x, 0 ≤ E i x) : Alg S.R S.ε fun i => {x | E i x ≠ 0} where
  Mem f := Bdd S.R (fun i => {x | E i x ≠ 0}) f ∧ S.Mem fun i x => E i x * f i x
  ε_nonneg i := (S.ε_pos i).le
  ε_le := S.ε_le
  zero := ⟨.of_forall fun _ _ _ _ _ => by simp; linarith, by simpa using Mem.zero⟩
  add h h' := ⟨h.1.add h'.1, by simpa only [mul_add] using h.2.add h'.2⟩
  bdd := And.left
  mild {J _ _ m F} hJ h H := ⟨H.bdd, by
    obtain ⟨b, hb, b1, k⟩ := ((H.and (.le hJ)).and (S.e_le.and (AuxOrderCondition.uniform (P := fun i j M => ∀ x, E i x ≠ 0 → |m i j x| ≤ M) fun s => (h s).1))).and
      (hE.2.trans S.e_le) |>.out
    have K := hE.mul_convex E0 hJ (fun s => (h s).2) hb b1 (fun i => (k i).1.1.2) (fun i => (k i).2) fun i => (k i).1.2.2
    refine ((K F fun i => (k i).1.1.1).sub (K 0 fun i x _ => ?_)).congr fun i x => by simp; ring
    have := b1 i
    have := S.ε_pos i
    exact ⟨by simp; positivity, 0, fun _ => by simp; positivity, fun _ _ => by simp; positivity⟩⟩

theorem Mem.label_div (hE : S.Mem E) (h : S.Mem E') (l : Ord S.R E E') : (hE.labels l.nonneg).Mem fun i x => E' i x / E i x := by
  refine ⟨AuxOrderCondition.mono l fun i M _ h x _ => ?_, h.congr fun i x => (mul_div_cancel_of_imp' fun e => ?_).symm⟩
  · rw [abs_div, abs_of_nonneg (l.nonneg i x)]; exact div_le_of_le_mul₀ (l.nonneg i x) (by linarith) (h x)
  · obtain ⟨_, -, -, l⟩ := l.out
    simpa [e] using l i x

theorem Mem.mul_label (h : S.Mem E') {hE : S.Mem E} {E0} (l : Ord S.R E E') (hf : (hE.labels E0).Mem f) : S.Mem fun i x => E' i x * f i x := by
  refine ((hE.label_div h l).mul hf).2.congr fun i x => ?_
  obtain ⟨_, -, -, l⟩ := l.out
  rw [← mul_assoc, mul_div_cancel_of_imp' fun e => by simpa [e] using l i x]

theorem Mem.label_of_le (h : S.Mem E') {hE : S.Mem E} {E0} (h0) (l : Ord S.R E E') (hf : (hE.labels E0).Mem f) : (h.labels h0).Mem f := by
  refine ⟨hf.1.mono fun i M _ H x e => H x fun e' => e ?_, h.mul_label l hf⟩
  obtain ⟨_, -, -, l⟩ := l.out
  simpa [e'] using l i x
end Grand.Ample.Inner.Regime
