import Mathlib
import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies
namespace Grand.Ample.Inner
open Limit
variable {ι X : Type} {R b : ι → ℝ} {P Q : ι → ℝ → Prop}

def AuxOrderCondition (R : ι → ℝ) (P : ι → ℝ → Prop) : Prop := ∃ C : ℕ, ∀ i M, big (R i) ^ C ≤ M → P i M

namespace AuxOrderCondition
theorem of_bounded (hb : Bounded R b) (h : ∀ i M, 1 ≤ M → b i ≤ M → P i M) : AuxOrderCondition R P :=
  let ⟨C, hC⟩ := hb.exists_le; ⟨C, fun i M hM => h i M ((one_le_pow₀ (one_le_big _)).trans hM) ((hC i).trans hM)⟩

theorem of_forall (h : ∀ i M, 1 ≤ M → P i M) : AuxOrderCondition R P := of_bounded (.const 0) fun i M a _ => h i M a

theorem le (hb : Bounded R b) : AuxOrderCondition R fun i M => b i ≤ M := of_bounded hb fun _ _ _ h => h

theorem out (h : AuxOrderCondition R P) : ∃ b, Bounded R b ∧ (∀ i, 1 ≤ b i) ∧ ∀ i, P i (b i) :=
  let ⟨C, hC⟩ := h; ⟨_, Bounded.self.big.pow C, fun _ => one_le_pow₀ (one_le_big _), fun i => hC i _ le_rfl⟩

theorem and (h : AuxOrderCondition R P) (h' : AuxOrderCondition R Q) : AuxOrderCondition R fun i M => P i M ∧ Q i M :=
  let ⟨a, ha⟩ := h; let ⟨c, hc⟩ := h'
  ⟨max a c, fun i M H => ⟨ha i M ((big_pow_le _ (le_max_left a c)).trans H), hc i M ((big_pow_le _ (le_max_right a c)).trans H)⟩⟩

theorem mono (h : AuxOrderCondition R P) (H : ∀ i M, 1 ≤ M → P i M → Q i M) : AuxOrderCondition R Q :=
  let ⟨C, hC⟩ := h; ⟨C, fun i M hM => H i M ((one_le_pow₀ (one_le_big _)).trans hM) (hC i M hM)⟩

theorem poly (h : AuxOrderCondition R P) (f : ℝ → ℝ) (H : ∀ i M, 1 ≤ M → P i M → ∀ M', f M ≤ M' → Q i M')
    (hf : ∀ b : ι → ℝ, Bounded R b → Bounded R fun i => f (b i) := by intro b hb; fun_prop) : AuxOrderCondition R Q :=
  let ⟨b, hb, h1, h⟩ := h.out; of_bounded (hf b hb) fun i M _ => H i _ (h1 i) (h i) M

theorem all {α : Type} [Finite α] {P : α → ι → ℝ → Prop} (h : ∀ a, AuxOrderCondition R (P a)) : AuxOrderCondition R fun i M => ∀ a, P a i M := by
  choose C hC using h
  obtain ⟨c, hc⟩ := Finite.exists_le C
  exact ⟨c, fun i M H a => hC a i M ((big_pow_le _ (hc a)).trans H)⟩

theorem uniform {α : ι → Type} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] {P : ∀ i, α i → ℝ → Prop}
    (h : ∀ s : ∀ i, α i, AuxOrderCondition R fun i => P i (s i)) : AuxOrderCondition R fun i M => ∀ a, P i a M := by
  classical
  have H (i) (a : α i) : ∃ C : ℕ, ∀ M, big (R i) ^ C ≤ M → P i a M := by
    obtain ⟨C, hC⟩ := h (Function.update (fun _ => Classical.arbitrary _) i a)
    exact ⟨C, by simpa using hC i⟩
  choose s hs using fun i => Finite.exists_max fun a => Nat.find (H i a)
  obtain ⟨C, hC⟩ := h s
  exact ⟨C, fun i M hM a => Nat.find_spec (H i a) M ((big_pow_le _ ((hs i a).trans (Nat.find_min' _ (hC i)))).trans hM)⟩
end AuxOrderCondition

theorem abs_sum_le {J : Type} [Fintype J] {f : J → ℝ} {M a : ℝ} (hM : Fintype.card J ≤ M) (ha : 0 ≤ a) (h : ∀ j, |f j| ≤ a) :
    |∑ j, f j| ≤ M * a := by
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun j _ => h j, ← hM]; simp

def Ord (R : ι → ℝ) (e u : ι → X → ℝ) : Prop := AuxOrderCondition R fun i M => ∀ x, |u i x| ≤ M * e i x

namespace Ord
variable {e e' u v : ι → X → ℝ}
theorem nonneg (h : Ord R e u) (i x) : 0 ≤ e i x :=
  let ⟨_, _, h1, h⟩ := h.out; nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h i x)) (one_pos.trans_le (h1 i))

theorem of_le (he : ∀ i x, 0 ≤ e i x) (hb : Bounded R b) (h : ∀ i x, |u i x| ≤ b i * e i x) : Ord R e u :=
  .of_bounded hb fun i _ _ H x => (h i x).trans (mul_le_mul_of_nonneg_right H (he i x))

theorem refl (he : ∀ i x, 0 ≤ e i x) : Ord R e e := of_le he (.const 1) fun i x => by simp [abs_of_nonneg (he i x)]

theorem zero (he : ∀ i x, 0 ≤ e i x) : Ord R e fun _ _ => 0 := of_le he (.const 0) (by simp)

theorem mono (h : Ord R e u) (H : ∀ i x, |v i x| ≤ |u i x|) : Ord R e v := AuxOrderCondition.mono h fun i _ _ h x => (H i x).trans (h x)

theorem le (h : Ord R e u) (H : ∀ i x, |v i x| ≤ u i x) : Ord R e v := h.mono fun i x => (H i x).trans (le_abs_self _)

theorem congr (h : Ord R e u) (H : ∀ i x, u i x = v i x) : Ord R e v := h.mono fun i x => by rw [H]

theorem abs (h : Ord R e u) : Ord R e fun i x => |u i x| := h.mono (by simp)

theorem neg (h : Ord R e u) : Ord R e fun i x => -u i x := h.mono (by simp)

theorem add (h : Ord R e u) (h' : Ord R e v) : Ord R e fun i x => u i x + v i x :=
  let ⟨_, hb, _, H⟩ := (h.and h').out
  of_le h.nonneg (hb.add hb) fun i x => by linarith [(H i).1 x, (H i).2 x, abs_add_le (u i x) (v i x)]

theorem sub (h : Ord R e u) (h' : Ord R e v) : Ord R e fun i x => u i x - v i x := h.add h'.neg

theorem between {w : ι → X → ℝ} (h : Ord R e u) (h' : Ord R e v) (H : ∀ i x, u i x ≤ w i x ∧ w i x ≤ v i x) : Ord R e w :=
  (h.abs.add h'.abs).le fun i x => by have := H i x; grind

theorem max (h : Ord R e u) (h' : Ord R e v) : Ord R e fun i x => max (u i x) (v i x) := (h.abs.add h'.abs).le fun i x => by grind

theorem min (h : Ord R e u) (h' : Ord R e v) : Ord R e fun i x => min (u i x) (v i x) := (h.abs.add h'.abs).le fun i x => by grind

theorem trans (h : Ord R e u) (h' : Ord R e' e) : Ord R e' u :=
  let ⟨b, hb, h1, H⟩ := (h.and h').out
  of_le h'.nonneg (hb.mul hb) fun i x => by have := h1 i; grw [(H i).1 x, le_abs_self (e i x), (H i).2 x, mul_assoc]

theorem mul (h : Ord R e u) (h' : Ord R e' v) : Ord R (fun i x => e i x * e' i x) fun i x => u i x * v i x :=
  let ⟨b, hb, h1, H⟩ := (h.and h').out
  of_le (fun i x => mul_nonneg (h.nonneg i x) (h'.nonneg i x)) (hb.mul hb) fun i x => by
    rw [abs_mul, mul_mul_mul_comm]; exact mul_le_mul ((H i).1 x) ((H i).2 x) (abs_nonneg _) ((abs_nonneg _).trans ((H i).1 x))

theorem mul_one (h : Ord R e u) (h' : Ord R (fun _ _ => 1) v) : Ord R e fun i x => u i x * v i x := by simpa using h.mul h'

theorem one (hb : Bounded R b) (h : ∀ i x, |u i x| ≤ b i) : Ord R (fun _ _ => 1) u := of_le (by simp) hb (by simpa using h)

theorem smul (h : Ord R e u) (hb : Bounded R b) : Ord R e fun i x => b i * u i x :=
  (h.mul_one (one hb.abs fun _ _ => le_rfl)).congr fun _ _ => mul_comm _ _

theorem sum {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (hJ : Bounded R fun i => (Fintype.card (J i) : ℝ))
    {u : ∀ i, J i → X → ℝ} (h : ∀ s : ∀ i, J i, Ord R e fun i => u i (s i)) : Ord R e fun i x => ∑ j, u i j x := by
  have he := (h fun _ => Classical.arbitrary _).nonneg
  obtain ⟨b, hb, h1, H⟩ := (AuxOrderCondition.uniform (P := fun i j M => ∀ x, |u i j x| ≤ M * e i x) h).out
  exact of_le he (hJ.mul hb) fun i x =>
    (abs_sum_le le_rfl (mul_nonneg (zero_le_one.trans (h1 i)) (he i x)) fun j => H i j x).trans (mul_assoc ..).ge
end Ord
end Grand.Ample.Inner
