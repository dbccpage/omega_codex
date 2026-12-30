import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open Equiv

section
variable {C X : Type} [AddCommGroup C] {a b c : X}

open Classical in
def trade (A : C → Prop) (σ : C) (h : a ≠ b) : Perm (C × X) :=
  Function.Involutive.toPerm (fun p => if p.2 = a ∧ A p.1 then (p.1 + σ, b) else if p.2 = b ∧ A (p.1 - σ) then (p.1 - σ, a) else p)
    fun ⟨ω, x⟩ => by
      by_cases i : x = a ∧ A ω
      · simp [i, h.symm]
      by_cases j : x = b ∧ A (ω - σ)
      · simp [j, h.symm]
      · simp [i, j]

open Classical in
theorem trade_apply (A : C → Prop) (σ) (h : a ≠ b) (ω x) :
    trade A σ h (ω, x) = if x = a ∧ A ω then (ω + σ, b) else if x = b ∧ A (ω - σ) then (ω - σ, a) else (ω, x) := rfl

theorem trade_add (A : C → Prop) (σ s) (h : a ≠ b) (i : a ≠ c) (j : c ≠ b) :
    trade A (σ + s) h = trade (fun ω => A (ω - σ)) s j * trade A σ i * trade (fun ω => A (ω - σ)) s j := by
  refine Equiv.ext fun ⟨ω, x⟩ => ?_
  have := h.symm; have := i.symm; have := j.symm
  by_cases x = a
  · by_cases A ω <;> simp [trade_apply, add_assoc, *]
  by_cases x = b
  · by_cases A (ω - s - σ) <;> simp [trade_apply, sub_add_eq_sub_sub_swap, *]
  by_cases x = c <;> by_cases A (ω - σ) <;> simp [trade_apply, *]

end

variable {d m : ℕ} {X : Type} {σ s : Fin d → ℤ} {W w : ℕ} {K ε : ℝ}

def place (ω : Fin d → ZMod m) (l : Fin d) : ℤ := (ω l).val

def wrap : (Fin d → ℤ) →+ Fin d → ZMod m := (Int.castAddHom _).compLeft _

def Inside (m W : ℕ) (v : Fin d → ℤ) : Prop := ∀ l, W ≤ v l ∧ v l + W < m

theorem Inside.mono (h : Inside m W σ) (l : w ≤ W) : Inside m w σ := fun i => by have := h i; omega

variable (len : GroupSeminorm (Perm ((Fin d → ZMod m) × X)))

def Step (s : Fin d → ℤ) (ε : ℝ) : Prop := ∀ g : Perm _, (∀ p, ∃ j : ℤ, |j| ≤ 1 ∧ place (g p).1 = place p.1 + j • s) → len g ≤ ε

def Short (σ : Fin d → ℤ) (W : ℕ) (K : ℝ) : Prop :=
  ∀ (A) {a b : X} (h : a ≠ b), (∀ ω, A ω → Inside m W (place ω) ∧ Inside m W (place ω + σ)) → len (trade A (wrap σ) h) ≤ K

variable {len}

theorem Step.neg (h : Step len s ε) : Step len (-s) ε := fun g k => h g fun p => let ⟨j, l, e⟩ := k p; ⟨-j, by simpa, by simpa using e⟩

variable [NeZero m]

@[simp] theorem wrap_place_eq_self (ω : Fin d → ZMod m) : wrap (place ω) = ω := by ext; simp [wrap, place]

theorem place_add {ω : Fin d → ZMod m} (h : Inside m W (place ω + σ)) : place (ω + wrap σ) = place ω + σ := by
  conv_lhs => rw [← wrap_place_eq_self ω, ← map_add]
  exact funext fun l => (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (by have := h l; omega) (by have := h l; omega))

theorem Step.short (h : Step len s ε) : Short len s W ε := fun A a b n i => h _ fun ⟨ω, x⟩ => by
  rw [trade_apply]; split_ifs with p q
  · exact ⟨1, by simp, by simpa using place_add (i _ p.2).2⟩
  · have := place_add (i _ q.2).2; rw [sub_add_cancel] at this; exact ⟨-1, by simp, by simp [this]⟩
  · exact ⟨0, by simp⟩

section
variable (third : ∀ a b : X, ∃ c, a ≠ c ∧ c ≠ b)
include third

theorem Short.add {W' W''} (h : Short len σ W' K) (k : Short len s W'' ε) (l : W'' ≤ W') (l' : W' ≤ W)
    (mid : ∀ v, Inside m W v → Inside m W (v + (σ + s)) → Inside m W' (v + σ)) : Short len (σ + s) W (K + 2 * ε) := fun A a b n i => by
  obtain ⟨c, p, q⟩ := third a b
  have first := h A p fun ω o => ⟨(i ω o).1.mono l', mid _ (i ω o).1 (i ω o).2⟩
  have last := k (fun ω => A (ω - wrap σ)) q fun ω o => by
    have j := mid _ (i _ o).1 (i _ o).2; have e := place_add j
    rw [sub_add_cancel] at e; rw [e, add_assoc]; exact ⟨j.mono l, (i _ o).2.mono (l.trans l')⟩
  rw [map_add, trade_add A _ _ n p q]; grw [map_mul_le_add, map_mul_le_add]; linarith

theorem short_sum {I : Finset ℕ} {s : ℕ → Fin d → ℤ} (z : Step len 0 ε) (h : ∀ i ∈ I, Step len (s i) ε) (b : ∀ i ∈ I, ∀ l, |s i l| ≤ w) :
    Short len (∑ i ∈ I, s i) (I.card * w) ((2 * I.card + 1) * ε) := by
  induction I using Finset.induction with
  | empty => simpa using @Step.short _ _ _ _ 0 _ _ _ z
  | insert i I n ih =>
    rw [Finset.forall_mem_insert] at h b
    rw [Finset.sum_insert n, add_comm, Finset.card_insert_of_notMem n, show (2 * ↑(I.card + 1) + 1) * ε = (2 * I.card + 1) * ε + 2 * ε by push_cast; ring]
    refine Short.add third (ih h.2 b.2) h.1.short le_rfl (by gcongr; omega) fun v _ k l => ?_
    have := k l; have := abs_le.1 (b.1 l); simp only [Pi.add_apply, add_mul] at *; omega

theorem Short.nsmul (h : Short len σ W K) (z : Short len 0 W K) (j : ℕ) : Short len (j • σ) W ((2 * j + 1) * K) := by
  induction j with
  | zero => simpa using @z
  | succ j ih =>
    rw [succ_nsmul, show (2 * ↑(j + 1) + 1) * K = (2 * j + 1) * K + 2 * K by push_cast; ring]
    refine Short.add third ih h le_rfl le_rfl fun v a b l => ?_
    have a := a l; have b := b l; have := j.cast_nonneg (α := ℤ)
    simp only [Pi.add_apply, Pi.smul_apply] at b ⊢; rw [nsmul_eq_mul] at b ⊢
    obtain p | p := le_total 0 (σ l) <;> constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem short_zsmul {I : Finset ℕ} {s : ℕ → Fin d → ℤ} (z : Step len 0 ε) (h : ∀ i ∈ I, Step len (s i) ε) (b : ∀ i ∈ I, ∀ l, |s i l| ≤ w)
    {j : ℤ} {J : ℕ} (l : |j| ≤ J) : Short len (j • ∑ i ∈ I, s i) (I.card * w) ((2 * J + 1) * ((2 * I.card + 1) * ε)) := by
  wlog p : 0 ≤ j generalizing j s
  · simpa using @this (-s) (fun i m => (h i m).neg) (by simpa) (-j) (by simpa) (by omega)
  lift j to ℕ using p
  have e : 0 ≤ ε := by simpa using z 1 fun _ => ⟨0, by simp⟩
  intro A a c n i; rw [natCast_zsmul] at i ⊢
  refine (Short.nsmul third (short_sum third z h b) (fun A _ _ n i => (z.short A n i).trans ?_) j A n i).trans ?_
  · exact le_mul_of_one_le_left e (by simp)
  · gcongr; simpa using l

end

theorem len_le [Fintype X] {G : Perm ((Fin d → ZMod m) × X)} (inv : Function.Involutive G) {σ : X → X → Fin d → ℤ} (k : 0 ≤ K)
    (short : ∀ a b, Short len (σ a b) W K)
    (h : ∀ p, G p ≠ p → (G p).2 ≠ p.2 ∧ Inside m W (place p.1) ∧ place (G p).1 = place p.1 + σ p.2 (G p).2) :
    len G ≤ Nat.card (Sym2 X) * K := by
  classical
  have label (p) : s((G p).2, (G (G p)).2) = s(p.2, (G p).2) := by rw [inv p, Sym2.eq_swap]
  let part (S : Finset (Sym2 X)) : Perm _ := Function.Involutive.toPerm (fun p => if s(p.2, (G p).2) ∈ S then G p else p) fun p => by
    by_cases i : s(p.2, (G p).2) ∈ S <;> simp only [i, label, ite_true, ite_false]; exact inv p
  have e (S p) : part S p = if s(p.2, (G p).2) ∈ S then G p else p := rfl
  have same (p) (q : (G p).2 = p.2) : G p = p := by_contra fun n => (h p n).1 q
  have one (a b) : len (part {s(a, b)}) ≤ K := by
    obtain rfl | n := eq_or_ne a b
    · rwa [show part {s(a, a)} = 1 from Equiv.ext fun p => by simpa [e] using fun i j => same p (j.trans i.symm), map_one_eq_zero]
    have move (ω) (q : (G (ω, a)).2 = b) : G (ω, a) = (ω + wrap (σ a b), b) ∧ Inside m W (place ω) ∧ Inside m W (place ω + σ a b) := by
      have ne : G (ω, a) ≠ (ω, a) := fun r => n (by simpa [r] using q)
      obtain ⟨-, i, j⟩ := h _ ne; simp only [q] at j
      exact ⟨Prod.ext (by simpa using congrArg (wrap (m := m)) j) q, i, j ▸ (h _ (G.injective.ne ne)).2.1⟩
    refine le_of_eq_of_le (congrArg len <| Equiv.ext fun ⟨ω, x⟩ => ?_) (short a b (fun ω => (G (ω, a)).2 = b) n fun ω q => (move ω q).2)
    rw [trade_apply, e]; simp only [Finset.mem_singleton, Sym2.eq_iff]
    by_cases i : x = a ∧ (G (ω, a)).2 = b
    · simp [i.1, (move ω i.2).1]
    by_cases j : x = b ∧ (G (ω - wrap (σ a b), a)).2 = b
    · have := inv.eq_iff.1 (move _ j.2).1; rw [sub_add_cancel] at this; simp only [j, n.symm]; simp [← this]
    simp only [i, j, ite_false]; refine ite_eq_right fun o => ?_
    obtain ⟨rfl, q⟩ | ⟨rfl, q⟩ := o
    · exact i ⟨rfl, q⟩
    have back : G ((G (ω, x)).1, a) = (ω, x) := q ▸ inv _
    have := congrArg Prod.fst ((move _ (by rw [back])).1.symm.trans back)
    exact j ⟨rfl, by rw [← eq_sub_of_add_eq this, back]⟩
  have all (S) : len (part S) ≤ S.card * K := by
    induction S using Finset.induction with
    | empty => simp [show part ∅ = 1 from Equiv.ext (by simp [e])]
    | insert c S n ih =>
      rw [show part (insert c S) = part {c} * part S from Equiv.ext fun p => by
        by_cases i : s(p.2, (G p).2) ∈ S <;> simp only [e, Perm.mul_apply, i, ite_true, ite_false, label] <;> grind]
      grw [map_mul_le_add, ih, Finset.card_insert_of_notMem n, Sym2.ind (f := fun c => len (part {c}) ≤ K) one c]; push_cast; linarith
  simpa [show part .univ = G from Equiv.ext (by simp [e])] using all .univ

theorem exists_gate_swap_digit {ℓ : ℕ} (two : 1 < ℓ) (t : (Fin d → ℤ) → Fin ℓ) {I : Finset ℕ} {s : ℕ → Fin d → ℤ} (b : ∀ i ∈ I, ∀ l, |s i l| ≤ w)
    {M : ℕ} {τ} (eτ : τ = M • ∑ i ∈ I, s i) : ∃ G : Perm ((Fin d → ZMod m) × Fin ℓ × Fin ℓ),
    (∀ p, ∃ j : ℤ, |j| ≤ ℓ ∧ place (G p).1 = place p.1 + j • τ) ∧
    (∀ p v, v = place p.1 + (p.2.1 - t (place p.1) : ℤ) • τ → Inside m (I.card * w) (place p.1) → Inside m (I.card * w) v → t v = p.2.1 →
      place (G p).1 = v) ∧
    ∀ len ε, Step len 0 ε → (∀ i ∈ I, Step len (s i) ε) →
      len G ≤ Nat.card (Sym2 (Fin ℓ × Fin ℓ)) * ((2 * (ℓ * M : ℕ) + 1) * ((2 * I.card + 1) * ε)) := by
  classical
  let j (p : (Fin d → ZMod m) × Fin ℓ × Fin ℓ) : ℤ := p.2.1 - t (place p.1)
  let ok (p) := Inside m (I.card * w) (place p.1 + j p • τ) ∧ Inside m (I.card * w) (place p.1) ∧ t (place p.1 + j p • τ) = p.2.1
  let F (p) := if ok p then (p.1 + wrap (j p • τ), t (place p.1), p.2.2) else p
  have yes {p} (o : ok p) : F p = (p.1 + wrap (j p • τ), t (place p.1), p.2.2) := ite_eq_left o
  have no {p} (o : ¬ok p) : F p = p := ite_eq_right o
  have pl {p} (o : ok p) : place (F p).1 = place p.1 + j p • τ := by rw [yes o]; exact place_add o.1
  have inv : Function.Involutive F := fun p => by
    by_cases o : ok p; swap; rw [no o, no o]
    have e : j (F p) = -j p := by change _ - (t (place (F p).1) : ℤ) = _; rw [pl o, o.2.2, yes o]; simp [j]
    have o' : ok (F p) := by simp only [ok, e, pl o, neg_smul, add_neg_cancel_right]; exact ⟨o.2.1, o.1, by rw [yes o]⟩
    rw [yes o', pl o, o.2.2, e, yes o, neg_smul, map_neg, add_neg_cancel_right]
  have small (a c : Fin ℓ) : |(a - c : ℤ)| ≤ ℓ := by rw [abs_le]; omega
  refine ⟨inv.toPerm, fun p => ?_, fun p v e a c k => by subst e; exact pl ⟨c, a, k⟩, fun len ε z h => ?_⟩
  · by_cases o : ok p; exacts [⟨_, small .., pl o⟩, ⟨0, by simp [no o]⟩]
  have third (a c : Fin ℓ × Fin ℓ) : ∃ x, a ≠ x ∧ x ≠ c := by
    have := Fin.nontrivial_iff_two_le.2 two
    obtain ⟨x, p⟩ := exists_ne a.1; obtain ⟨y, q⟩ := exists_ne c.2; exact ⟨(x, y), by grind, by grind⟩
  have e : 0 ≤ ε := by simpa using z 1 fun _ => ⟨0, by simp⟩
  refine len_le inv (σ := fun a c => ((a.1 - c.1) * M : ℤ) • ∑ i ∈ I, s i) (by positivity)
    (fun a c => short_zsmul third z h b (by push_cast; rw [abs_mul, Nat.abs_cast]; gcongr; apply small)) fun p (n : F p ≠ p) => ?_
  have o : ok p := by_contra fun o => n (no o)
  refine ⟨fun (k : (F p).2 = _) => n (Prod.ext ?_ k), o.2.1, (pl o).trans ?_⟩
  · rw [yes o] at k ⊢; simp [j, show t (place p.1) = p.2.1 from congrArg Prod.fst k]
  · change _ = _ + ((_ - ((F p).2.1 : ℤ)) * M : ℤ) • _; rw [yes o, mul_smul, natCast_zsmul, ← eτ]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
