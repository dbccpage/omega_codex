import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
def sw {α : Type} (a : ℕ) (u : ℕ → α) : ℕ → α := fun i => if i = a then u (a + 1) else if i = a + 1 then u a else u i
def fl (a : ℕ) (e : ℕ → ℕ) : ℕ → ℕ := fun i => if i = a ∨ i = a + 1 then e i + 1 else e i
theorem sw_apply_left {α : Type} {a i} (u : ℕ → α) (h : i = a) : sw a u i = u (a + 1) := by simp [sw, h]
theorem sw_apply_right {α : Type} {a i} (u : ℕ → α) (h : i = a + 1) : sw a u i = u a := by simp [sw, h]
theorem sw_apply_of_ne_of_ne {α : Type} {a i} (u : ℕ → α) (h : i ≠ a) (h' : i ≠ a + 1) : sw a u i = u i := by simp [sw, h, h']
theorem fl_apply_of_eq {a i} (e) (h : i = a ∨ i = a + 1) : fl a e i = e i + 1 := by simp [fl, h]
theorem fl_apply_of_ne {a i} (e) (h : i ≠ a) (h' : i ≠ a + 1) : fl a e i = e i := by simp [fl, h, h']
def IsLinkedParameterPair (x y : ℂ) (e : ℕ) : Prop := ∃ k : ℤ, k ≠ 0 ∧ x - y = k ∧ Odd (k + e)
theorem IsLinkedParameterPair.not {x y e e'} (h : IsLinkedParameterPair x y e) (o : (e + e') % 2 = 1) : ¬ IsLinkedParameterPair x y e' := by
  rintro ⟨k', -, a', b'⟩
  obtain ⟨k, -, a, b⟩ := h
  obtain rfl : k = k' := by exact_mod_cast a.symm.trans a'
  rw [Int.odd_iff] at b b'; omega
def pot (n : ℕ) (u : ℕ → ℂ) : ℝ := -∑ i ∈ Finset.range n, i * (u i).re
theorem pot_sw_eq_add_sub {n a} (h : a + 1 < n) (u) : pot n (sw a u) = pot n u + (u (a + 1)).re - (u a).re := by
  have := Finset.sum_eq_add (s := Finset.range n) (f := fun i : ℕ => (i : ℝ) * (sw a u i).re - i * (u i).re) a (a + 1)
    (by omega) (fun c _ e => by simp [sw, e.1, e.2]) (by simp; omega) (by simp; omega)
  rw [Finset.sum_sub_distrib] at this
  simp [sw] at this
  simp only [pot, sw]; linarith
structure Game (n : ℕ) (S : (ℕ → ℂ) → (ℕ → ℕ) → Prop) : Prop where
  r1 : ∀ u e a, a + 1 < n → S u e → ¬ IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1)) → S (sw a u) (sw a e)
  r2 : ∀ u e a, a + 1 < n → S u e → (u a).re ≤ (u (a + 1)).re → S (sw a u) (sw a e) ∨ S u (fl a e)
variable {n : ℕ} {S : (ℕ → ℂ) → (ℕ → ℕ) → Prop} (H : Game n S) {u : ℕ → ℂ} {a : ℕ}
include H
theorem Game.F (h : a + 2 < n) (s : ∃ e, S u e) (l : (u a).re ≤ (u (a + 1)).re ∨ (u (a + 1)).re ≤ (u (a + 2)).re) :
    (∃ e, S (sw a u) e) ∨ ∃ e, S (sw (a + 1) u) e := by
  obtain ⟨e, s⟩ := s
  by_cases c : IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))
  swap; · exact .inl ⟨_, H.r1 _ _ _ (by omega) s c⟩
  by_cases c' : IsLinkedParameterPair (u (a + 1)) (u (a + 2)) (e (a + 1) + e (a + 2))
  swap; · exact .inr ⟨_, H.r1 _ _ _ h s c'⟩
  rcases l with l | l
  · rcases H.r2 _ _ _ (by omega) s l with t | t
    · exact .inl ⟨_, t⟩
    · exact .inr ⟨_, H.r1 _ _ _ h t (c'.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
  · rcases H.r2 _ _ (a + 1) h s l with t | t
    · exact .inr ⟨_, t⟩
    · exact .inl ⟨_, H.r1 _ _ _ (by omega) t (c.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
theorem Game.exists_swap_or_swap_swap_left (h : a + 2 < n) (s : ∃ e, S u e) (l : (u a).re ≤ (u (a + 1)).re) (l' : (u (a + 1)).re ≤ (u (a + 2)).re) :
    (∃ e, S (sw a u) e) ∨ ∃ e, S (sw a (sw (a + 1) u)) e := by
  obtain ⟨e, s⟩ := s
  have h' : a + 1 < n := by omega
  by_cases c : IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))
  swap; · exact .inl ⟨_, H.r1 _ _ _ h' s c⟩
  by_cases c' : IsLinkedParameterPair (u a) (u (a + 2)) (e a + e (a + 2))
  · rcases H.r2 _ _ _ h' s l with t | t
    · exact .inl ⟨_, t⟩
    rcases H.r2 _ _ (a + 1) h t l' with t | t
    · exact .inr ⟨_, H.r1 _ _ _ h' t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; exact c'.not (by omega))⟩
    · exact .inl ⟨_, H.r1 _ _ _ h' t (c.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
  · rcases H.r2 _ _ (a + 1) h s l' with t | t
    · exact .inr ⟨_, H.r1 _ _ _ h' t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; exact c')⟩
    · exact .inl ⟨_, H.r1 _ _ _ h' t (c.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
theorem Game.exists_swap_or_swap_swap_right (h : a + 2 < n) (s : ∃ e, S u e) (l : (u a).re ≤ (u (a + 1)).re) (l' : (u (a + 1)).re ≤ (u (a + 2)).re) :
    (∃ e, S (sw (a + 1) u) e) ∨ ∃ e, S (sw (a + 1) (sw a u)) e := by
  obtain ⟨e, s⟩ := s
  have h' : a + 1 < n := by omega
  by_cases c : IsLinkedParameterPair (u (a + 1)) (u (a + 2)) (e (a + 1) + e (a + 2))
  swap; · exact .inl ⟨_, H.r1 _ _ _ h s c⟩
  by_cases c' : IsLinkedParameterPair (u a) (u (a + 2)) (e a + e (a + 2))
  · rcases H.r2 _ _ (a + 1) h s l' with t | t
    · exact .inl ⟨_, t⟩
    rcases H.r2 _ _ a h' t l with t | t
    · exact .inr ⟨_, H.r1 _ _ _ h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; exact c'.not (by omega))⟩
    · exact .inl ⟨_, H.r1 _ _ _ h t (c.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
  · rcases H.r2 _ _ a h' s l with t | t
    · exact .inr ⟨_, H.r1 _ _ _ h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; exact c')⟩
    · exact .inl ⟨_, H.r1 _ _ _ h t (c.not (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; omega))⟩
variable (s : ∃ e, S u e) (mx : ∀ v, (∃ e, S v e) → pot n v ≤ pot n u)
include s mx
theorem Game.two (h : a + 2 < n) (l : (u a).re < (u (a + 1)).re) : (u (a + 2)).re ≤ (u (a + 1)).re := by
  have h' : a + 1 < n := by omega
  by_contra! c
  rcases H.exists_swap_or_swap_swap_left h s l.le c.le with t | t <;> have := mx _ t <;> simp only [pot_sw_eq_add_sub (a := a + 1) h, pot_sw_eq_add_sub h'] at this <;>
    (try simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this) <;> linarith
theorem Game.c21 (h : a + 2 < n) (l : (u a).re < (u (a + 1)).re) : 2 * (u (a + 2)).re ≤ (u a).re + (u (a + 1)).re := by
  have h' : a + 1 < n := by omega
  have := H.two s mx h l
  by_contra! c
  rcases H.F h s (.inl l.le) with t | t
  · have := mx _ t; rw [pot_sw_eq_add_sub (by omega)] at this; linarith
  rcases H.exists_swap_or_swap_swap_left h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t <;> have := mx _ t <;>
    simp only [pot_sw_eq_add_sub (a := a + 1) h, pot_sw_eq_add_sub h'] at this <;>
    (try simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this) <;> linarith
theorem Game.c12 (h : a + 2 < n) (l : (u (a + 1)).re < (u (a + 2)).re) :
    (u (a + 1)).re + (u (a + 2)).re ≤ 2 * (u a).re := by
  have h' : a + 1 < n := by omega
  have : (u (a + 1)).re ≤ (u a).re := by by_contra! c; have := H.two s mx h c; linarith
  by_contra! c
  rcases H.F h s (.inr l.le) with t | t
  swap; · have := mx _ t; rw [pot_sw_eq_add_sub (by omega)] at this; linarith
  rcases H.exists_swap_or_swap_swap_right h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t <;> have := mx _ t <;>
    simp only [pot_sw_eq_add_sub (a := a + 1) h, pot_sw_eq_add_sub h'] at this <;>
    (try simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this) <;> linarith
theorem Game.c22 (h : a + 3 < n) (l : (u a).re < (u (a + 1)).re) (l' : (u (a + 2)).re < (u (a + 3)).re) :
    (u (a + 2)).re + (u (a + 3)).re ≤ (u a).re + (u (a + 1)).re := by
  have h1 : a + 1 < n := by omega
  have h2 : a + 2 < n := by omega
  have p1 := pot_sw_eq_add_sub h1; have p2 : ∀ v, _ := pot_sw_eq_add_sub (a := a + 1) h2; have p3 : ∀ v, _ := pot_sw_eq_add_sub (a := a + 2) h
  have := H.two s mx h2 l
  by_contra! c
  rcases H.F h2 s (.inl l.le) with t | t
  · have := mx _ t; rw [p1] at this; linarith
  by_cases q : (u (a + 1)).re < (u (a + 3)).re
  · rcases H.exists_swap_or_swap_swap_right (a := a + 1) h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t
    swap; · have := mx _ t; simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this; linarith
    by_cases q' : (u a).re ≤ (u (a + 2)).re
    · rcases H.exists_swap_or_swap_swap_right h2 t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t <;> have := mx _ t <;>
        simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this <;> linarith
    rcases H.F h2 t (.inr (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith)) with t | t
    swap; · have := mx _ t; simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this; linarith
    rcases H.exists_swap_or_swap_swap_right h2 t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t <;> have := mx _ t <;>
      simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this <;> linarith
  rcases H.exists_swap_or_swap_swap_left h2 t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t
  swap; · have := mx _ t; simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this; linarith
  rcases H.F (a := a + 1) h t (.inl (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith)) with t | t
  · have := mx _ t; simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this; linarith
  rcases H.exists_swap_or_swap_swap_left (a := a + 1) h t (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) (by simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd]; linarith) with t | t <;> have := mx _ t <;>
    simp only [p1, p2, p3] at this <;> simp (disch := omega) only [sw_apply_left, sw_apply_right, sw_apply_of_ne_of_ne, fl_apply_of_eq, fl_apply_of_ne, add_assoc, Nat.reduceAdd] at this <;> linarith
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
structure Adj (n : ℕ) where
  a : Fin n
  b : Fin n
  h : b.val = a.val + 1
theorem Adj.ne (p : Adj n) : p.a ≠ p.b := fun e => by have := p.h; rw [e] at this; omega
theorem Adj.lt (p : Adj n) : p.a < p.b := by have := p.h; rw [Fin.lt_def]; omega
variable (p : Adj n)
abbrev MM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def rr (θ : ℝ) : G ℝ n := GeneralLinearGroup.mkOfDetNeZero (rot p.a p.b θ) (by rw [rot_det p.ne]; exact one_ne_zero)
theorem rr_val_eq_rot (θ) : (rr p θ).val = rot p.a p.b θ := rfl
theorem planeRotation_add (s t) : rr p (s + t) = rr p s * rr p t := Units.ext (rot_mul p.ne s t).symm
theorem planeRotation_zero : rr p 0 = 1 := Units.ext rot_zero
theorem planeRotation_two_pi : rr p (2 * Real.pi) = 1 := Units.ext (by simp [rr_val_eq_rot, rot])
theorem planeRotation_inv (θ) : (rr p θ)⁻¹ = rr p (-θ) := inv_eq_of_mul_eq_one_right (by rw [← planeRotation_add, add_neg_cancel, planeRotation_zero])
theorem isRot_rr (θ) : IsRot p.a p.b θ (rr p θ) := fun i j => by
  have := p.ne
  simp only [rr_val_eq_rot, rot, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, single_apply, smul_eq_mul]
  grind
theorem sing_l (a b : Fin n) (M : MM n) (i j) : (single a b (1 : ℝ) * M) i j = if i = a then M b j else 0 := by
  simp [mul_apply, single_apply, ite_and, eq_comm]
theorem sing_r (a b : Fin n) (M : MM n) (i j) : (M * single a b (1 : ℝ)) i j = if j = b then M i a else 0 := by
  by_cases h : j = b <;> simp [mul_apply, single_apply, ite_and, eq_comm, h]
theorem rot_l (θ) (M : MM n) (i j) : (rot p.a p.b θ * M) i j = if i = p.a then Real.cos θ * M p.a j + Real.sin θ * M p.b j
    else if i = p.b then -Real.sin θ * M p.a j + Real.cos θ * M p.b j else M i j := by
  have := p.ne
  simp only [rot, add_mul, sub_mul, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    sing_l, smul_eq_mul]
  grind
theorem rot_r (θ) (M : MM n) (i j) : (M * rot p.a p.b θ) i j = if j = p.a then Real.cos θ * M i p.a - Real.sin θ * M i p.b
    else if j = p.b then Real.sin θ * M i p.a + Real.cos θ * M i p.b else M i j := by
  have := p.ne
  simp only [rot, mul_add, mul_sub, mul_smul_comm, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    sing_r, smul_eq_mul]
  grind
theorem planeRotation_mem_maximalCompactGL (θ) : rr p θ ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have h2 : (rot p.a p.b θ)ᴴ = rot p.a p.b (-θ) := by
    simp only [rot, Real.cos_neg, Real.sin_neg, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_sub, transpose_one, transpose_single]; module
  rw [rr_val_eq_rot, h2, rot_mul p.ne, neg_add_cancel, rot_zero])
theorem continuous_planeRotation : Continuous fun θ => (rr p θ).val := by simp only [rr_val_eq_rot, rot]; fun_prop
def RotationGenerator₂ : MM n := single p.a p.b 1 - single p.b p.a 1
def IsAdjacentParabolicShape (V : MM n) : Prop := ∀ i j, j < i → ¬ (i = p.b ∧ j = p.a) → V i j = 0
variable {p}
theorem IsAdjacentParabolicShape.l {V} (h : IsAdjacentParabolicShape p V) (θ) : IsAdjacentParabolicShape p (rot p.a p.b θ * V) := fun i j l q => by
  have := p.h
  rw [rot_l]; split_ifs with e e
  · subst e; rw [h _ _ l q, h p.b j (l.trans p.lt) fun x => l.ne x.2]; simp
  · subst e
    have : j < p.a := by simp only [Fin.lt_def, Fin.ext_iff, true_and] at *; omega
    rw [h _ _ l q, h p.a j this fun x => p.ne x.1]; simp
  · exact h _ _ l q
theorem IsAdjacentParabolicShape.r {V} (h : IsAdjacentParabolicShape p V) (θ) : IsAdjacentParabolicShape p (V * rot p.a p.b θ) := fun i j l q => by
  have := p.h
  rw [rot_r]; split_ifs with e e
  · subst e
    have : p.b < i := by simp only [Fin.lt_def, Fin.ext_iff, and_true] at *; omega
    rw [h _ _ l q, h i p.b this fun x => p.ne x.2.symm]; simp
  · subst e; rw [h _ _ l q, h i p.a (p.lt.trans l) fun x => l.ne' x.1]; simp
  · exact h _ _ l q
variable {f : G ℝ n → ℂ}
def LeftDerivative (Y : MM n) (f : G ℝ n → ℂ) (g : G ℝ n) : ℂ := lD ((g⁻¹).val * Y * g.val) f g
theorem hasDerivAt_comp_path_LD (h : SmoothG f) {γ : ℝ → G ℝ n} {t} {Y : MM n}
    (d : ∀ i j, HasDerivAt (fun s => (γ s).val i j) ((Y * (γ t).val) i j) t) :
    HasDerivAt (fun s => f (γ s)) (LeftDerivative Y f (γ t)) t := by
  obtain ⟨F, h, e⟩ := h
  rw [LeftDerivative, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ _), ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  simp only [e]
  exact HasFDerivAt.comp_hasDerivAt t ((h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem (γ t)))).differentiableAt
    (by simp)).hasFDerivAt (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (d i))
theorem LD_add_smul (h : SmoothG f) (X Y : MM n) (c : ℝ) (g) : LeftDerivative (X + c • Y) f g = LeftDerivative X f g + c * LeftDerivative Y f g := by
  have := congrFun ((lX h).map_add ((g⁻¹).val * X * g.val) (c • ((g⁻¹).val * Y * g.val))) g
  rw [map_smul] at this
  simpa [LeftDerivative, mul_add, add_mul, lX] using this
theorem rot_deriv (h : SmoothG f) (g θ) : HasDerivAt (fun s => f (rr p s * g)) (LeftDerivative (RotationGenerator₂ p) f (rr p θ * g)) θ :=
  hasDerivAt_comp_path_LD h fun i j => by
    have := p.ne
    simp only [Units.val_mul, rr_val_eq_rot, RotationGenerator₂, sub_mul, Matrix.sub_apply, sing_l, rot_l]
    have c := Real.hasDerivAt_cos θ; have s := Real.hasDerivAt_sin θ
    by_cases e : i = p.a
    · simp only [e, this, this.symm, if_true, if_false]
      exact ((c.mul_const _).add (s.mul_const _)).congr_deriv (by ring)
    by_cases e' : i = p.b
    · simp only [e', this, this.symm, if_true, if_false]
      exact ((s.neg.mul_const _).add (c.mul_const _)).congr_deriv (by ring)
    · simpa [e, e'] using hasDerivAt_const θ _
theorem fac (e u r) {x : ℝ} (h : 0 < x) :
    chR e u x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * r) = exp (Real.log x * (u + r)) := by
  simp [chR, h, abs_of_pos h, ofReal_cpow_eq_exp_log h, mul_add, exp_add]
abbrev ch (e : Fin n → ℕ) (u : Fin n → ℂ) : Fin n → ℝ → ℂ := fun i => chR (e i) (u i)
variable {e : Fin n → ℕ} {u : Fin n → ℂ}
theorem LD_of_blockTriangular (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {U : MM n} (hU : U.BlockTriangular id) (g) :
    LeftDerivative U f g = (∑ c, (u c + rhoB n c) * U c c) * f g := by
  have d (i j) : HasDerivAt (fun t => (matrixExpGL U t).val i j) (U i j) 0 := by simpa [expG_zero] using exp_deriv U 0 i j
  have a := hasDerivAt_comp_path_LD h.1 (γ := fun t => matrixExpGL U t * g) (t := 0) (Y := U) fun i j => by
    simp only [expG_zero, one_mul, Units.val_mul, mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (d i k).mul_const _
  simp only [expG_zero, one_mul] at a
  have b : HasDerivAt (fun t => exp (∑ c, Real.log ((matrixExpGL U t).val c c) * (u c + rhoB n c)) * f g) _ 0 :=
    (HasDerivAt.fun_sum fun c _ => (((d c c).log (by simp [expG_zero])).ofReal_comp.mul_const _)).cexp.mul_const _
  refine (a.unique (b.congr_of_eventuallyEq ?_)).trans (by simp [expG_zero, mul_comm])
  have : ∀ᶠ t in nhds (0 : ℝ), ∀ c, 0 < (matrixExpGL U t).val c c := Filter.eventually_all.2 fun c =>
    (d c c).continuousAt.eventually (lt_mem_nhds (by simp [expG_zero]))
  filter_upwards [this] with t ht
  rw [h.2.2 _ _ (by rw [expG_val]; exact BlockTriangular.exp (fun _ _ l => by simp [hU l])), exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun c _ => fac _ _ _ (ht c)
def Lam (p : Adj n) (u : Fin n → ℂ) (V : MM n) : ℂ :=
  ∑ c, (u c + rhoB n c) * V c c - (u p.a - u p.b + 1) * ((V p.a p.a - V p.b p.b) / 2)
theorem sum_two (p : Adj n) (F : Fin n → ℂ) (h : ∀ c, c ≠ p.a → c ≠ p.b → F c = 0) : ∑ c, F c = F p.a + F p.b :=
  Finset.sum_eq_add _ _ p.ne (fun c _ e => h c e.1 e.2) (by simp) (by simp)
theorem rho_ab (p : Adj n) : rhoB n p.a = rhoB n p.b + 1 := by simp [rhoB, p.h]; ring
theorem Lam_eq {u u' : Fin n → ℂ} (h : ∀ c, c ≠ p.a → c ≠ p.b → u c = u' c) (s : u p.a + u p.b = u' p.a + u' p.b) (V) :
    Lam p u V = Lam p u' V := by
  have := sum_two p (fun c => (u c + rhoB n c) * V c c - (u' c + rhoB n c) * V c c) fun c a b => by simp [h c a b]
  rw [Finset.sum_sub_distrib] at this
  simp only [Lam]
  linear_combination this + (V p.a p.a + V p.b p.b : ℂ) / 2 * s
theorem lD_eq_sin_cos_mul_LD_JJ (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {V : MM n} (hV : IsAdjacentParabolicShape p V) (g θ) :
    lD ((g⁻¹).val * V * g.val) f (rr p θ * g) =
      (Lam p u V + (u p.a - u p.b + 1) * ((V p.a p.a - V p.b p.b) / 2 * cos (2 * θ) +
        (V p.a p.b + V p.b p.a) / 2 * sin (2 * θ))) * f (rr p θ * g) + ((V p.a p.a - V p.b p.b) / 2 * sin (2 * θ) -
        (V p.a p.b + V p.b p.a) / 2 * cos (2 * θ) - (V p.b p.a - V p.a p.b) / 2) * LeftDerivative (RotationGenerator₂ p) f (rr p θ * g) := by
  have ne := p.ne
  set W := rot p.a p.b θ * V * rot p.a p.b (-θ) with hW
  have w : IsAdjacentParabolicShape p W := (hV.l θ).r _
  have t : (W + W p.b p.a • RotationGenerator₂ p).BlockTriangular id := fun i j (l : j < i) => by
    have := p.lt
    have := w i j l
    simp only [RotationGenerator₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    grind
  have e1 : lD ((g⁻¹).val * V * g.val) f (rr p θ * g) = LeftDerivative W f (rr p θ * g) := by
    rw [LeftDerivative, _root_.mul_inv_rev, planeRotation_inv]
    simp only [Units.val_mul, rr_val_eq_rot, hW, mul_assoc]
    rw [← mul_assoc (rot _ _ (-θ)), ← mul_assoc (rot _ _ (-θ)), rot_mul ne, neg_add_cancel, rot_zero, one_mul, one_mul]
  have e2 := LD_add_smul h.1 W (RotationGenerator₂ p) (W p.b p.a) (rr p θ * g)
  rw [LD_of_blockTriangular h t] at e2
  have e3 := sum_two p (fun c => (u c + rhoB n c) * (W + W p.b p.a • RotationGenerator₂ p) c c - (u c + rhoB n c) * V c c)
    fun c a b => by simp [hW, RotationGenerator₂, rot_l, rot_r, a, b, single_apply, a.symm, b.symm]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at e3
  rw [e1, eq_sub_of_add_eq e2.symm, e3, rho_ab, Lam, cos_two_mul, sin_two_mul]
  simp [hW, RotationGenerator₂, rot_l, rot_r, single_apply, ne, ne.symm]
  have := Complex.sin_sq_add_cos_sq θ
  grind
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
def E (m : ℤ) (θ : ℝ) : ℂ := exp (m * θ * I)
def CircleFourierIntegral (m : ℤ) (ψ : ℝ → ℂ) : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi, ψ θ * exp (-(m * θ * I))
variable {ψ φ : ℝ → ℂ}
theorem intervalIntegrable_mul_exp_neg (h : Continuous ψ) (m : ℤ) : IntervalIntegrable (fun θ : ℝ => ψ θ * exp (-(m * θ * I))) volume 0 (2 * Real.pi) :=
  (h.mul (by fun_prop)).intervalIntegrable _ _
theorem circleFourierIntegral_add (h : Continuous ψ) (h' : Continuous φ) (m) : CircleFourierIntegral m (fun θ => ψ θ + φ θ) = CircleFourierIntegral m ψ + CircleFourierIntegral m φ := by
  simp only [CircleFourierIntegral, add_mul]; exact intervalIntegral.integral_add (intervalIntegrable_mul_exp_neg h m) (intervalIntegrable_mul_exp_neg h' m)
theorem FI_const_mul (c : ℂ) (m) : CircleFourierIntegral m (fun θ => c * ψ θ) = c * CircleFourierIntegral m ψ := by
  simp only [CircleFourierIntegral, mul_assoc c, intervalIntegral.integral_const_mul]
theorem FI_finset_sum {ι : Type} (s : Finset ι) {ψ : ι → ℝ → ℂ} (h : ∀ i ∈ s, Continuous (ψ i)) (m) :
    CircleFourierIntegral m (fun θ => ∑ i ∈ s, ψ i θ) = ∑ i ∈ s, CircleFourierIntegral m (ψ i) := by
  simp only [CircleFourierIntegral, Finset.sum_mul]; exact intervalIntegral.integral_finsetSum fun i a => intervalIntegrable_mul_exp_neg (h i a) m
theorem FI_E_mul (k m) : CircleFourierIntegral m (fun θ => E k θ * ψ θ) = CircleFourierIntegral (m - k) ψ := intervalIntegral.integral_congr fun θ _ => by
  simp only [E]; rw [mul_right_comm, ← exp_add, mul_comm]; congr 2; push_cast; ring
theorem E_cont (k) : Continuous (E k) := by unfold E; fun_prop
theorem FI_const_one (m) : CircleFourierIntegral m (fun _ => 1) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · simp [CircleFourierIntegral, h]
  · have : (-(m * I) : ℂ) ≠ 0 := by simpa using h
    simp only [CircleFourierIntegral, one_mul, show ∀ θ : ℝ, -(m * θ * I) = -(m * I) * θ from fun θ => by ring, integral_exp_mul_complex this]
    rw [show -(m * I) * ((2 * Real.pi : ℝ) : ℂ) = (-m : ℤ) * (2 * Real.pi * I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
    simp
theorem FI_of_hasDerivAt (d : ∀ θ, HasDerivAt ψ (φ θ) θ) (h' : Continuous φ) (e : ψ (2 * Real.pi) = ψ 0) (m : ℤ) :
    CircleFourierIntegral m φ = m * I * CircleFourierIntegral m ψ := by
  have h : Continuous ψ := continuous_iff_continuousAt.2 fun θ => (d θ).continuousAt
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (f := fun θ : ℝ => ψ θ * exp (-(m * θ * I))) (f' := fun θ : ℝ => (φ θ + (-(m * I)) * ψ θ) * exp (-(m * θ * I)))
    (fun θ _ => ((d θ).mul ((((hasDerivAt_id θ).ofReal_comp.const_mul (m : ℂ)).mul_const I).neg.cexp)).congr_deriv
      (by simp; ring)) (intervalIntegrable_mul_exp_neg (by fun_prop) m)
  change CircleFourierIntegral m _ = _ at this
  rw [circleFourierIntegral_add h' (by fun_prop), FI_const_mul, e, show -(m * ((2 * Real.pi : ℝ) : ℂ) * I) = (-m : ℤ) * (2 * Real.pi * I) by
    push_cast; ring, exp_int_mul_two_pi_mul_I] at this
  simp at this; linear_combination this
theorem periodic_mul_exp_neg (h : Function.Periodic ψ (2 * Real.pi)) (m : ℤ) :
    Function.Periodic (fun θ : ℝ => ψ θ * exp (-(m * θ * I))) (2 * Real.pi) := fun θ => by
  simp only [h θ]; congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
  push_cast; ring
theorem FI_comp_add_right (h : Function.Periodic ψ (2 * Real.pi)) (m : ℤ) (α) : CircleFourierIntegral m (fun θ => ψ (θ + α)) = E m α * CircleFourierIntegral m ψ := by
  have := (periodic_mul_exp_neg h m).intervalIntegral_add_eq α 0
  rw [zero_add, add_comm α] at this
  rw [CircleFourierIntegral, CircleFourierIntegral, ← this, ← intervalIntegral.integral_const_mul]
  have e := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
    (fun θ : ℝ => E m α * (ψ θ * exp (-(m * θ * I)))) α
  rw [zero_add] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [E]; rw [mul_left_comm, ← exp_add]; congr 2; push_cast; ring
theorem FI_comp_neg (h : Function.Periodic ψ (2 * Real.pi)) (m : ℤ) : CircleFourierIntegral m (fun θ => ψ (-θ)) = CircleFourierIntegral (-m) ψ := by
  have := (periodic_mul_exp_neg h (-m)).intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [zero_add, neg_add_cancel] at this
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * Real.pi)
    (fun θ : ℝ => ψ θ * exp (-((-m : ℤ) * θ * I)))
  rw [neg_zero] at e
  rw [CircleFourierIntegral, CircleFourierIntegral, ← this, ← e]; simp
theorem eq_sum_FI_mul_E (c : Continuous ψ) (h : Function.Periodic ψ (2 * Real.pi)) (S : Finset ℤ) (z : ∀ m ∉ S, CircleFourierIntegral m ψ = 0) (θ) :
    ψ θ = ∑ m ∈ S, (2 * Real.pi : ℂ)⁻¹ * CircleFourierIntegral m ψ * E m θ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨h.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 c⟩
  have pi : (Real.pi : ℂ) ≠ 0 := by simp
  have e (m : ℤ) : fourierCoeff F m = (2 * Real.pi : ℂ)⁻¹ * CircleFourierIntegral m ψ := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, real_smul, CircleFourierIntegral]
    congr 1
    · simp
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [fourier_coe_apply, smul_eq_mul]
    rw [mul_comm]; congr 2; push_cast; field_simp
  have := has_pointwise_sum_fourier_series_of_summable (f := F)
    (summable_of_ne_finset_zero (s := S) fun m a => by rw [e, z m a, mul_zero]) (θ : AddCircle _)
  refine (this.unique (hasSum_sum_of_ne_finset_zero (s := S) fun m a => by rw [e, z m a]; simp)).trans
    (Finset.sum_congr rfl fun m _ => ?_)
  rw [e, fourier_coe_apply, smul_eq_mul, E]; congr 2; push_cast; field_simp
variable (p : Adj n) {f : G ℝ n → ℂ}
def Fc (m : ℤ) (f : G ℝ n → ℂ) (g : G ℝ n) : ℂ := CircleFourierIntegral m fun θ => f (rr p θ * g)
theorem sl_cont (h : SmoothG f) (g) : Continuous fun θ => f (rr p θ * g) :=
  smoothG_continuous_comp (smoothG_rightTranslate h g) fun i j => (continuous_planeRotation p).matrix_elem i j
theorem sl_per (f : G ℝ n → ℂ) (g) : Function.Periodic (fun θ => f (rr p θ * g)) (2 * Real.pi) := fun θ => by
  simp only [planeRotation_add, planeRotation_two_pi, mul_one]
theorem Fc_rr_mul (m α g) : Fc p m f (rr p α * g) = E m α * Fc p m f g := by
  rw [Fc, Fc, ← FI_comp_add_right (sl_per p f g)]; simp only [planeRotation_add, mul_assoc]
theorem hasDerivAt_Fc_mul_expG (s : SmoothG f) (m g X) : HasDerivAt (fun t => Fc p m f (g * matrixExpGL X t)) (Fc p m (lD X f) g) 0 := by
  have ct : ∀ {f : GL (Fin n) ℝ → ℂ}, SmoothG f → Continuous fun q : ℝ × ℝ =>
      f (rr p q.2 * (g * matrixExpGL X q.1)) * Complex.exp (-(m * q.2 * Complex.I)) := fun s =>
    (smoothG_continuous_comp s fun i j => (((continuous_planeRotation p).comp continuous_snd).matrix_mul (continuous_const.matrix_mul
      (Units.continuous_val.comp ((continuous_expG X).comp continuous_fst)))).matrix_elem i j).mul (by fun_prop)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))
    ).exists_bound_of_continuousOn (ct (smoothG_lieDerivative s X)).continuousOn
  have := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume)
    (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    (F := fun t θ => f (rr p θ * (g * matrixExpGL X t)) * Complex.exp (-(m * θ * Complex.I)))
    (F' := fun t θ => lD X f (rr p θ * (g * matrixExpGL X t)) * Complex.exp (-(m * θ * Complex.I)))
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => ((ct s).comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    (((ct s).comp (Continuous.prodMk_right 0)).intervalIntegrable _ _)
    ((ct (smoothG_lieDerivative s X)).comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (.of_forall fun θ hθ t ht => hB (t, θ) ⟨ht, Set.uIoc_subset_uIcc hθ⟩) intervalIntegrable_const
    (.of_forall fun θ _ t _ => ?_)).2
  · simpa only [expG_zero, mul_one, Fc, CircleFourierIntegral] using this
  refine HasDerivAt.mul_const ?_ _
  have h1 := hasDerivAt_lD_of_smoothG s X (rr p θ * (g * matrixExpGL X t))
  rw [← sub_self t] at h1
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => congrArg f ?_)
  simp only [mul_assoc, ← expG_add, add_sub_cancel]
theorem continuous_LD_JJ_rr_mul (h : SmoothG f) (g) : Continuous fun θ => LeftDerivative (RotationGenerator₂ p) f (rr p θ * g) := by
  have (θ : ℝ) : LeftDerivative (RotationGenerator₂ p) f (rr p θ * g) = lD ((g⁻¹).val * RotationGenerator₂ p * g.val) f (rr p θ * g) := by
    have ne := p.ne
    have : rot p.a p.b (-θ) * RotationGenerator₂ p = RotationGenerator₂ p * rot p.a p.b (-θ) := by
      ext i j; simp only [rot_l, rot_r, RotationGenerator₂, Matrix.sub_apply, single_apply]; grind
    rw [LeftDerivative, _root_.mul_inv_rev, planeRotation_inv]
    simp only [Units.val_mul, rr_val_eq_rot, mul_assoc]
    rw [← mul_assoc (rot _ _ (-θ)), this, mul_assoc, ← mul_assoc (rot _ _ (-θ)), rot_mul ne, neg_add_cancel, rot_zero, one_mul]
  simp only [this]; exact sl_cont p (smoothG_lieDerivative h _) g
variable {p} {e : Fin n → ℕ} {u : Fin n → ℂ}
def zp (p : Adj n) (V : MM n) (s : ℂ) : ℂ := ((V p.a p.a - V p.b p.b) / 2 - s * I * ((V p.a p.b + V p.b p.a) / 2)) / 2
theorem Fc_three_term_formula (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {V : MM n} (hV : IsAdjacentParabolicShape p V) (g) (m : ℤ) :
    Fc p m (lD ((g⁻¹).val * V * g.val) f) g = (Lam p u V - m * I * ((V p.b p.a - V p.a p.b) / 2)) * Fc p m f g +
      zp p V 1 * (u p.a - u p.b - 1 + m) * Fc p (m - 2) f g + zp p V (-1) * (u p.a - u p.b - 1 - m) * Fc p (m + 2) f g := by
  have c := sl_cont p h.1 g; have c' := continuous_LD_JJ_rr_mul p h.1 g
  have d := FI_of_hasDerivAt (rot_deriv (p := p) h.1 g) c' (by simp [planeRotation_two_pi, planeRotation_zero])
  have e2 := E_cont 2; have e3 := E_cont (-2)
  have (θ : ℝ) : lD ((g⁻¹).val * V * g.val) f (rr p θ * g) = Lam p u V * f (rr p θ * g) +
      (u p.a - u p.b + 1) * zp p V 1 * (E 2 θ * f (rr p θ * g)) +
      (u p.a - u p.b + 1) * zp p V (-1) * (E (-2) θ * f (rr p θ * g)) +
      (-((V p.b p.a - V p.a p.b) / 2)) * LeftDerivative (RotationGenerator₂ p) f (rr p θ * g) +
      (-I * zp p V 1) * (E 2 θ * LeftDerivative (RotationGenerator₂ p) f (rr p θ * g)) + (I * zp p V (-1)) * (E (-2) θ * LeftDerivative (RotationGenerator₂ p) f (rr p θ * g)) := by
    have a : E 2 θ = cos (2 * θ) + sin (2 * θ) * I := by simp [E, exp_mul_I]
    have b : E (-2) θ = cos (2 * θ) - sin (2 * θ) * I := by
      rw [E, exp_mul_I]; simp; ring
    have := I_sq
    rw [lD_eq_sin_cos_mul_LD_JJ h hV, a, b, zp, zp]; grind
  simp only [Fc, this]
  have k {x : ℂ} {ψ : ℝ → ℂ} (h : Continuous ψ) : Continuous fun θ => x * ψ θ := continuous_const.mul h
  have k' {ψ φ : ℝ → ℂ} (h : Continuous ψ) (h' : Continuous φ) : Continuous fun θ => ψ θ + φ θ := h.add h'
  have k2 {ψ φ : ℝ → ℂ} (h : Continuous ψ) (h' : Continuous φ) : Continuous fun θ => ψ θ * φ θ := h.mul h'
  have a2 := k' (k (x := Lam p u V) c) (k (x := (u p.a - u p.b + 1) * zp p V 1) (k2 e2 c))
  have a3 := k' a2 (k (x := (u p.a - u p.b + 1) * zp p V (-1)) (k2 e3 c))
  have a4 := k' a3 (k (x := -((V p.b p.a - V p.a p.b) / 2)) c')
  rw [circleFourierIntegral_add (k' a4 (k (k2 e2 c'))) (k (k2 e3 c')), circleFourierIntegral_add a4 (k (k2 e2 c')), circleFourierIntegral_add a3 (k c'), circleFourierIntegral_add a2 (k (k2 e3 c)),
    circleFourierIntegral_add (k c) (k (k2 e2 c))]
  simp only [FI_const_mul, FI_E_mul, d, sub_neg_eq_add]
  have := I_sq
  push_cast; grind
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {p : Adj n} {f f' : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ}
theorem FI_sum_const_mul {ι : Type} (s : Finset ι) (c : ι → ℂ) (ψ : ι → ℝ → ℂ) (h : ∀ i ∈ s, Continuous (ψ i)) (m) :
    CircleFourierIntegral m (fun θ => ∑ i ∈ s, c i * ψ i θ) = ∑ i ∈ s, c i * CircleFourierIntegral m (ψ i) := by
  rw [FI_finset_sum s (ψ := fun i θ => c i * ψ i θ) fun i a => continuous_const.mul (h i a)]; simp only [FI_const_mul]
def Van (p : Adj n) (m : ℤ) (f : G ℝ n → ℂ) : Prop := ∀ k ∈ MaximalCompactGL ℝ n, Fc p m f k = 0
def CircleExponentialHom (m : ℤ) : Multiplicative ℝ →* ℂ where
  toFun x := E m x.toAdd
  map_one' := by simp [E]
  map_mul' a b := by simp [E, mul_add, add_mul, exp_add]
theorem linearIndependent_exponentials : LinearIndependent ℂ E :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp CircleExponentialHom fun a b h => by
    have h1 : E a = E b := funext fun x => DFunLike.congr_fun h (.ofAdd x)
    have := congrArg (CircleFourierIntegral a) h1
    have q (b) : CircleFourierIntegral a (E b) = CircleFourierIntegral (a - b) fun _ => 1 := by rw [← FI_E_mul]; simp
    rw [q, q, FI_const_one, FI_const_one] at this
    by_contra c
    simp [sub_ne_zero.2 c] at this
theorem van_big (s : SmoothG f) (h : IsRightTranslationFinite (MaximalCompactGL ℝ n) f) : ∃ N : ℤ, ∀ m, N < |m| → Van p m f := by
  unfold IsRightTranslationFinite at h
  obtain ⟨S, -, hS⟩ := interp (Submodule.span ℂ ((fun k => rt k f) '' MaximalCompactGL ℝ n))
  let U := Submodule.span ℂ (Set.range fun t : S => fun θ => t.1.2 (rr p θ))
  have : FiniteDimensional ℂ U := .span_of_finite ℂ (Set.finite_range _)
  have m (m : {m // ¬ Van p m f}) : E m.1 ∈ U := by
    obtain ⟨m, hm⟩ := m
    simp only [Van, not_forall] at hm
    obtain ⟨k, hk, hm⟩ := hm
    have : E m = ∑ t ∈ S.attach, ((Fc p m f k)⁻¹ * CircleFourierIntegral m fun α => f (t.1.1 * (rr p α * k))) • fun θ => t.1.2 (rr p θ) := by
      funext θ
      have a (α) : f (rr p α * (rr p θ * k)) = ∑ t ∈ S.attach, t.1.2 (rr p θ) * f (t.1.1 * (rr p α * k)) := by
        have := congrFun (hS _ (rightTranslate_mem_span_translates f (mul_mem (planeRotation_mem_maximalCompactGL p α) hk))) (rr p θ)
        rw [← Finset.sum_attach] at this
        rw [← mul_assoc, ← planeRotation_add, add_comm, planeRotation_add, mul_assoc]
        simpa [rt, mul_comm] using this
      have b := Fc_rr_mul p (f := f) m θ k
      rw [Fc] at b
      simp only [a] at b
      rw [FI_sum_const_mul _ _ (fun (t : S) α => f (t.1.1 * (rr p α * k))) fun t _ => smoothG_continuous_comp s fun i j =>
        (continuous_const.matrix_mul ((continuous_planeRotation p).matrix_mul continuous_const)).matrix_elem i j] at b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [eq_inv_mul_iff_mul_eq₀ hm, mul_comm, ← b]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun t _ => U.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
  have li : LinearIndependent ℂ fun x : {m // ¬ Van p m f} => (⟨E x.1, m x⟩ : U) :=
    .of_comp U.subtype (linearIndependent_exponentials.comp _ Subtype.val_injective)
  have : Finite {m // ¬ Van p m f} := li.finite
  obtain ⟨N, hN⟩ := ((show Set.Finite {m | ¬ Van p m f} from this).image abs).bddAbove
  exact ⟨N, fun m a => by_contra fun c => (hN ⟨m, c, rfl⟩).not_gt a⟩
theorem K_ext {χ} (h : f ∈ PrincipalSeriesSubmodule₂ χ) (h' : f' ∈ PrincipalSeriesSubmodule₂ χ) (a : ∀ k ∈ MaximalCompactGL ℝ n, f k = f' k) : f = f' := funext fun g => by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  rw [h.2.2 _ _ hb, h'.2.2 _ _ hb, a k hk]
theorem van_zero {χ} (h : f ∈ PrincipalSeriesSubmodule₂ χ) (a : ∀ m, Van p m f) : f = 0 := K_ext h (zero_mem _) fun k hk => by
  simpa [planeRotation_zero] using eq_sum_FI_mul_E (sl_cont p h.1 k) (sl_per p f k) ∅ (fun m _ => a m k hk) 0
theorem Fc_congr_on_KK (a : ∀ k ∈ MaximalCompactGL ℝ n, f k = f' k) (m) {k} (hk : k ∈ MaximalCompactGL ℝ n) : Fc p m f k = Fc p m f' k := by
  simp only [Fc, fun θ => a _ (mul_mem (planeRotation_mem_maximalCompactGL p θ) hk)]
theorem Fc_add_of_smooth (h : SmoothG f) (h' : SmoothG f') (m g) : Fc p m (f + f') g = Fc p m f g + Fc p m f' g :=
  circleFourierIntegral_add (sl_cont p h g) (sl_cont p h' g) m
theorem Fc_const_smul (c : ℂ) (m g) : Fc p m (c • f) g = c * Fc p m f g := FI_const_mul c m
theorem Fc_sub_of_smooth (h : SmoothG f) (h' : SmoothG f') (m g) : Fc p m (f - f') g = Fc p m f g - Fc p m f' g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ f', Fc_add_of_smooth h (smoothG_smul _ h'), Fc_const_smul]; ring
theorem diagonal_sign_of_maximalCompact_triangular {t : G ℝ n} (h : t ∈ MaximalCompactGL ℝ n) (b : t.val.BlockTriangular id) :
    (∀ i j, i ≠ j → t.val i j = 0) ∧ ∀ i, t.val i i = 1 ∨ t.val i i = -1 := by
  have k := mem_unitaryMaximalCompact.1 h
  have i : (t⁻¹).val = t.valᴴ := by rw [coe_units_inv]; exact inv_eq_left_inv k
  have := t.invertible
  have b' : (t⁻¹).val.BlockTriangular id := by rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular b
  have d (x y) (e : x ≠ y) : t.val x y = 0 := by
    rcases lt_or_gt_of_ne e with l | l
    · simpa [i] using b' l
    · exact b l
  refine ⟨d, fun x => mul_self_eq_one_iff.1 ?_⟩
  have := congrFun₂ k x x
  rw [mul_apply, Finset.sum_eq_single x (fun y _ e => by simp [d y x e]) (by simp)] at this
  simpa using this
theorem realCharacter_of_eq_one_or_neg_one (e u) {x : ℝ} (h : x = 1 ∨ x = -1) : chR e u x = (x : ℂ) ^ e := by
  rcases h with rfl | rfl <;> simp [chR]
theorem PR_apply_mul_of_mem_KK (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {t : G ℝ n} (ht : t ∈ MaximalCompactGL ℝ n) (b : t.val.BlockTriangular id) (g) :
    f (t * g) = (∏ c, (t.val c c : ℂ) ^ e c) * f g := by
  rw [h.2.2 _ _ b]; congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  have := (diagonal_sign_of_maximalCompact_triangular ht b).2 c
  rw [ch, realCharacter_of_eq_one_or_neg_one _ _ this]
  rcases this with e | e <;> simp [e]
theorem rr_mul_of_mem_KK {t : G ℝ n} (ht : t ∈ MaximalCompactGL ℝ n) (b : t.val.BlockTriangular id) (θ) :
    rr p θ * t = t * rr p (t.val p.a p.a * t.val p.b p.b * θ) := Units.ext (by
  obtain ⟨d, s⟩ := diagonal_sign_of_maximalCompact_triangular ht b
  have := p.ne
  ext i j
  simp only [Units.val_mul, rr_val_eq_rot, rot_l, rot_r]
  rcases s p.a with a | a <;> rcases s p.b with b | b <;>
    simp only [a, b, mul_one, one_mul, mul_neg, neg_mul, neg_neg, Real.cos_neg, Real.sin_neg] <;> grind)
theorem qc (e u) : IsQuasiCharacter₂ (chR e u) := ⟨by simp [chR], fun x y _ _ => by simpa only [realCharHom_apply] using (realCharHom e u).map_mul x y,
  (funext (realCharHom_apply e u) :) ▸ contDiffOn_realCharHom e u, fun x h => by
    rcases (abs_eq zero_le_one).1 h with h | h <;> simp [chR, h]⟩
def Gr (p : Adj n) (c : ℤ → ℂ) (f' f : G ℝ n → ℂ) : Prop := ∀ m, ∀ k ∈ MaximalCompactGL ℝ n, Fc p m f k = c m * Fc p m f' k
def RotationsCommute (p q : Adj n) : Prop := ∀ s t, rr p s * rr q t = rr q t * rr p s
structure AdjacentFourierRelation (p : Adj n) (e e' : Fin n → ℕ) (c : ℤ → ℂ) : Prop where
  off : ∀ i, i ≠ p.a → i ≠ p.b → e i = e' i
  ev : Even (e p.a + e' p.a + (e p.b + e' p.b))
  sy : ∀ m, c (-m) = (-1) ^ (e p.b + e' p.b) * c m
theorem ex_Gr (X : Ext ℝ) {c} (hs : AdjacentFourierRelation p e e' c) (h : f' ∈ PrincipalSeriesSubmodule₂ (ch e' u')) :
    ∃ f ∈ PrincipalSeriesSubmodule₂ (ch e u), Gr p c f' f ∧ ∀ q m, RotationsCommute q p → Van q m f' → Van q m f := by
  obtain ⟨N, hN⟩ := van_big (p := p) h.1 h.2.1
  have fd := h.2.1
  unfold IsRightTranslationFinite at fd
  let W := Submodule.span ℂ ((fun k => rt k f') '' MaximalCompactGL ℝ n)
  have le : W ≤ SmS ℝ _ := Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact smoothG_rightTranslate h.1 k)
  obtain ⟨S, hW, hS⟩ := interp (W.map (LinearMap.funLeft ℂ ℂ (rr p)))
  have ct (t) (a : t ∈ S) : Continuous t.2 := by
    obtain ⟨w, a, b⟩ := hW t a
    rw [← b]; have := sl_cont p (le a) 1
    simp only [mul_one] at this; exact this
  let γ (t : ℝ × (ℝ → ℂ)) := ∑ m ∈ Finset.Icc (-N) N, (2 * Real.pi : ℂ)⁻¹ * c m * CircleFourierIntegral m t.2
  let L : (G ℝ n → ℂ) →ₗ[ℂ] (G ℝ n → ℂ) := ∑ t ∈ S, γ t • LinearMap.funLeft ℂ ℂ (rr p t.1 * ·)
  have La (φ g) : L φ g = ∑ t ∈ S, γ t * φ (rr p t.1 * g) := by simp [L, LinearMap.funLeft]
  have LK (k) (hk : k ∈ MaximalCompactGL ℝ n) : L f' k = ∑ m ∈ Finset.Icc (-N) N, (2 * Real.pi : ℂ)⁻¹ * c m * Fc p m f' k := by
    have a (θ) : f' (rr p θ * k) = ∑ t ∈ S, f' (rr p t.1 * k) * t.2 θ := by
      simpa [rt, LinearMap.funLeft] using congrFun (hS _ ⟨_, rightTranslate_mem_span_translates f' hk, rfl⟩) θ
    have b (m) : Fc p m f' k = ∑ t ∈ S, f' (rr p t.1 * k) * CircleFourierIntegral m t.2 := by
      rw [Fc, funext a, FI_sum_const_mul _ _ _ ct]
    simp only [La, b, γ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨f, -, fK, -, fP⟩ := (X n).2.2 (ch e u) (L f') (fun _ => qc _ _) fun t ht b k hk => by
    obtain ⟨d, s⟩ := diagonal_sign_of_maximalCompact_triangular ht b
    have q : ∏ a, ch e u a (t.val a a) = (∏ c, (t.val c c : ℂ) ^ e' c) *
        ((t.val p.a p.a : ℂ) ^ (e p.a + e' p.a) * (t.val p.b p.b : ℂ) ^ (e p.b + e' p.b)) := by
      rw [← Finset.prod_eq_mul (s := Finset.univ) (f := fun c => (t.val c c : ℂ) ^ (e c + e' c)) _ _ p.ne
        (fun c _ x => by rw [hs.off c x.1 x.2, ← two_mul, pow_mul]; rcases s c with e | e <;> simp [e]) (by simp) (by simp),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [ch, realCharacter_of_eq_one_or_neg_one _ _ (s c), pow_add, mul_left_comm, ← mul_pow]
      rcases s c with e | e <;> simp [e]
    have r (m) : Fc p m f' (t * k) = (∏ c, (t.val c c : ℂ) ^ e' c) *
        CircleFourierIntegral m fun θ => f' (rr p (t.val p.a p.a * t.val p.b p.b * θ) * k) := by
      simp only [Fc, ← mul_assoc, rr_mul_of_mem_KK ht b, ← FI_const_mul]; simp only [mul_assoc t, PR_apply_mul_of_mem_KK h ht b]
    have ng (m) : (CircleFourierIntegral m fun θ => f' (rr p (-θ) * k)) = Fc p (-m) f' k := FI_comp_neg (sl_per p f' k) m
    have sm (z : ℂ) (hz : z = (-1) ^ (e p.b + e' p.b)) : ∑ m ∈ Finset.Icc (-N) N, (2 * Real.pi : ℂ)⁻¹ * c m * Fc p (-m) f' k =
        z * ∑ m ∈ Finset.Icc (-N) N, (2 * Real.pi : ℂ)⁻¹ * c m * Fc p m f' k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (-·) (-·) (by simp; omega) (by simp; omega) (by simp) (by simp) fun m _ => ?_
      have := hs.sy (-m)
      rw [neg_neg] at this
      rw [this, hz]; ring
    have ev := hs.ev
    rw [LK _ (mul_mem ht hk), LK _ hk, q]
    simp only [r, mul_left_comm _ (∏ c, (t.val c c : ℂ) ^ e' c), ← Finset.mul_sum, mul_assoc (∏ c, (t.val c c : ℂ) ^ e' c)]
    congr 1
    rcases s p.a with a | a <;> rcases s p.b with b | b <;>
      simp only [a, b, mul_one, one_mul, mul_neg, neg_mul, neg_neg, ng, ofReal_one, ofReal_neg, one_pow]
    · rfl
    · exact sm _ rfl
    · exact sm _ (by rw [neg_one_pow_congr (Nat.even_add.1 ev)])
    · rw [← pow_add, ev.neg_one_pow, one_mul]; rfl
  have sL : SmoothG (L f') := by
    have : L f' = ∑ t ∈ S, γ t • fun g => f' (rr p t.1 * g) := funext fun g => by simp [La]
    rw [this]
    exact (SmS ℝ _).sum_mem fun t _ => smoothG_smul _ (AutomorphicRepresentationsGL.Loc.smoothG_comp h.1 (θ := (rr p t.1 * ·)) fun a b =>
      ⟨fun x => ∑ c, (rr p t.1).val a c * x c b, by fun_prop, fun _ => rfl⟩)
  refine ⟨f, fP sL (Submodule.finiteDimensional_of_le (S₂ := W.map (LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ L))
    (Submodule.span_le.2 ?_)), fun m k hk => ?_, fun q m cm v k hk => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, rightTranslate_mem_span_translates f' k.2, funext fun x => by simp [La, rt, mul_assoc, LinearMap.funLeft]⟩
  · rw [Fc_congr_on_KK fK m hk, Fc]
    have (θ : ℝ) : L f' (rr p θ * k) = ∑ j ∈ Finset.Icc (-N) N, (2 * Real.pi : ℂ)⁻¹ * c j * Fc p j f' k * (E j θ * 1) := by
      rw [LK _ (mul_mem (planeRotation_mem_maximalCompactGL p θ) hk)]; simp only [Fc_rr_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [FI_sum_const_mul _ _ (fun j θ => E j θ * 1) fun j _ => (E_cont j).mul continuous_const]
    simp only [FI_E_mul (ψ := fun _ => 1), FI_const_one, sub_eq_zero, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq]
    split_ifs with a
    · have : (Real.pi : ℂ) ≠ 0 := by simp
      push_cast; field_simp
    · rw [hN m (by simp at a; rw [lt_abs]; omega) k hk, mul_zero]
  · rw [Fc_congr_on_KK fK m hk, Fc]
    simp only [La, ← mul_assoc, ← cm _ _]
    simp only [mul_assoc]
    rw [FI_sum_const_mul _ _ (fun (t : ℝ × (ℝ → ℂ)) θ => f' (rr q θ * (rr p t.1 * k))) fun t _ => sl_cont q h.1 _]
    exact Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (v _ (mul_mem (planeRotation_mem_maximalCompactGL p _) hk))
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {p : Adj n} {f f' : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ}
theorem par_van (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {m : ℤ} (o : Odd (m + (e p.a + e p.b : ℕ))) : Van p m f := fun g _ => by
  have ne := p.ne
  have t : (rr p Real.pi).val.BlockTriangular id := fun i j (l : j < i) => by
    rw [isRot_rr p]; simp [l.ne']
  have a := Fc_rr_mul p (f := f) m Real.pi g
  have b : Fc p m f (rr p Real.pi * g) = (-1) ^ (e p.a + e p.b) * Fc p m f g := by
    rw [Fc, Fc, ← FI_const_mul]; congr 1; funext θ
    rw [← mul_assoc, ← planeRotation_add, add_comm, planeRotation_add, mul_assoc, PR_apply_mul_of_mem_KK h (planeRotation_mem_maximalCompactGL p _) t,
      Finset.prod_eq_mul _ _ ne (fun c _ x => by rw [isRot_rr p]; simp [x.1, x.2]) (by simp) (by simp),
      isRot_rr p, isRot_rr p, pow_add]
    simp [ne, ne.symm]
  have c : E m Real.pi = (-1) ^ m := by rw [E, mul_assoc, exp_int_mul, exp_pi_mul_I]
  have d := o.neg_one_zpow (α := ℂ)
  rw [zpow_add₀ (by simp), zpow_natCast] at d
  rw [b, c] at a
  have q : ((-1 : ℂ) ^ (e p.a + e p.b)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ℂ) ^ (e p.a + e p.b) / 2 * a + Fc p m f g / 2 * d - Fc p m f g / 2 * q
theorem cau {A B : ℂ} (h : ‖A‖ ≠ ‖B‖) (A' B' : ℂ) (q j : ℕ) : ∀ m : ℤ, |m| + j ≤ q →
    CircleFourierIntegral m (fun θ => (A' * E 1 θ + B' * E (-1) θ) ^ j * ((A * E 1 θ + B * E (-1) θ) ^ (q + 1))⁻¹) = 0 := by
  have e1 := E_cont 1; have e2 := E_cont (-1)
  induction j with
  | zero => intro m hm; simpa [CircleFourierIntegral, E] using cauchy2 h (p := q) (m := m) (by simpa using hm)
  | succ j ih =>
    intro m hm
    have c : Continuous fun θ => (A' * E 1 θ + B' * E (-1) θ) ^ j * ((A * E 1 θ + B * E (-1) θ) ^ (q + 1))⁻¹ :=
      Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun θ => pow_ne_zero _ fun z => h (by
        have := congrArg norm (eq_neg_of_add_eq_zero_left z)
        simpa [E, norm_exp] using this))
    have := circleFourierIntegral_add (continuous_const (y := A').mul (e1.mul c)) (continuous_const (y := B').mul (e2.mul c)) m
    simp only [Pi.mul_def, FI_const_mul, FI_E_mul] at this
    rw [ih _ (by push_cast at hm; have := abs_sub m 1; simp at this; omega),
      ih _ (by push_cast at hm; have := abs_sub m (-1); simp at this; simp; omega)] at this
    rw [mul_zero, mul_zero, add_zero] at this
    rw [← this]; congr 1; funext θ; ring
theorem fac_mul (e u r) (x : ℝ) {y : ℝ} (h : 0 < y) :
    chR e u (x * y) * (‖x * y‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * r) =
      chR e u x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * r) * exp (Real.log y * (u + r)) := by
  have := (realCharHom e u).map_mul x y
  simp only [realCharHom_apply] at this
  rw [← fac e u r h, this, norm_mul, ofReal_mul, mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; ring
theorem rot_B (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {k : ℕ} (s : u p.a - u p.b = k) {b : G ℝ n} (hb : b.val.BlockTriangular id) :
    ∃ κ A B : ℂ, ‖A‖ ≠ ‖B‖ ∧ ∀ θ, ∃ (ψ ρ : ℝ), ρ ≠ 0 ∧ A * E 1 θ + B * E (-1) θ = ρ * E (-1) ψ ∧
      (starRingEnd ℂ B) * E 1 θ + (starRingEnd ℂ A) * E (-1) θ = ρ * E 1 ψ ∧
      ∀ g, f (rr p θ * (b * g)) = κ * ((ρ : ℂ) ^ (k + 1))⁻¹ * f (rr p ψ * g) := by
  have ne := p.ne
  have ba : b.val p.b p.a = 0 := hb p.lt
  have n1 := tri_ne hb p.a; have n2 := tri_ne hb p.b
  let w (c : Fin n) : ℝ := if c = p.a then b.val p.a p.a * b.val p.b p.b else if c = p.b then 1 else b.val c c
  refine ⟨∏ c, chR (e c) (u c) (w c) * (‖w c‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n c),
    (b.val p.b p.b - b.val p.a p.a + I * b.val p.a p.b) / 2, (b.val p.b p.b + b.val p.a p.a - I * b.val p.a p.b) / 2,
    fun e => ?_, fun θ => ?_⟩
  · have : normSq _ = normSq _ := (normSq_eq_norm_sq _).trans ((congrArg (· ^ 2) e).trans (normSq_eq_norm_sq _).symm)
    simp [normSq_apply] at this
    exact mul_ne_zero n1 n2 (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = -Real.sin θ * b.val p.a p.b + Real.cos θ * b.val p.b p.b := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -Real.sin θ * b.val p.a p.a := ⟨_, rfl⟩
  have sc := Real.sin_sq_add_cos_sq θ
  have z0 : (x + y * I : ℂ) ≠ 0 := fun z => by
    have := Complex.ext_iff.1 z
    simp at this
    have a : Real.sin θ = 0 := by simpa [hy, n1] using this.2
    have : Real.cos θ = 0 := by simpa [hx, a, n2] using this.1
    simp [a, this] at sc
  obtain ⟨ρ, φ, r0, cx, cy⟩ : ∃ ρ φ : ℝ, 0 < ρ ∧ x = ρ * Real.cos φ ∧ y = ρ * Real.sin φ := by
    have := norm_pos_iff.2 z0
    exact ⟨_, arg (x + y * I), this, by rw [cos_arg z0]; simp; field_simp, by rw [sin_arg]; simp; field_simp⟩
  have sc' := Real.sin_sq_add_cos_sq φ
  have E1 (t : ℝ) : E 1 t = Real.cos t + Real.sin t * I := by simp [E, exp_mul_I]
  have E2 (t : ℝ) : E (-1) t = Real.cos t - Real.sin t * I := by rw [E, exp_mul_I]; simp; ring
  have ex : (ρ : ℂ) * Real.cos φ = -Real.sin θ * b.val p.a p.b + Real.cos θ * b.val p.b p.b := by
    exact_mod_cast cx.symm.trans hx
  have ey : (ρ : ℂ) * Real.sin φ = -Real.sin θ * b.val p.a p.a := by exact_mod_cast cy.symm.trans hy
  have I2 := I_sq
  refine ⟨-φ, ρ, r0.ne', ?_, ?_, fun g => ?_⟩
  · rw [E1, E2, E2, Real.cos_neg, Real.sin_neg, ofReal_neg]; grind
  · simp only [map_div₀, map_add, map_sub, map_mul, conj_ofReal, conj_I, map_ofNat]
    rw [E1, E2, E1, Real.cos_neg, Real.sin_neg, ofReal_neg]; grind
  have ip : IsAdjacentParabolicShape p (rot p.a p.b θ * b.val * rot p.a p.b φ) := (IsAdjacentParabolicShape.l (fun i j l _ => hb l) θ).r φ
  have t : (rr p θ * b * rr p φ).val.BlockTriangular id := fun i j (l : j < i) => by
    by_cases q : i = p.b ∧ j = p.a
    · simp only [q.1, q.2, Units.val_mul, rr_val_eq_rot, rot_l, rot_r, ne, ne.symm, ba, if_true, if_false]; grind
    · exact ip i j l q
  have : rr p θ * (b * g) = rr p θ * b * rr p φ * (rr p (-φ) * g) := by rw [← planeRotation_inv]; group
  rw [this, h.2.2 _ _ t]; congr 1
  let v (c : Fin n) : ℝ := if c = p.a then ρ⁻¹ else if c = p.b then ρ else 1
  have d (c) : (rr p θ * b * rr p φ).val c c = w c * v c := by
    simp only [w, v, Units.val_mul, rr_val_eq_rot, rot_l, rot_r]
    split_ifs with a a
    · simp only [a, ba]; field_simp; grind
    · simp only [a, ba]; grind
    · simp
  simp only [d, ch]
  rw [Finset.prod_congr rfl fun c _ => fac_mul _ _ _ (w c) (y := v c) (by simp only [v]; split_ifs <;> positivity),
    Finset.prod_mul_distrib, ← exp_sum, sum_two p _ fun c a b => by simp [v, a, b]]
  congr 1
  rw [← exp_log (x := (ρ : ℂ)) (by simpa using r0.ne'), ← exp_nat_mul, ← exp_neg, ← ofReal_log r0.le]
  simp only [v, ne, ne.symm, if_true, if_false, Real.log_inv, rho_ab]
  congr 1; push_cast; linear_combination (-(Real.log ρ : ℂ)) * s
theorem van_G (h : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) {k : ℕ} (s : u p.a - u p.b = k) (o : Odd (k + (e p.a + e p.b)))
    (v : ∀ m : ℤ, |m| ≤ k → Van p m f) (m : ℤ) (hm : |m| ≤ k) (g) : Fc p m f g = 0 := by
  obtain ⟨b, g, hg, hb, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨κ, A, B, AB, r⟩ := rot_B h s hb
  obtain ⟨N, hN⟩ := van_big (p := p) h.1 h.2.1
  choose ψ ρ r0 r1 r2 r3 using r
  let J (l : ℤ) : ℕ := (l.natAbs - (k + 1)) / 2
  let Z (l : ℤ) (θ : ℝ) : ℂ := if 0 < l then (starRingEnd ℂ B * E 1 θ + starRingEnd ℂ A * E (-1) θ) ^ J l *
    ((A * E 1 θ + B * E (-1) θ) ^ (k + J l + 1))⁻¹ else (A * E 1 θ + B * E (-1) θ) ^ J l *
    ((starRingEnd ℂ B * E 1 θ + starRingEnd ℂ A * E (-1) θ) ^ (k + J l + 1))⁻¹
  have a (θ) : f (rr p θ * (b * g)) = ∑ l ∈ Finset.Icc (-N) N, κ * (2 * Real.pi : ℂ)⁻¹ * Fc p l f g * Z l θ := by
    rw [r3, eq_sum_FI_mul_E (sl_cont p h.1 g) (sl_per p f g) (Finset.Icc (-N) N)
      (fun l a => hN l (by simp at a; rw [lt_abs]; omega) g hg) (ψ θ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ * (_ * Fc p l f g * _) = _
    by_cases c : Fc p l f g = 0
    · simp [c]
    have c1 : (k : ℤ) < |l| := by by_contra! x; exact c (v l x g hg)
    have c2 : ¬ Odd (l + (e p.a + e p.b : ℕ)) := fun x => c (par_van h x g hg)
    rw [Int.odd_iff] at c2; rw [Nat.odd_iff] at o
    have n0 : (ρ θ : ℂ) ≠ 0 := by simpa using r0 θ
    have n1 : E 1 (ψ θ) ≠ 0 := exp_ne_zero _
    have i : E (-1) (ψ θ) = (E 1 (ψ θ))⁻¹ := by simp [E, Complex.exp_neg]
    have el : E l (ψ θ) = E 1 (ψ θ) ^ l := by simp [E, ← exp_int_mul, mul_assoc]
    simp only [Z, r1, r2, i, el]
    rw [lt_abs] at c1
    split_ifs with q
    · have q : l = ((J l + (k + J l + 1) : ℕ) : ℤ) := by simp only [J]; omega
      generalize J l = j at q ⊢
      rw [q, zpow_natCast]
      simp only [mul_pow, inv_pow]; field_simp; ring
    · have q : l = -((J l + (k + J l + 1) : ℕ) : ℤ) := by simp only [J]; omega
      generalize J l = j at q ⊢
      rw [q, _root_.zpow_neg, zpow_natCast]
      simp only [mul_pow, inv_pow]; field_simp; ring
  have e1 := E_cont 1; have e2 := E_cont (-1)
  have nz (θ) (k : ℤ) : (ρ θ : ℂ) * E k (ψ θ) ≠ 0 := mul_ne_zero (by simpa using r0 θ) (exp_ne_zero _)
  rw [Fc, funext a, FI_sum_const_mul _ _ Z fun l _ => ?_]
  · refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ ?_
    by_cases q : 0 < l <;> simp only [Z, q, if_true, if_false]
    · exact cau AB _ _ _ _ m (by push_cast; omega)
    · exact cau (by simpa using AB.symm) _ _ _ _ m (by push_cast; omega)
  · by_cases q : 0 < l <;> simp only [Z, q, if_true, if_false]
    · exact Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun θ => pow_ne_zero _ (r1 θ ▸ nz θ _))
    · exact Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun θ => pow_ne_zero _ (r2 θ ▸ nz θ _))
theorem four_iff {k : ℕ} : Four p.a p.b k f ↔ ∀ m : ℤ, |m| ≤ k → ∀ g, Fc p m f g = 0 :=
  ⟨fun h m a g => h _ (isRot_rr p) m g a, fun h r hr m g a => by
    simp only [fun θ => show r θ = rr p θ from Units.ext (rot_val p.ne (hr θ))]; exact h m a g⟩
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {p : Adj n} {f f' h : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {c : ℤ → ℂ}
theorem skew_K {Z : MM n} (h : Zᵀ = -Z) (t : ℝ) : matrixExpGL Z t ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have : (matrixExpGL Z t).valᴴ = (matrixExpGL Z (-t)).val := by
    rw [expG_val, expG_val, ← Matrix.exp_conjTranspose]; congr 1
    simp [conjTranspose_eq_transpose_of_trivial, h]
  rw [this, ← Units.val_mul, ← expG_add, neg_add_cancel, expG_zero, Units.val_one])
theorem split (p : Adj n) (X : MM n) {k : G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) : ∃ V Z : MM n, IsAdjacentParabolicShape p V ∧ (∀ t, matrixExpGL Z t ∈ MaximalCompactGL ℝ n) ∧
    X = (k⁻¹).val * V * k.val + Z := by
  let Y := k.val * X * (k⁻¹).val
  let L : MM n := of fun i j => if j < i ∧ ¬ (i = p.b ∧ j = p.a) then Y i j else 0
  refine ⟨Y - (L - Lᵀ), (k⁻¹).val * (L - Lᵀ) * (k⁻¹⁻¹).val, fun i j l q => ?_, fun t => ?_, ?_⟩
  · simp [L, l, l.not_gt]; rw [if_pos (not_and.1 q), sub_self]
  · rw [expG_conj]; exact mul_mem (mul_mem (inv_mem hk) (skew_K (by simp) t)) (inv_mem (inv_mem hk))
  · rw [inv_inv, ← add_mul, ← mul_add, sub_add_cancel]
    simp only [Y, ← mul_assoc, ← Units.val_mul, inv_mul_cancel]
    rw [mul_assoc, ← Units.val_mul]; simp
def d1 (c : ℤ → ℂ) (s s' : ℂ) (m : ℤ) : ℂ := c (m - 2) * (s - 1 + m) - c m * (s' - 1 + m)
def d2 (c : ℤ → ℂ) (s s' : ℂ) (m : ℤ) : ℂ := c (m + 2) * (s - 1 - m) - c m * (s' - 1 - m)
structure AdjacentExponentRelation (p : Adj n) (u u' : Fin n → ℂ) : Prop where
  off : ∀ c, c ≠ p.a → c ≠ p.b → u c = u' c
  sum : u p.a + u p.b = u' p.a + u' p.b
theorem gr_lie (hu : AdjacentExponentRelation p u u') (a' : f' ∈ PrincipalSeriesSubmodule₂ (ch e' u')) (a : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (b : SmoothG h) (X)
    (g : Gr p c f' f) (g' : Gr p c (lD X f') h) (m : ℤ)
    (h1 : d1 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m - 2) f')
    (h2 : d2 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m + 2) f') : Van p m (lD X f - h) := fun k hk => by
  obtain ⟨V, Z, hV, hZ, rfl⟩ := split p X hk
  have q {f : G ℝ n → ℂ} (s : SmoothG f) : Fc p m (lD ((k⁻¹).val * V * k.val + Z) f) k =
      Fc p m (lD ((k⁻¹).val * V * k.val) f) k + Fc p m (lD Z f) k := by
    rw [← Fc_add_of_smooth (smoothG_lieDerivative s _) (smoothG_lieDerivative s _)]; exact congrArg (Fc p m · k) ((lX s).map_add _ _)
  have z : Fc p m (lD Z f) k = c m * Fc p m (lD Z f') k := (hasDerivAt_Fc_mul_expG p a.1 m k Z).unique (by
    simp only [fun t => g m _ (mul_mem hk (hZ t))]; exact (hasDerivAt_Fc_mul_expG p a'.1 m k Z).const_mul _)
  rw [Fc_sub_of_smooth (smoothG_lieDerivative a.1 _) b, g' m k hk, q a.1, q a'.1, Fc_three_term_formula a hV, Fc_three_term_formula a' hV, z, g _ k hk, g _ k hk, g _ k hk,
    Lam_eq hu.off hu.sum]
  have e1 : d1 c (u p.a - u p.b) (u' p.a - u' p.b) m * Fc p (m - 2) f' k = 0 :=
    mul_eq_zero.2 (h1.imp id fun v => v k hk)
  have e2 : d2 c (u p.a - u p.b) (u' p.a - u' p.b) m * Fc p (m + 2) f' k = 0 :=
    mul_eq_zero.2 (h2.imp id fun v => v k hk)
  unfold d1 at e1; unfold d2 at e2
  linear_combination zp p V 1 * e1 + zp p V (-1) * e2
theorem gr_uniq {χ} (a : f ∈ PrincipalSeriesSubmodule₂ χ) (b : h ∈ PrincipalSeriesSubmodule₂ χ) (g : Gr p c f' f) (g' : Gr p c f' h) : f = h :=
  sub_eq_zero.1 (van_zero (p := p) (sub_mem a b) fun m k hk => by rw [Fc_sub_of_smooth a.1 b.1, g m k hk, g' m k hk, sub_self])
theorem gr_van (X : Ext ℝ) (hs : AdjacentFourierRelation p e e' c) (a' : f' ∈ PrincipalSeriesSubmodule₂ (ch e' u')) (a : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (g : Gr p c f' f) {q m}
    (cm : RotationsCommute q p) (v : Van q m f') : Van q m f := by
  obtain ⟨h, b, g', w⟩ := ex_Gr (u := u) X hs a'
  exact gr_uniq a b g g' ▸ w q m cm v
theorem AdjacentFourierRelation.inv (hs : AdjacentFourierRelation p e e' c) : AdjacentFourierRelation p e' e fun m => (c m)⁻¹ :=
  ⟨fun i a b => (hs.off i a b).symm, by have := hs.ev; grind, fun m => by
    rw [hs.sy, mul_inv, add_comm (e' _), ← inv_pow, inv_neg_one]⟩
abbrev Fn (n : ℕ) := G ℝ n → ℂ
theorem move (X : Ext ℝ) (hs : AdjacentFourierRelation p e e' c) (hu : AdjacentExponentRelation p u u') {P P' M : Submodule ℂ (Fn n)} (le : P ≤ PrincipalSeriesSubmodule₂ (ch e u))
    (le' : P' ≤ PrincipalSeriesSubmodule₂ (ch e' u')) (gk : IsGK P) (gk' : IsGK P')
    (hP : ∀ f' ∈ P', ∀ f ∈ PrincipalSeriesSubmodule₂ (ch e u), Gr p c f' f → f ∈ P)
    (hP' : ∀ f ∈ P, ∀ f' ∈ PrincipalSeriesSubmodule₂ (ch e' u'), Gr p (fun m => (c m)⁻¹) f f' → f' ∈ P')
    {T} (hT : IsGKModuleMap (MonoidHom.id _) P M T)
    (kill : ∀ f' ∈ P', ∀ h ∈ P, (∀ m, (d1 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m - 2) f') →
      (d2 c (u p.a - u p.b) (u' p.a - u' p.b) m = 0 ∨ Van p (m + 2) f') → Van p m h) → T h = 0) :
    ∃ T', IsGKModuleMap (MonoidHom.id _) P' M T' ∧ (∀ f' ∈ P', ∃ f ∈ P, Gr p c f' f ∧ T' f' = T f) ∧
      (∀ f ∈ P, (∀ m, c m = 0 → Van p m f) → ∃ f' ∈ P', T' f' = T f) ∧
      ((∀ h ∈ P, (∀ m, c m ≠ 0 → Van p m h) → T h = 0) → ∀ f ∈ P, ∃ f' ∈ P', T' f' = T f) := by
  choose N N1 N2 _ using fun x : P' => ex_Gr (u := u) X hs (le' x.2)
  let L : P' →ₗ[ℂ] Fn n :=
    { toFun := N
      map_add' := fun x y => gr_uniq (N1 _) (add_mem (N1 _) (N1 _)) (N2 _) fun m k hk => by
        rw [Fc_add_of_smooth (N1 _).1 (N1 _).1, N2 _ m k hk, N2 _ m k hk, Submodule.coe_add, Fc_add_of_smooth (le' x.2).1 (le' y.2).1, mul_add]
      map_smul' := fun a x => gr_uniq (N1 _) (Submodule.smul_mem _ _ (N1 _)) (N2 _) fun m k hk => by
        rw [Fc_const_smul, N2 _ m k hk, Submodule.coe_smul, Fc_const_smul, mul_left_comm]; rfl }
  obtain ⟨L', hL⟩ := L.exists_extend
  have a (f') (h : f' ∈ P') : L' f' = N ⟨f', h⟩ := LinearMap.congr_fun hL ⟨f', h⟩
  have b (f') (h : f' ∈ P') : L' f' ∈ P ∧ Gr p c f' (L' f') := by
    rw [a f' h]; exact ⟨hP _ h _ (N1 _) (N2 _), N2 _⟩
  have bk (f) (hf : f ∈ P) : ∃ f' ∈ P', ∀ m, ∀ k ∈ MaximalCompactGL ℝ n, Fc p m (L' f') k = c m * (c m)⁻¹ * Fc p m f k := by
    obtain ⟨f', a, g, -⟩ := ex_Gr (u := u') X hs.inv (le hf)
    have := hP' f hf f' a g
    exact ⟨f', this, fun m k hk => by rw [(b f' this).2 m k hk, g m k hk, mul_assoc]⟩
  refine ⟨T ∘ₗ L', fun f' h => ⟨(hT _ (b f' h).1).1, fun k hk => ?_, fun Y g => ?_⟩,
    fun f' h => ⟨_, (b f' h).1, (b f' h).2, rfl⟩, fun f hf v => ?_, fun k0 f hf => ?_⟩
  · have h' := (gk' f' h).2.2.1 k hk
    have : L' (rt k f') = rt k (L' f') := gr_uniq (le (b _ h').1) (rightTranslate_mem_principalSeriesKFinite (le (b _ h).1) hk) (b _ h').2 fun m x hx => by
      simpa only [Fc, rt, mul_assoc] using (b _ h).2 m _ (mul_mem hx hk)
    rw [LinearMap.comp_apply, this]; exact (hT _ (b f' h).1).2.1 k hk
  · have h' := (gk' f' h).2.2.2 Y
    have := kill f' h _ (sub_mem ((gk _ (b _ h).1).2.2.2 Y) (b _ h').1)
      (gr_lie hu (le' h) (le (b _ h).1) (le (b _ h').1).1 Y (b _ h).2 (b _ h').2)
    rw [map_sub, sub_eq_zero] at this
    simp only [LinearMap.comp_apply, ← this]
    exact (hT _ (b f' h).1).2.2 Y g
  · obtain ⟨f', a, g⟩ := bk f hf
    refine ⟨f', a, congrArg T (sub_eq_zero.1 (van_zero (p := p) (le (sub_mem (b _ a).1 hf)) fun m k hk => ?_))⟩
    rw [Fc_sub_of_smooth (le (b _ a).1).1 (le hf).1, g m k hk]
    by_cases z : c m = 0
    · simp [v m z k hk]
    · simp [z]
  · obtain ⟨f', a, g⟩ := bk f hf
    refine ⟨f', a, sub_eq_zero.1 ((map_sub T _ _).symm.trans (k0 _ (sub_mem (b _ a).1 hf) fun m z k hk => ?_))⟩
    rw [Fc_sub_of_smooth (le (b _ a).1).1 (le hf).1, g m k hk]; simp [z]
def cc (ε : ℕ) (d : ℕ → ℂ) (m : ℤ) : ℂ := (if Even ε then 1 else (m.sign : ℂ)) * d m.natAbs
theorem coeff_neg_eq_sign_mul (ε d m) : cc ε d (-m) = (-1) ^ ε * cc ε d m := by
  by_cases h : Even ε
  · simp [cc, h]
  · simp [cc, h, (Nat.not_even_iff_odd.1 h).neg_one_pow]
theorem cc_ne {ε : ℕ} {d} {m : ℤ} (h : Even (m + ε)) (a : d m.natAbs ≠ 0) : cc ε d m ≠ 0 := mul_ne_zero (by
  split_ifs with e
  · simp
  · have : m ≠ 0 := by rintro rfl; simp at h; exact e h
    simpa using this) a
theorem cc_d1 {ε : ℕ} {d} {s : ℂ} {m : ℤ} (h : Even (m + ε))
    (r : ∀ j : ℕ, |m - 1| = j + 1 → d (j + 2) * (j + 1 - s) = d j * (j + 1 + s)) : d1 (cc ε d) s (-s) m = 0 := by
  rw [Int.even_iff] at h
  have ev := Nat.even_iff (n := ε)
  rcases lt_trichotomy m 1 with l | rfl | l
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -j := ⟨m.natAbs, by omega⟩
    have := r j (by rw [abs_of_neg (by omega)]; ring)
    have a : (-(j : ℤ) - 2).natAbs = j + 2 := by omega
    simp only [d1, cc, a, Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs with e
    · push_cast; linear_combination -this
    · rw [ev] at e
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
      push_cast; linear_combination this
  · simp [d1, cc, show ¬ Even ε by rw [ev]; omega]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 2 := ⟨(m - 2).natAbs, by omega⟩
    have := r j (by rw [abs_of_pos (by omega)]; ring)
    have a : ((j : ℤ) + 2).natAbs = j + 2 := by omega
    simp only [d1, cc, a, add_sub_cancel_right, Int.natAbs_natCast]
    split_ifs with e
    · push_cast; linear_combination -this
    · rw [ev] at e
      rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
      push_cast; linear_combination -this
theorem d2_d1 (c s m) : d2 c s (-s) m = d1 c s (-s) (m + 2) := by simp [d1, d2]; ring
open Classical in
def DD (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | j + 2 => DD s j * if j + 1 + s = 0 then 1 else (j + 1 + s) / (j + 1 - s)
theorem DD_add_two_mul {s : ℂ} {j : ℕ} (a : j + 1 + s ≠ 0) (b : j + 1 - s ≠ 0) :
    DD s (j + 2) * (j + 1 - s) = DD s j * (j + 1 + s) := by rw [DD, if_neg a]; field_simp
theorem stepTwoProduct_ne_zero {s : ℂ} {ε : ℕ} (b : ∀ j : ℕ, Even (j + ε) → j + 1 - s ≠ 0) : ∀ j, Even (j + ε) → DD s j ≠ 0
  | 0, _ => one_ne_zero
  | 1, _ => one_ne_zero
  | j + 2, h => by
    have : Even (j + ε) := by grind
    rw [DD]; refine mul_ne_zero (stepTwoProduct_ne_zero b j this) ?_
    split_ifs with e
    · simp
    · exact div_ne_zero e (b j this)
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {p : Adj n} {f f' h : G ℝ n → ℂ} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {M : Submodule ℂ (Fn n)}
  {T : Fn n →ₗ[ℂ] Fn n} {k : ℕ}
structure Sw {α : Type} (p : Adj n) (e e' : Fin n → α) : Prop where
  off : ∀ c, c ≠ p.a → c ≠ p.b → e c = e' c
  a : e' p.a = e p.b
  b : e' p.b = e p.a
theorem Sw.sy (h : Sw p e e') (d) : AdjacentFourierRelation p e e' (cc (e p.b + e' p.b) d) := ⟨h.off, by rw [h.a, h.b]; grind, coeff_neg_eq_sign_mul _ _⟩
theorem Sw.su (h : Sw p u u') : AdjacentExponentRelation p u u' := ⟨h.off, by rw [h.a, h.b, add_comm]⟩
theorem Sw.neg (h : Sw p u u') : u' p.a - u' p.b = -(u p.a - u p.b) := by rw [h.a, h.b, neg_sub]
theorem isGK_PR {χ : Fin n → ℝ → ℂ} : IsGK (PrincipalSeriesSubmodule₂ χ) := span_principalSeriesKFinite χ ▸ isGK_span_prin
theorem van_par (a : h ∈ PrincipalSeriesSubmodule₂ (ch e u)) {m : ℤ} (b : Even (m + (e p.a + e p.b : ℕ)) → Van p m h) : Van p m h :=
  (Int.even_or_odd _).elim b (par_van a)
def Kill (q : Adj n) (k : ℕ) (P : Submodule ℂ (Fn n)) (T : Fn n →ₗ[ℂ] Fn n) : Prop :=
  ∀ h ∈ P, (∀ m : ℤ, k < |m| → Van q m h) → T h = 0
theorem R1 (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (l : ¬ IsLinkedParameterPair (u p.a) (u p.b) (e p.a + e p.b))
    (H : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e u)) M) : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e' u')) M := by
  obtain ⟨T, hT, f, hf, f0⟩ := H
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  have a (j : ℕ) (h : Even (j + (e p.a + e p.b))) : j + 1 - (u p.a - u p.b) ≠ 0 := fun z =>
    l ⟨j + 1, by omega, by push_cast; linear_combination -z, by grind⟩
  have b (j : ℕ) (h : Even (j + (e p.a + e p.b))) : j + 1 + (u p.a - u p.b) ≠ 0 := fun z =>
    l ⟨-(j + 1), by omega, by push_cast; linear_combination z, by grind⟩
  have d (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) := cc_d1 (d := DD (u p.a - u p.b)) h fun j q =>
    DD_add_two_mul (b j (by grind)) (a j (by grind))
  obtain ⟨T', t, -, -, s⟩ := move X (se.sy (DD (u p.a - u p.b))) su.su le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => by
      rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, ε, d m q]
      · rw [su.neg, ε, d2_d1, d _ (by grind)]
  obtain ⟨f', a', b'⟩ := s (fun h hh v => by
    rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (ε ▸ cc_ne q (stepTwoProduct_ne_zero a _ (by grind))), map_zero]) f hf
  exact ⟨T', t, f', a', b' ▸ f0⟩
theorem asc_ne (s : u p.a - u p.b = -k) (j : ℕ) : j + 1 - (u p.a - u p.b) ≠ 0 := by
  rw [s, sub_neg_eq_add]; norm_cast; omega
theorem asc_rel (s : u p.a - u p.b = -k) {j : ℕ} (h : j + 1 ≠ k) : DD (u p.a - u p.b) (j + 2) * (j + 1 - (u p.a - u p.b)) =
    DD (u p.a - u p.b) j * (j + 1 + (u p.a - u p.b)) :=
  DD_add_two_mul (by rw [s, ← sub_eq_add_neg, sub_ne_zero]; exact_mod_cast h) (asc_ne s j)
theorem R2 (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (s : u p.a - u p.b = -k) (o : Odd (k + (e p.a + e p.b)))
    (hT : IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e u)) M T) :
    Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e' u')) M ∨ Kill p k (PrincipalSeriesSubmodule₂ (ch e u)) T := by
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  let D (j : ℕ) := if j ≤ k then DD (u p.a - u p.b) j else 0
  have d (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) := cc_d1 (d := D) (s := u p.a - u p.b) h fun j q => by
    simp only [D]
    split_ifs with a b b
    · exact asc_rel s (by omega)
    · omega
    · obtain rfl : k = j + 1 := by grind
      simp [s]
    · simp
  obtain ⟨T', t, -, s', -⟩ := move X (se.sy D) su.su le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => by
      rw [van_zero (p := p) hh fun m => van_par hh fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, ε, d m q]
      · rw [su.neg, ε, d2_d1, d _ (by grind)]
  refine or_iff_not_imp_left.2 fun c h hh v => by_contra fun z => ?_
  obtain ⟨f', a', b'⟩ := s' h hh fun m z => van_par hh fun q => v m (by_contra fun w =>
    cc_ne q (by simp only [D]; rw [if_pos (by grind)]; exact stepTwoProduct_ne_zero (ε := m.natAbs) (fun j _ => asc_ne s j) _ ⟨_, rfl⟩) (ε ▸ z))
  exact c ⟨T', t, f', a', b' ▸ z⟩
theorem flip (X : Ext ℝ) (off : ∀ c, c ≠ p.a → c ≠ p.b → e c = e' c) (ea : e' p.a = e p.a + 1) (eb : e' p.b = e p.b + 1)
    (s : u p.a - u p.b = -k) (o : Odd (k + (e p.a + e p.b))) (hT : IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e u)) M T)
    (K : Kill p k (PrincipalSeriesSubmodule₂ (ch e u)) T) (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) (f0 : T f ≠ 0) : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e' u)) M := by
  let c (m : ℤ) : ℂ := if k < m then 1 else if m < -k then -1 else 0
  obtain ⟨T', t, -, -, s'⟩ := move (c := c) (p := p) (u' := u) (e' := e') X ⟨off, by rw [ea, eb]; grind, fun m => by
    rw [eb, Odd.neg_one_pow (by grind)]; simp only [c]; split_ifs <;> first | omega | simp⟩
    ⟨fun _ _ _ => rfl, rfl⟩ le_rfl le_rfl isGK_PR isGK_PR (fun _ _ _ a _ => a)
    (fun _ _ _ a _ => a) hT fun f' _ h hh v => K h hh fun m l => van_par hh fun q => v m (.inl (by
      by_cases z : m = k + 1
      · simp [d1, s, z]
      · simp only [d1, c]; split_ifs <;> grind)) (.inl (by
      by_cases z : m = -k - 1
      · simp [d2, s, z]
      · simp only [d2, c]; split_ifs <;> grind))
  obtain ⟨f', a', b'⟩ := s' (fun h hh v => K h hh fun m l => v m (by
    simp only [c]; split_ifs <;> grind)) f hf
  exact ⟨T', t, f', a', b' ▸ f0⟩
def PD (e : Fin n → ℕ) (u : Fin n → ℂ) (D : Set (Adj n)) (κ : Adj n → ℕ) : Submodule ℂ (Fn n) where
  carrier := {f | f ∈ PrincipalSeriesSubmodule₂ (ch e u) ∧ ∀ q ∈ D, ∀ m : ℤ, |m| ≤ κ q → Van q m f}
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ _ _ => by simp [Fc, CircleFourierIntegral]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun q x m y k z => by rw [Fc_add_of_smooth a.1.1 b.1.1, a.2 q x m y k z, b.2 q x m y k z, add_zero]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun q x m y k z => by rw [Fc_const_smul, a.2 q x m y k z, mul_zero]⟩
def Good (e : Fin n → ℕ) (u : Fin n → ℂ) (D : Set (Adj n)) (κ : Adj n → ℕ) : Prop :=
  ∀ q ∈ D, u q.a - u q.b = κ q ∧ Odd (κ q + (e q.a + e q.b))
variable {D : Set (Adj n)} {κ : Adj n → ℕ}
theorem mem_PD_iff (g : Good e u D κ) : f ∈ PD e u D κ ↔ f ∈ PrincipalSeriesSubmodule₂ (ch e u) ∧ ∀ q ∈ D, Four q.a q.b (κ q) f :=
  and_congr_right fun h => forall₂_congr fun q a => ⟨fun v => four_iff.2 (van_G h (g q a).1 (g q a).2 v),
    fun v m x k _ => four_iff.1 v m x k⟩
theorem isGK_PD (g : Good e u D κ) : IsGK (PD e u D κ) := fun f h => ⟨h.1.1, h.1.2.1,
  fun k hk => ⟨rightTranslate_mem_principalSeriesKFinite h.1 hk, fun q a m b x hx => by
    simpa only [Fc, rt, mul_assoc] using h.2 q a m b _ (mul_mem hx hk)⟩,
  fun X => (mem_PD_iff g).2 ⟨lie_lD_mem_prin h.1 X, fun q a => four_lie h.1.1 (((mem_PD_iff g).1 h).2 q a) X⟩⟩
theorem conv (X : Ext ℝ) (se : Sw p e e') (su : Sw p u u') (s : u p.a - u p.b = -κ p) (o : Odd (κ p + (e p.a + e p.b)))
    (k0 : 0 < κ p) (g : Good e u D κ) (g' : Good e' u' (insert p D) κ) (cm : ∀ q ∈ D, RotationsCommute q p)
    (hT : IsGKModuleMap (MonoidHom.id _) (PD e u D κ) M T) (K : Kill p (κ p) (PD e u D κ) T) (hf : f ∈ PD e u D κ) (f0 : T f ≠ 0) :
    ∃ T', IsGKModuleMap (MonoidHom.id _) (PD e' u' (insert p D) κ) M T' ∧ (∃ f ∈ PD e' u' (insert p D) κ, T' f ≠ 0) ∧
      ∀ q k, RotationsCommute q p → Kill q k (PD e u D κ) T → Kill q k (PD e' u' (insert p D) κ) T' := by
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  let d (j : ℕ) := if j ≤ κ p then 0 else DD (u p.a - u p.b) j
  have hd (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) (x : |m - 1| ≠ κ p) :=
    cc_d1 (d := d) (s := u p.a - u p.b) h fun j q => by
      simp only [d]
      split_ifs with a b b
      · simp
      · omega
      · grind
      · exact asc_rel s (by omega)
  obtain ⟨T', t, s1, -, s2⟩ := move X (se.sy d) su.su (P := PD e u D κ) (P' := PD e' u' (insert p D) κ) (fun _ a => a.1)
    (fun _ a => a.1) (isGK_PD g) (isGK_PD g')
    (fun f' a f b G => ⟨b, fun q x m y => gr_van X (se.sy d) a.1 b G (cm q x) (a.2 q (.inr x) m y)⟩)
    (fun f a f' b G => ⟨b, fun q x m y => x.elim (by
      rintro rfl k hk; rw [G m k hk]; simp [cc, d, show m.natAbs ≤ κ q by grind])
      fun x => gr_van X (se.sy d).inv a.1 b G (cm q x) (a.2 q x m y)⟩) hT
    fun f' a h hh v => K h hh fun m l => van_par hh.1 fun q => v m (by
      by_cases z : m = κ p + 1
      · exact .inr (a.2 p (.inl rfl) _ (by grind))
      · left; rw [su.neg, ε, hd m q (by grind)]) (by
      by_cases z : m = -κ p - 1
      · exact .inr (a.2 p (.inl rfl) _ (by grind))
      · left; rw [su.neg, ε, d2_d1, hd _ (by grind) (by grind)])
  obtain ⟨f', a', b'⟩ := s2 (fun h hh v => K h hh fun m l => van_par hh.1 fun q => v m (ε ▸ cc_ne q (by
    simp only [d]; rw [if_neg (by grind)]; exact stepTwoProduct_ne_zero (ε := m.natAbs) (fun j _ => asc_ne s j) _ ⟨_, rfl⟩))) f hf
  refine ⟨T', t, ⟨f', a', b' ▸ f0⟩, fun q k c K h hh v => ?_⟩
  obtain ⟨f, a, G, b⟩ := s1 h hh
  exact b ▸ K f a fun m l => gr_van X (se.sy d) hh.1 a.1 G c (v m l)
def AdjacentPairsDisjoint (p q : Adj n) : Prop := p.a ≠ q.a ∧ p.a ≠ q.b ∧ p.b ≠ q.a ∧ p.b ≠ q.b
theorem AdjacentPairsDisjoint.cm {p q : Adj n} (h : AdjacentPairsDisjoint p q) : RotationsCommute p q := fun s t => Units.ext (by
  ext i j
  have := p.ne; have := q.ne; obtain ⟨_, _, _, _⟩ := h
  rw [Units.val_mul, Units.val_mul, rr_val_eq_rot p, rot_l, rot_r]
  simp only [isRot_rr q t _ _]; grind)
theorem conv_all (X : Ext ℝ) (A : Set (Adj n)) (k0 : ∀ p, 0 < κ p) (dj : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → AdjacentPairsDisjoint p q)
    (s : ∀ p ∈ A, u p.a - u p.b = -κ p ∧ Odd (κ p + (e p.a + e p.b)))
    (hT : IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e u)) M T) (K : ∀ p ∈ A, Kill p (κ p) (PrincipalSeriesSubmodule₂ (ch e u)) T) (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u))
    (f0 : T f ≠ 0) (D : Set (Adj n)) (fin : D.Finite) : D ⊆ A → ∃ σ : Fin n → Fin n,
      (∀ p ∈ D, σ p.a = p.b ∧ σ p.b = p.a) ∧ (∀ c, (∀ p ∈ D, c ≠ p.a ∧ c ≠ p.b) → σ c = c) ∧
      ∃ T', IsGKModuleMap (MonoidHom.id _) (PD (e ∘ σ) (u ∘ σ) D κ) M T' ∧ (∃ f ∈ PD (e ∘ σ) (u ∘ σ) D κ, T' f ≠ 0) ∧
        ∀ q ∈ A, q ∉ D → Kill q (κ q) (PD (e ∘ σ) (u ∘ σ) D κ) T' := by
  have gd {D σ} (sub : D ⊆ A) (a : ∀ p ∈ D, σ p.a = p.b ∧ σ p.b = p.a) : Good (e ∘ σ) (u ∘ σ) D κ := fun q x => by
    simp only [Function.comp, a q x]
    exact ⟨by linear_combination -(s q (sub x)).1, add_comm (e q.a) _ ▸ (s q (sub x)).2⟩
  induction D, fin using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨id, by simp, by simp, T, fun f a => hT f a.1, ⟨f, ⟨hf, by simp⟩, f0⟩,
      fun q a _ h b => K q a h b.1⟩
  | @insert p D np _ ih =>
    intro sub
    have sub' : D ⊆ A := fun x a => sub (.inr a)
    have pA : p ∈ A := sub (.inl rfl)
    obtain ⟨σ, a, b, T', t, ⟨f', c, d⟩, K'⟩ := ih sub'
    have j (q) (x : q ∈ D) : AdjacentPairsDisjoint q p := dj q (sub' x) p pA fun z => np (z ▸ x)
    have sa := b p.a fun q x => ⟨(j q x).1.symm, (j q x).2.2.1.symm⟩
    have sb := b p.b fun q x => ⟨(j q x).2.1.symm, (j q x).2.2.2.symm⟩
    have a' : ∀ q ∈ insert p D, (σ ∘ Equiv.swap p.a p.b) q.a = q.b ∧ (σ ∘ Equiv.swap p.a p.b) q.b = q.a := by
      rintro q (rfl | x)
      · simp [sa, sb]
      · obtain ⟨j1, j2, j3, j4⟩ := j q x
        simp [Equiv.swap_apply_of_ne_of_ne, a q x, *]
    have sw {α : Type} (v : Fin n → α) : Sw p (v ∘ σ) (v ∘ σ ∘ Equiv.swap p.a p.b) :=
      ⟨fun c x y => by simp [Equiv.swap_apply_of_ne_of_ne x y], by simp, by simp⟩
    obtain ⟨T₂, t₂, z, K₂⟩ := conv X (sw e) (sw u) (by simpa [sa, sb] using (s p pA).1) (by simpa [sa, sb] using (s p pA).2)
      (k0 p) (gd sub' a) (gd sub a') (fun q x => (j q x).cm) t (K' p pA np) c d
    refine ⟨σ ∘ Equiv.swap p.a p.b, a', fun c x => ?_, T₂, t₂, z, fun q x y =>
      K₂ q _ (dj q x p pA fun z => y (.inl z)).cm (K' q x fun z => y (.inr z))⟩
    rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (x p (.inl rfl)).1 (x p (.inl rfl)).2, b c fun q y => x q (.inr y)]
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
variable {M : Submodule ℂ (Fn n)}
def adj (a : ℕ) (h : a + 1 < n) : Adj n := ⟨⟨a, by omega⟩, ⟨a + 1, h⟩, rfl⟩
theorem isAdjacentSwap_swap {α : Type} {a} (h : a + 1 < n) (v : ℕ → α) : Sw (adj a h) (fun i => v i) fun i => sw a v i :=
  ⟨fun c x y => (sw_apply_of_ne_of_ne _ (fun z => x (Fin.ext z)) fun z => y (Fin.ext z)).symm, sw_apply_left _ rfl, sw_apply_right _ rfl⟩
abbrev RealPrincipalSeriesOfSeq (n : ℕ) (u : ℕ → ℂ) (e : ℕ → ℕ) := PrincipalSeriesSubmodule₂ (ch (n := n) (fun i => e i) fun i => u i)
theorem exists_sub_eq_neg_of_isLinkedParameterPair {x y : ℂ} {e} (h : IsLinkedParameterPair x y e) (l : x.re ≤ y.re) : ∃ k : ℕ+, x - y = -(k : ℕ) ∧ Odd (k + e) := by
  obtain ⟨k, a, b, c⟩ := h
  have : (k : ℝ) ≤ 0 := by have := congrArg re b; simp at this; linarith
  have : k ≤ 0 := by exact_mod_cast this
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -j := ⟨k.natAbs, by omega⟩
  exact ⟨⟨j, by omega⟩, by simpa using b, by show Odd (j + e); grind⟩
def Asc (n : ℕ) (u : ℕ → ℂ) (a : ℕ) : Prop := a + 1 < n ∧ (u a).re < (u (a + 1)).re
open Classical in
def cen (n : ℕ) (u : ℕ → ℂ) (i : ℕ) : ℝ := if Asc n u i then ((u i).re + (u (i + 1)).re) / 2
  else if ∃ a, i = a + 1 ∧ Asc n u a then ((u (i - 1)).re + (u i).re) / 2 else (u i).re
theorem ex_max (X : Ext ℝ) {e₀ : Fin n → ℕ} {u₀ : Fin n → ℂ} (H : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e₀ u₀)) M) :
    ∃ (u : ℕ → ℂ) (e : ℕ → ℕ) (κ : ℕ → ℕ+) (T : _), IsGKModuleMap (MonoidHom.id _) (RealPrincipalSeriesOfSeq n u e) M T ∧ (∃ f ∈ RealPrincipalSeriesOfSeq n u e, T f ≠ 0) ∧
      (∀ a, Asc n u a → ¬ Asc n u (a + 1)) ∧ (∀ i j, i ≤ j → j < n → cen n u j ≤ cen n u i) ∧
      ∀ a (h : Asc n u a), u a - u (a + 1) = -(κ a : ℕ) ∧ Odd (κ a + (e a + e (a + 1))) ∧
        Kill (adj a h.1) (κ a) (RealPrincipalSeriesOfSeq n u e) T := by
  let S (u : ℕ → ℂ) (e : ℕ → ℕ) := Maps (MonoidHom.id _) (RealPrincipalSeriesOfSeq n u e) M ∧ ∀ i < n, u i ∈ Set.range u₀
  have o {u : ℕ → ℂ} {a} (h : a + 1 < n) (s : ∀ i < n, u i ∈ Set.range u₀) : ∀ i < n, sw a u i ∈ Set.range u₀ :=
    fun i l => by unfold sw; split_ifs <;> exact s _ (by omega)
  have r1 (u e a) (h : a + 1 < n) (s : S u e) (l : ¬ IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))) : S (sw a u) (sw a e) :=
    ⟨R1 X (isAdjacentSwap_swap h e) (isAdjacentSwap_swap h u) l s.1, o h s.2⟩
  have Gm : Game n S := ⟨r1, fun u e a h s l => by
    by_cases c : IsLinkedParameterPair (u a) (u (a + 1)) (e a + e (a + 1))
    swap; · exact .inl (r1 u e a h s c)
    obtain ⟨k, b, c⟩ := exists_sub_eq_neg_of_isLinkedParameterPair c l
    obtain ⟨T, t, f, hf, f0⟩ := s.1
    exact (R2 X (isAdjacentSwap_swap h e) (isAdjacentSwap_swap h u) b c t).imp (⟨·, o h s.2⟩) fun K => ⟨flip (p := adj a h) X
      (fun c x y => (fl_apply_of_ne _ (fun z => x (Fin.ext z)) fun z => y (Fin.ext z)).symm) (fl_apply_of_eq _ (.inl rfl)) (fl_apply_of_eq _ (.inr rfl))
      b c t K hf f0, s.2⟩⟩
  have fin : (pot n '' {u | ∃ e, S u e}).Finite :=
    ((Set.Finite.pi' fun _ : Fin n => Set.finite_range u₀).image fun v => -∑ i : Fin n, ((i : ℕ) : ℝ) * (v i).re).subset (by
      rintro _ ⟨u, ⟨e, s⟩, rfl⟩
      exact ⟨fun i => u i, fun i => s.2 i i.2, by rw [pot, Finset.sum_range]⟩)
  obtain ⟨_, ⟨u, s, rfl⟩, mx⟩ := fin.exists_maximal ⟨_, fun i => if h : i < n then u₀ ⟨i, h⟩ else 0,
    ⟨fun i => if h : i < n then e₀ ⟨i, h⟩ else 0, by simpa [RealPrincipalSeriesOfSeq] using H, fun i l => by simp [l]⟩, rfl⟩
  replace mx (v) (h : ∃ e, S v e) : pot n v ≤ pot n u := (le_total _ _).elim id (mx ⟨v, h, rfl⟩)
  have na (a) (h : Asc n u a) (h' : Asc n u (a + 1)) : False := (Gm.two s mx h'.1 h.2).not_gt h'.2
  obtain ⟨e, s'⟩ := id s
  obtain ⟨T, t, z⟩ := s'.1
  have nw (a) (h : Asc n u a) (e) : ¬ S (sw a u) e := fun c => by
    have := mx _ ⟨_, c⟩; rw [pot_sw_eq_add_sub h.1] at this; linarith [h.2]
  have (a : ℕ) : ∃ k : ℕ+, ∀ h : Asc n u a, u a - u (a + 1) = -(k : ℕ) ∧ Odd (k + (e a + e (a + 1))) ∧
      Kill (adj a h.1) k (RealPrincipalSeriesOfSeq n u e) T := by
    by_cases h : Asc n u a
    swap; · exact ⟨1, fun x => absurd x h⟩
    obtain ⟨k, b, c⟩ := exists_sub_eq_neg_of_isLinkedParameterPair (by_contra fun c => nw a h _ (r1 u e a h.1 s' c)) h.2.le
    exact ⟨k, fun _ => ⟨b, c, (R2 X (isAdjacentSwap_swap h.1 e) (isAdjacentSwap_swap h.1 u) b c t).resolve_left fun m => nw a h _ ⟨m, o h.1 s'.2⟩⟩⟩
  choose κ hκ using this
  refine ⟨u, e, κ, T, t, z, na, fun i j l => ?_, hκ⟩
  induction j, l using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    refine fun l => le_trans ?_ (ih (by omega))
    have w : (∃ a, j + 1 = a + 1 ∧ Asc n u a) ↔ Asc n u j := by simp
    simp only [cen, Nat.add_sub_cancel]
    by_cases a : Asc n u j
    · rw [if_neg (na j a), if_pos a, if_pos (w.2 a)]
    have a' : (u (j + 1)).re ≤ (u j).re := by by_contra! c; exact a ⟨l, c⟩
    rw [if_neg a, if_neg (mt w.1 a)]
    split_ifs with b c c
    · obtain ⟨j, rfl, c⟩ := c
      have := Gm.c22 s mx b.1 c.2 b.2
      simp only [Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]; linarith
    · have := Gm.c12 s mx b.1 b.2
      simp only [add_assoc, Nat.reduceAdd]; linarith
    · obtain ⟨j, rfl, c⟩ := c
      have := Gm.c21 s mx l c.2
      simp only [Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]; linarith
    · exact a'
open Classical in
def bl (A : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if A i then bl A i else bl A i + 1
variable {A : ℕ → Prop}
theorem blockIndex_monotone : Monotone (bl A) := monotone_nat_of_le_succ fun i => by rw [bl]; split_ifs <;> omega
theorem eq_succ_of_blockIndex_eq (na : ∀ a, A a → ¬ A (a + 1)) {i j} (l : i < j) (e : bl A i = bl A j) : j = i + 1 ∧ A i := by
  have h1 := blockIndex_monotone (A := A) (show i + 1 ≤ j from l)
  have a : A i := by by_contra c; rw [bl, if_neg c] at h1; omega
  refine ⟨by_contra fun c => ?_, a⟩
  have h2 := blockIndex_monotone (A := A) (show i + 1 + 1 ≤ j by omega)
  rw [bl, if_neg (na i a), bl, if_pos a] at h2; omega
theorem exists_blockIndex_eq : ∀ N j, j < bl A N → ∃ i < N, bl A i = j
  | 0, _, h => absurd h (by simp [bl])
  | N + 1, j, h => by
    by_cases c : j < bl A N
    · obtain ⟨i, a, b⟩ := exists_blockIndex_eq N j c; exact ⟨i, by omega, b⟩
    · exact ⟨N, by omega, by rw [bl] at h; split_ifs at h <;> omega⟩
theorem ex_blocks (na : ∀ a, A a → ¬ A (a + 1)) (lt : ∀ a, A a → a + 1 < n) : ∃ (β : SymplecticTransfer.Blocks n) (rep : Fin β.r → ℕ),
    (∀ j, rep j < n) ∧ Monotone rep ∧ (∀ j a, rep j = a + 1 → ¬ A a) ∧
      ∀ (x : Fin n) j, β.blk x = j ↔ x = rep j ∨ A (rep j) ∧ x = rep j + 1 := by
  have b (x : Fin n) : bl A x < bl A n := lt_of_le_of_ne (blockIndex_monotone x.2.le) fun e => by
    have := eq_succ_of_blockIndex_eq na x.2 e; have := lt _ this.2; omega
  have (j : Fin (bl A n)) : ∃ i < n, bl A i = j ∧ ∀ a, i = a + 1 → ¬ A a := by
    obtain ⟨i, a, b⟩ := exists_blockIndex_eq n j j.2
    by_cases c : ∃ a, i = a + 1 ∧ A a
    · obtain ⟨i, rfl, c⟩ := c
      exact ⟨i, by omega, by rwa [bl, if_pos c] at b, fun a e h => na a h (e ▸ c)⟩
    · exact ⟨i, a, b, fun a e h => c ⟨a, e, h⟩⟩
  choose r r1 r2 r3 using this
  refine ⟨⟨bl A n, fun x => ⟨bl A x, b x⟩, fun _ _ h => blockIndex_monotone h, fun j => ⟨⟨r j, r1 j⟩, Fin.ext (r2 j)⟩⟩, r, r1,
    fun i j l => by_contra fun c => ?_, r3, fun x j => ?_⟩
  · have := blockIndex_monotone (A := A) (not_le.1 c).le
    rw [r2, r2] at this
    exact c (le_antisymm l this ▸ le_rfl)
  · rw [Fin.ext_iff]
    change bl A x = _ ↔ _
    rw [← r2]
    refine ⟨fun e => ?_, fun e => e.elim (congrArg _) fun e => by rw [e.2, bl, if_pos e.1]⟩
    rcases lt_trichotomy x.1 (r j) with l | l | l
    · exact absurd (eq_succ_of_blockIndex_eq na l e).2 (r3 j _ (eq_succ_of_blockIndex_eq na l e).1)
    · exact .inl l
    · exact .inr (eq_succ_of_blockIndex_eq na l e.symm).symm
end LocalHarmonicAnalysis.Lr.D
end
end
section
open Matrix MeasureTheory Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
theorem final (X : Ext ℝ) (M : Submodule ℂ (Fn n)) {e₀ : Fin n → ℕ} {u₀ : Fin n → ℂ}
    (H : Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e₀ u₀)) M) : ∃ φ, HasRealParameter (MonoidHom.id _) M φ := by
  classical
  obtain ⟨u, e, κ, T, t, ⟨f, hf, f0⟩, na, an, hκ⟩ := ex_max X H
  let A : Set (Adj n) := {p | Asc n u p.a}
  have ad (p : Adj n) (h : p.a.val + 1 < n) : adj p.a h = p := by
    obtain ⟨a, b, e⟩ := p; simp only [adj]; congr; exact e.symm
  have : Finite (Adj n) := .of_injective (fun p : Adj n => (p.a, p.b)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    cases h; rfl
  have s (p) (h : p ∈ A) : u p.a - u p.b = -(κ p.a : ℕ) ∧ Odd (κ p.a + (e p.a + e p.b)) := by
    rw [p.h]; exact ⟨(hκ _ h).1, (hκ _ h).2.1⟩
  obtain ⟨σ, s1, s2, T', t', z, -⟩ := conv_all (κ := fun p => κ p.a) X A (fun _ => (κ _).pos) (fun p a q b c => by
    have := p.h; have := q.h
    have c1 : p.a.val ≠ q.a := fun x => c (by rw [← ad p a.1, ← ad q b.1]; congr)
    have c2 : p.a.val ≠ q.a + 1 := fun x => na _ b (x ▸ a)
    have c3 : q.a.val ≠ p.a + 1 := fun x => na _ a (x ▸ b)
    simp only [AdjacentPairsDisjoint, ne_eq, Fin.ext_iff]; omega) s t (fun p a => ad p a.1 ▸ (hκ _ a).2.2) hf f0 A (Set.toFinite _) le_rfl
  obtain ⟨β, r, r1, r2, r3, r4⟩ := ex_blocks (n := n) na fun _ h => h.1
  let a (j : Fin β.r) : SymmetricPowerDeduction.RI × ℝ := if Asc n u (r j) then
    (.inr (κ (r j), ((u (r j) + u (r j + 1)) / 2).im), ((u (r j) + u (r j + 1)) / 2).re)
    else (.inl (decide (e (r j) % 2 = 1), (u (r j)).im), (u (r j)).re)
  have gd : Good ((fun i : Fin n => e i) ∘ σ) ((fun i : Fin n => u i) ∘ σ) A fun p => κ p.a := fun q x => by
    simp only [Function.comp, s1 q x]
    exact ⟨by linear_combination -(s q x).1, add_comm (e q.a) _ ▸ (s q x).2⟩
  have c (x : Fin n) (y : ℝ) (hy : y ≠ 0) : realInducingCharacter β a (fun j => e (r j)) x y = chR (e (σ x)) (u (σ x)) y := by
    have hx := (r4 x _).1 rfl
    by_cases h : Asc n u (r (β.blk x))
    · obtain ⟨k1, k2, -⟩ := hκ _ h
      have q := s1 (adj _ h.1) h
      rw [Nat.odd_iff] at k2
      simp only [realInducingCharacter, a, h, if_true, re_add_im]
      rcases hx with hx | ⟨-, hx⟩
      · rw [if_pos ⟨⟨_, h.1⟩, by rw [Fin.lt_def, hx]; simp, (r4 _ _).2 (.inr ⟨h, rfl⟩)⟩,
          show σ x = (adj _ h.1).b from (congrArg σ (Fin.ext hx)).trans q.1]
        exact realChar_congr_mod_two (by simp only [adj]; omega) (by simp only [adj]; linear_combination k1 / 2) hy
      · rw [if_neg, show σ x = (adj _ h.1).a from (congrArg σ (Fin.ext hx)).trans q.2]
        · exact realChar_congr_mod_two rfl (by simp only [adj]; linear_combination -k1 / 2) hy
        rintro ⟨b, l, e⟩
        have := (r4 _ _).1 e
        rw [Fin.lt_def] at l; omega
    · have hx : x.1 = r (β.blk x) := hx.resolve_right fun x => h x.1
      rw [s2 x fun p b => ⟨fun z => h (hx ▸ z ▸ b), fun z => r3 _ p.a (by rw [← hx, z, p.h]) b⟩]
      simp only [realInducingCharacter, a, h, if_false, re_add_im]
      rw [← hx]
      exact realChar_congr_mod_two (by by_cases o : e x % 2 = 1 <;> simp [o]; omega) rfl hy
  have E : realStandardModule β a (fun j => e (r j)) =
      PD ((fun i : Fin n => e i) ∘ σ) ((fun i : Fin n => u i) ∘ σ) A fun p => κ p.a := by
    rw [realStandardModule_eq_span, ← Submodule.span_eq (PD _ _ _ _)]
    congr 1; ext g
    rw [SetLike.mem_coe, mem_PD_iff gd]
    refine and_congr ⟨mem_prin_congr c, mem_prin_congr fun x y h => (c x y h).symm⟩ ⟨fun h q b => ?_, fun h x y k l q => ?_⟩
    · have e1 : q.a.val = r (β.blk q.a) := ((r4 _ _).1 rfl).resolve_right fun x => na _ x.1 (x.2 ▸ b)
      refine h _ _ _ q.lt ⟨((r4 _ _).2 (.inr ⟨e1 ▸ b, by rw [← e1, q.h]⟩)).symm, _, _, if_pos (e1 ▸ b), ?_⟩
      rw [← e1]
    · obtain ⟨q, c, w, v, rfl⟩ := q
      have e1 := (r4 x _).1 rfl; have e2 := (r4 y _).1 q.symm
      rw [Fin.lt_def] at l
      have e3 : x.1 = r (β.blk x) := by omega
      have e4 := e2.resolve_left (by omega)
      simp only [a, e4.1, if_true, Prod.mk.injEq, Sum.inr.injEq] at v
      rw [← v.1, ← e3]
      exact h ⟨x, y, by omega⟩ (show Asc n u x from e3 ▸ e4.1)
  refine ⟨_, β, a, fun j => e (r j), fun j => ?_, fun i j l => ?_, rfl, E ▸ ⟨T', t', z⟩⟩
  · by_cases h : Asc n u (r j)
    · rw [Fintype.card_of_subtype {⟨r j, r1 j⟩, ⟨r j + 1, h.1⟩} fun x => by simp [r4, h, Fin.ext_iff]]
      simp [a, h, SymmetricPowerDeduction.RI.dim]
    · rw [Fintype.card_of_subtype {⟨r j, r1 j⟩} fun x => by simp [r4, h, Fin.ext_iff]]
      simp [a, h, SymmetricPowerDeduction.RI.dim]
  · have q (j) : (a j).2 = cen n u (r j) := by
      simp only [a, cen]
      split_ifs with h h'
      · simp
      · obtain ⟨b, x, y⟩ := h'; exact absurd y (r3 j b x)
      · rfl
    simp only [q]; exact an _ _ (r2 l) (r1 j)
end LocalHarmonicAnalysis.Lr.D
namespace LocalHarmonicAnalysis.Lr
theorem exR (X : Ext ℝ) : ExR := fun _ M _ _ H => D.final X M H
end LocalHarmonicAnalysis.Lr
end
end
