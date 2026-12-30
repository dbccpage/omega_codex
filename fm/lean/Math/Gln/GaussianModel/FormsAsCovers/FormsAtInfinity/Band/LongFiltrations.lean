import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.GluingTests

namespace FormsAsCovers.Infinity

open CategoryTheory Limits RamanujanBound Tests Finset
open scoped ZeroObject

variable {E : Type*} [Category E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

inductive Filtered : List E → E → Prop
  | nil {M} : IsZero M → Filtered [] M
  | cons {l A B C} : IsExt A B C → Filtered l C → Filtered (A :: l) B

variable {l l' : List E} {M : E} {m : E → ℝ}

theorem Filtered.single (M : E) : Filtered [M] M := .cons (.id_zero M (isZero_zero E)) (.nil (isZero_zero E))

theorem Filtered.le (h : Filtered l M) (n : IsNorm m) : m M ≤ (l.map m).sum := by
  induction h with
  | nil z => simp [n.eq_zero.2 z]
  | cons e _ ih => simpa using (n.le_add e).trans (by gcongr)

variable [IsTriangulated E]

theorem Filtered.split (h : Filtered (l ++ l') M) : ∃ A C, IsExt A M C ∧ Filtered l A ∧ Filtered l' C := by
  induction l generalizing M with
  | nil => exact ⟨0, M, .zero_id (isZero_zero E) M, .nil (isZero_zero E), h⟩
  | cons X l ih =>
    obtain _ | ⟨e, h⟩ := h
    obtain ⟨A, C, e', a, c⟩ := ih h
    obtain ⟨W, w, w'⟩ := e.assoc' e'
    exact ⟨W, C, w', .cons w a, c⟩

structure IsDepth (Deep : ℕ → E → Prop) : Prop where
  zero {M : E} : IsZero M → Deep 0 M
  iso {A B Z : E} : IsExt A B Z → IsZero Z → Deep 0 A → Deep 0 B
  ext {j : ℕ} {A B C : E} : IsExt A B C → Deep j A → Deep j C → Deep (j + 1) B

variable {Deep : ℕ → E → Prop} {J : ℕ}

theorem halving (n : IsNorm m) (d : IsDepth Deep) {s : ℕ → E → ℝ} {ε : ℕ → ℝ} (p : ∀ j, 0 ≤ ε j) (zero : ∀ M, IsZero M → s 0 M = 0)
    (iso : ∀ A B, Nonempty (A ≅ B) → s 0 A = s 0 B)
    (step : ∀ j < J, ∀ A B C, IsExt A B C → Deep j A → Deep j C → |s (j + 1) B - (s j A + s j C)| ≤ ε j * (m A + m C))
    (h : Filtered l M) (k : l.length ≤ 2 ^ J) (q : ∀ N ∈ l, Deep 0 N) :
    Deep J M ∧ |s J M - (l.map (s 0)).sum| ≤ (∑ j ∈ range J, ε j) * (l.map m).sum := by
  induction J generalizing l M with
  | zero =>
    obtain z | ⟨e, z | _⟩ := h
    · exact ⟨d.zero z, by simp [zero _ z]⟩
    · refine ⟨d.iso e z (q _ (by simp)), ?_⟩
      obtain ⟨f, g, t⟩ := e
      have := t.isIso_left.2 z
      simp [iso _ _ ⟨asIso f⟩]
    · simp at k
  | succ J ih =>
    obtain ⟨a, c, rfl, la, lc⟩ : ∃ a c, l = a ++ c ∧ a.length ≤ 2 ^ J ∧ c.length ≤ 2 ^ J :=
      ⟨_, _, (l.take_append_drop (2 ^ J)).symm, by simp, by simp; omega⟩
    obtain ⟨A, C, e, x, y⟩ := h.split
    rw [List.forall_mem_append] at q
    obtain ⟨dA, sA⟩ := ih (fun j l => step j (by omega)) x la q.1
    obtain ⟨dC, sC⟩ := ih (fun j l => step j (by omega)) y lc q.2
    have := (step J (by simp) _ _ _ e dA dC).trans (mul_le_mul_of_nonneg_left (add_le_add (x.le n) (y.le n)) (p J))
    refine ⟨d.ext e dA dC, ?_⟩
    simp only [List.map_append, List.sum_append, sum_range_succ]
    rw [abs_le] at this sA sC ⊢
    constructor <;> linarith [this.1, this.2, sA.1, sA.2, sC.1, sC.2]

variable [IsTriangulated D]

theorem exists_long (n : IsNorm m) (d : IsDepth Deep) (F : E ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {S : ℕ → DivisorPair D} {t t' : D → ℝ} {δ L : ℕ → ℝ} {k : ℕ}
    (p : ∀ j, 0 ≤ L j) (agree : ∀ j, (S j).Agree t t' (δ j))
    (cuts : ∀ j ≤ J, ∀ M, Deep j M → ∃ v, ∀ i, i = j ∨ i + 1 = j → (S i).Value t t' (δ i) k (L i * m M) v (F.obj M)) :
    ∃ s : E → ℝ, (∀ M, Deep J M → (S J).Value t t' (δ J) k (L J * m M) (s M) (F.obj M)) ∧
      ∀ l M, Filtered l M → l.length ≤ 2 ^ J → (∀ N ∈ l, Deep 0 N) →
        |s M - (l.map s).sum| ≤ 2 * (∑ j ∈ range J, 36 * (S j).K k ^ 2 * δ j * L j) * (l.map m).sum := by
  let V j M v := ∀ i, i = j ∨ i + 1 = j → (S i).Value t t' (δ i) k (L i * m M) v (F.obj M)
  let s j M := Classical.epsilon (V j M)
  have spec j (l : j ≤ J) M (q : Deep j M) : V j M (s j M) := Classical.epsilon_spec (cuts j l M q)
  have le {A B : E} (e : A ≅ B) : m B ≤ m A := by
    simpa [n.eq_zero.2 (isZero_zero E)] using n.le_add ((IsExt.id_zero A (isZero_zero E)).iso₂ e)
  have imp {A B v} (e : A ≅ B) (h : V 0 A v) : V 0 B v := fun i l =>
    let ⟨X, Y, x, r⟩ := h i l; (le e.symm).antisymm (le e) ▸ ⟨X, Y, x.iso₂ (F.mapIso e), r⟩
  have key {l M} := halving (l := l) (M := M) (J := J) (s := s) (ε := fun j => 36 * (S j).K k ^ 2 * δ j * L j) n d
    (fun j => by have := p j; have := (agree j).nonneg; positivity)
    (fun M z => by simpa [n.eq_zero.2 z] using (agree 0).of_isZero (spec 0 J.zero_le M (d.zero z) 0 (.inl rfl)) (F.map_isZero z))
    (fun A B ⟨e⟩ => congrArg Classical.epsilon (funext fun v => propext ⟨imp e, imp e.symm⟩))
    fun j l A B C e a c => by
      refine ((agree j).defect (e.map F) (spec j l.le A a j (.inl rfl)) (spec _ l B (d.ext e a c) j (.inr rfl)) (spec j l.le C c j (.inl rfl))).trans ?_
      have : 0 ≤ 18 * (S j).K k ^ 2 * δ j * L j := by have := p j; have := (agree j).nonneg; positivity
      linarith [mul_le_mul_of_nonneg_left (n.le_add e) this]
  refine ⟨s J, fun M q => spec J le_rfl M q J (.inl rfl), fun l M h b q => ?_⟩
  have first := (key h b q).2
  generalize ∑ j ∈ range J, 36 * (S j).K k ^ 2 * δ j * L j = ε at key first ⊢
  have : |(l.map (s J)).sum - (l.map (s 0)).sum| ≤ ε * (l.map m).sum := by
    clear h b first
    induction l with
    | nil => simp
    | cons N l ih =>
      rw [List.forall_mem_cons] at q
      have a := ih q.2
      have b := (key (.single N) Nat.one_le_two_pow (by simpa using q.1)).2
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [abs_le] at this first ⊢
  constructor <;> linarith [this.1, this.2, first.1, first.2]

end FormsAsCovers.Infinity
