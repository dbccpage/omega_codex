import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

variable {α : Type*}

def moveToFront (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem moveToFront_eq_cons (E : List α) (j : ℕ) (hj : j < E.length) :
    moveToFront E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [moveToFront, List.getElem?_eq_getElem hj]

theorem length_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) :
    (moveToFront E j).length = E.length := by
  rw [moveToFront_eq_cons E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def divisorReductionDef3 (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem frontIdx_zero (j : ℕ) : divisorReductionDef3 j 0 = j := rfl

theorem frontIdx_succ (j i : ℕ) : divisorReductionDef3 j (i + 1) = if i < j then i else i + 1 := rfl

theorem frontIdx_injective (j : ℕ) : Function.Injective (divisorReductionDef3 j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [divisorReductionDef3] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [divisorReductionDef3] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [divisorReductionDef3] at hab
      split_ifs at hab <;> omega

theorem frontIdx_lt (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : divisorReductionDef3 j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem getElem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (moveToFront E j).length) :
    (moveToFront E j)[i]'hi =
      E[divisorReductionDef3 j i]'(frontIdx_lt E j hj i (by
        rw [length_moveToFront E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [length_moveToFront E j hj] at hi; exact hi
  have hlt : divisorReductionDef3 j i < E.length := frontIdx_lt E j hj i hi'
  have key : (moveToFront E j)[i]? = E[divisorReductionDef3 j i]? := by
    rw [moveToFront_eq_cons E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, frontIdx_zero, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, frontIdx_succ]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def backIdx (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem backIdx_self (j : ℕ) : backIdx j j = 0 := by
  simp [backIdx]

theorem backIdx_injective (j : ℕ) : Function.Injective (backIdx j) := by
  intro a b hab
  simp only [backIdx] at hab
  split_ifs at hab <;> omega

theorem backIdx_lt (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    backIdx j i < (moveToFront E j).length := by
  rw [length_moveToFront E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem getElem_eq_getElem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (moveToFront E j)[backIdx j i]'(backIdx_lt E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : backIdx j i = i + 1 := by
      simp only [backIdx]
      split_ifs <;> omega
    simp [moveToFront_eq_cons E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [moveToFront_eq_cons E _ hj, backIdx_self, List.getElem_cons_zero]
  · have hb : backIdx j i = i := by
      simp only [backIdx]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [moveToFront_eq_cons E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_of_mem_moveToFront (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ moveToFront E j) : D ∈ E := by
  rw [moveToFront_eq_cons E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem getElem?_eq_some_or_mem_eraseIdx {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem mem_moveToFront_of_mem (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ moveToFront E j := by
  rw [moveToFront_eq_cons E j hj]
  rcases getElem?_eq_some_or_mem_eraseIdx E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have hEq : (E[j]'hj) = D := Option.some.inj h
    rw [hEq]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem chartData_reindex {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleChart p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (hEq : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrictIdeal (E[i]'h) U = c.coordIdeal {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → restrictIdeal (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        restrictIdeal (E'[i]'h) U = c.coordIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hit hjt
    simp only [Function.comp_apply] at hit hjt
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t hit hjt)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [hEq i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [hEq i h]
    exact hsome (σ i) (hlt i h) t ht

theorem divisorReduction_lemma16 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : CoordinatesDef2 p E) :
    CoordinatesDef2 p (moveToFront E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_of_mem_moveToFront E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (moveToFront E j).length = E.length := length_moveToFront E j hj
    have hlt : ∀ i, i < (moveToFront E j).length → divisorReductionDef3 j i < E.length := by
      intro i hi
      refine frontIdx_lt E j hj i ?_
      rw [hlen] at hi
      exact hi
    have hEq : ∀ i, ∀ h : i < (moveToFront E j).length,
        ((moveToFront E j)[i]'h) = E[divisorReductionDef3 j i]'(hlt i h) :=
      fun i h => getElem_moveToFront E j hj i h
    obtain ⟨k1, k2, k3⟩ := chartData_reindex c a E (moveToFront E j) (divisorReductionDef3 j)
      (frontIdx_injective j) hlt hEq h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ divisorReductionDef3 j, k1, k2, k3⟩

theorem divisorReduction_lemma17 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : CoordinatesDef2 p (moveToFront E j)) :
    CoordinatesDef2 p E := by
  obtain ⟨hsm, hpt⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hsm D (mem_moveToFront_of_mem E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hpt x
    refine ⟨U, hxU, m, c, a ∘ backIdx j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti hti'
      have hb := h1 (backIdx j i) (backIdx_lt E j hj i hi) (backIdx j i')
        (backIdx_lt E j hj i' hi') t hti hti'
      exact backIdx_injective j hb
    · intro i hi hnone
      rw [getElem_eq_getElem_moveToFront E j hj i hi]
      exact h2 (backIdx j i) (backIdx_lt E j hj i hi) hnone
    · intro i hi t hsome
      rw [getElem_eq_getElem_moveToFront E j hj i hi]
      exact h3 (backIdx j i) (backIdx_lt E j hj i hi) t hsome

theorem divisorReduction_lemma11 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hZ : CoordinatesDef1 p Z E) :
    CoordinatesDef1 p Z (moveToFront E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := hZ x hx
  have hlt : ∀ i, i < (moveToFront E j).length → divisorReductionDef3 j i < E.length := by
    intro i hi
    rw [length_moveToFront E j hj] at hi
    exact frontIdx_lt E j hj i hi
  have hEq : ∀ i, ∀ h : i < (moveToFront E j).length,
      ((moveToFront E j)[i]'h) = E[divisorReductionDef3 j i]'(hlt i h) := by
    intro i h
    exact getElem_moveToFront E j hj i h
  obtain ⟨q1, q2, q3⟩ :=
    chartData_reindex c a E (moveToFront E j) (divisorReductionDef3 j) (frontIdx_injective j)
      hlt hEq h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ divisorReductionDef3 j, S, q1, q2, q3, hZU⟩

theorem divisorReduction_lemma12 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hZ : CoordinatesDef1 p Z (moveToFront E j)) :
    CoordinatesDef1 p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hZ x hx
  have hlt : ∀ i, i < E.length → backIdx j i < (moveToFront E j).length :=
    fun i hi => backIdx_lt E j hj i hi
  have hEq : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (moveToFront E j)[backIdx j i]'(hlt i h) :=
    fun i h => getElem_eq_getElem_moveToFront E j hj i h
  obtain ⟨k1, k2, k3⟩ := chartData_reindex c a (moveToFront E j) E (backIdx j)
    (backIdx_injective j) hlt hEq h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ backIdx j, S, k1, k2, k3, h4⟩

end Hironaka
