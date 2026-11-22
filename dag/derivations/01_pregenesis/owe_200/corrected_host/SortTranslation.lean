import Lean4Lean.Theory.Typing.Basic

namespace Owe200.SortTranslation

open Lean Lean4Lean

/-- A declaration may mention its listed universe parameters. Metavariables are excluded. -/
def Scoped (params : List Name) : Level → Prop
  | .zero => True
  | .succ l => Scoped params l
  | .max l r | .imax l r => Scoped params l ∧ Scoped params r
  | .param n => n ∈ params
  | .mvar _ => False

/-- The metavariable assignment only gives a total evaluator. Scoped levels ignore it. -/
def namedValue (ρ : Name → Nat) (μ : LMVarId → Nat) : Level → Nat
  | .zero => 0
  | .succ l => namedValue ρ μ l + 1
  | .max l r => Nat.max (namedValue ρ μ l) (namedValue ρ μ r)
  | .imax l r => Lean.Nat.imax (namedValue ρ μ l) (namedValue ρ μ r)
  | .param n => ρ n
  | .mvar m => μ m

theorem translate_scoped {P : List Name} {l : Level} (h : Scoped P l) :
    ∃ l', VLevel.ofLevel P l = some l' := by
  induction l with
  | zero => exact ⟨.zero, rfl⟩
  | succ l ih =>
    obtain ⟨l', hl⟩ := ih h
    exact ⟨.succ l', by simp [VLevel.ofLevel, hl]⟩
  | max l r il ir | imax l r il ir =>
    obtain ⟨l', hl⟩ := il h.1
    obtain ⟨r', hr⟩ := ir h.2
    simp [VLevel.ofLevel, hl, hr]
  | param n =>
    have hi := List.idxOf_lt_length_of_mem h
    exact ⟨.param (P.idxOf n), by simp [VLevel.ofLevel, hi]⟩
  | mvar _ => exact False.elim h

/-- Reading position i on the index side agrees with reading its named parameter,
for any valuation consistent on the parameters that actually occur. -/
theorem translate_value {P : List Name} {l : Level} {l' : VLevel}
    (h : VLevel.ofLevel P l = some l') (args : List Nat)
    (ρ : Name → Nat) (μ : LMVarId → Nat)
    (agree : ∀ n ∈ P, args.getD (P.idxOf n) 0 = ρ n) :
    l'.eval args = namedValue ρ μ l := by
  induction l generalizing l' with
  | zero => simp [VLevel.ofLevel] at h; cases h; rfl
  | succ l ih =>
    simp [VLevel.ofLevel, bind] at h
    obtain ⟨l', hl, rfl⟩ := h
    exact congrArg Nat.succ (ih hl)
  | max l r il ir | imax l r il ir =>
    simp [VLevel.ofLevel, bind] at h
    obtain ⟨l', hl, r', hr, rfl⟩ := h
    simp [VLevel.eval, namedValue, il hl, ir hr]
  | param n =>
    simp [VLevel.ofLevel] at h
    obtain ⟨hlt, rfl⟩ := h
    have hmem := List.getElem_mem (l := P) (n := P.idxOf n) hlt
    rw [List.getElem_idxOf hlt] at hmem
    exact agree n hmem
  | mvar _ => simp [VLevel.ofLevel] at h

/-- Every named universe valuation is represented by its list of parameter values. -/
theorem translate_named_valuation {P : List Name} {l : Level} {l' : VLevel}
    (h : VLevel.ofLevel P l = some l') (ρ : Name → Nat) (μ : LMVarId → Nat) :
    l'.eval (P.map ρ) = namedValue ρ μ l := by
  apply translate_value h
  intro n hn
  have hi := List.idxOf_lt_length_of_mem hn
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

/-- Simultaneous structural substitution on source universe expressions. -/
def substitute (σ : Name → Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (substitute σ l)
  | .max l r => .max (substitute σ l) (substitute σ r)
  | .imax l r => .imax (substitute σ l) (substitute σ r)
  | .param n => σ n
  | .mvar m => .mvar m

/-- Translation commutes strictly with simultaneous substitution of every
universe parameter, before any optimization of the named expression. -/
theorem translate_substitution {P R : List Name} {l : Level} {l' : VLevel}
    (h : VLevel.ofLevel P l = some l') (σ : Name → Level) (σ' : Name → VLevel)
    (entries : ∀ n ∈ P, VLevel.ofLevel R (σ n) = some (σ' n)) :
    VLevel.ofLevel R (substitute σ l) = some (l'.inst (P.map σ')) := by
  induction l generalizing l' with
  | zero => simp [VLevel.ofLevel] at h; cases h; rfl
  | succ l ih =>
    simp [VLevel.ofLevel, bind] at h
    obtain ⟨l', hl, rfl⟩ := h
    simp [substitute, VLevel.ofLevel, VLevel.inst, ih hl]
  | max l r il ir | imax l r il ir =>
    simp [VLevel.ofLevel, bind] at h
    obtain ⟨l', hl, r', hr, rfl⟩ := h
    simp [substitute, VLevel.ofLevel, VLevel.inst, il hl, ir hr]
  | param n =>
    simp [VLevel.ofLevel] at h
    obtain ⟨hlt, rfl⟩ := h
    have hmem := List.getElem_mem (l := P) (n := P.idxOf n) hlt
    rw [List.getElem_idxOf hlt] at hmem
    simp [substitute, entries n hmem, VLevel.inst, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlt]
  | mvar _ => simp [VLevel.ofLevel] at h

/-- A source equality certified for all named valuations yields the actual
upstream typed equality constructor for sorts. -/
theorem sort_conversion (E : VEnv) (P : List Name) (Γ : List VExpr)
    {l r : Level} (hl : Scoped P l) (hr : Scoped P r)
    (same : ∀ (ρ : Name → Nat), namedValue ρ (fun _ => 0) l =
      namedValue ρ (fun _ => 0) r) :
    ∃ l' r', VLevel.ofLevel P l = some l' ∧ VLevel.ofLevel P r = some r' ∧
      E.IsDefEq P.length Γ (.sort l') (.sort r') (.sort (.succ l')) := by
  obtain ⟨l', tl⟩ := translate_scoped hl
  obtain ⟨r', tr⟩ := translate_scoped hr
  refine ⟨l', r', tl, tr, .sortDF (.of_ofLevel tl) (.of_ofLevel tr) ?_⟩
  apply VLevel.equiv_def.mpr
  intro ns
  let ρ := fun n => ns.getD (P.idxOf n) 0
  rw [translate_value tl ns ρ (fun _ => 0) (fun _ _ => rfl)]
  rw [translate_value tr ns ρ (fun _ => 0) (fun _ _ => rfl)]
  exact same ρ

theorem sort_formation (E : VEnv) (P : List Name) (Γ : List VExpr)
    {l : Level} (hl : Scoped P l) :
    ∃ l', VLevel.ofLevel P l = some l' ∧
      E.HasType P.length Γ (.sort l') (.sort (.succ l')) := by
  obtain ⟨l', tl⟩ := translate_scoped hl
  exact ⟨l', tl, .sortDF (.of_ofLevel tl) (.of_ofLevel tl) rfl⟩

/-- The two raw sort annotations may differ syntactically, even for an
arbitrary parameterized level. -/
theorem sort_max_zero (E : VEnv) (P : List Name) (Γ : List VExpr)
    {l : Level} (hl : Scoped P l) :
    ∃ l' r', VLevel.ofLevel P (.max l .zero) = some l' ∧
      VLevel.ofLevel P l = some r' ∧
      E.IsDefEq P.length Γ (.sort l') (.sort r') (.sort (.succ l')) := by
  exact sort_conversion E P Γ ⟨hl, True.intro⟩ hl fun _ => Nat.max_zero _

#print axioms translate_scoped
#print axioms translate_value
#print axioms translate_named_valuation
#print axioms translate_substitution
#print axioms sort_conversion
#print axioms sort_formation
#print axioms sort_max_zero

end Owe200.SortTranslation
