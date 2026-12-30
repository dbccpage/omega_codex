import Gln.AnabelianGeometry.CoveringTowers.Profinite.Completion

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {m n : ℕ}

namespace Schreier

def rest : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.succ Fin.succ

def sheet (j : Fin m) (l : Fin n ⊕ Fin n) : Fin (m * n + 1) ⊕ Fin (m * n + 1) :=
  rest (l.map (fun i => finProdFinEquiv (j, i)) fun i => finProdFinEquiv (j, i))

theorem rest_ne (l : Fin n ⊕ Fin n) : rest l ≠ .inl 0 := by
  cases l <;> simp [rest]

@[elab_as_elim]
theorem rest_cases {P : Fin (n + 1) ⊕ Fin (n + 1) → Prop} (inl : P (.inl 0)) (inr : P (.inr 0))
    (rest : ∀ l, P (rest l)) : ∀ i, P i :=
  Sum.rec (Fin.cases inl fun i => rest (.inl i)) (Fin.cases inr fun i => rest (.inr i))

@[elab_as_elim]
theorem sheet_cases {P : Fin (m * n + 1) ⊕ Fin (m * n + 1) → Prop} (inl : P (.inl 0))
    (inr : P (.inr 0)) (sheet : ∀ j l, P (sheet j l)) : ∀ i, P i := by
  refine rest_cases inl inr ?_
  rintro (i | i) <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective i
  exacts [sheet j (.inl l), sheet j (.inr l)]

def cons {α : Type*} (a b : α) (y : Fin n ⊕ Fin n → α) : Fin (n + 1) ⊕ Fin (n + 1) → α :=
  Sum.elim (Fin.cons a fun i => y (.inl i)) (Fin.cons b fun i => y (.inr i))

@[simp]
theorem cons_rest {α : Type*} (a b : α) (y : Fin n ⊕ Fin n → α) (l : Fin n ⊕ Fin n) :
    cons a b y (rest l) = y l := by
  cases l <;> rfl

theorem relator_mem {S : Subgroup Γ} {x : Fin n ⊕ Fin n → Γ} (h : ∀ i, x i ∈ S) :
    surfaceRelator x ∈ S :=
  (map_surfaceRelator S.subtype fun i => ⟨x i, h i⟩ : _ = surfaceRelator x) ▸ SetLike.coe_mem _

theorem relator_succ (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) :
    surfaceRelator x = x (.inl 0) * x (.inr 0) * (x (.inl 0))⁻¹ * (x (.inr 0))⁻¹ *
      surfaceRelator fun l => x (rest l) := by
  rw [surfaceRelator, List.ofFn_succ, List.prod_cons]
  rfl

theorem conj_inr {x : Fin (n + 1) ⊕ Fin (n + 1) → Γ} (h : surfaceRelator x = 1) :
    x (.inl 0) * x (.inr 0) * (x (.inl 0))⁻¹ = (surfaceRelator fun l => x (rest l))⁻¹ * x (.inr 0) := by
  rw [relator_succ] at h
  rw [← eq_inv_of_mul_eq_one_left h, inv_mul_cancel_right]

theorem relator_sheets (y : Fin (m * n + 1) ⊕ Fin (m * n + 1) → Γ) (c : ℕ → Γ)
    (hc : ∀ j : Fin m, (surfaceRelator fun l => y (sheet j l)) = c j) :
    surfaceRelator y = y (.inl 0) * y (.inr 0) * (y (.inl 0))⁻¹ * (y (.inr 0))⁻¹ *
      ((List.range m).map c).prod := by
  rw [relator_succ, surfaceRelator, List.ofFn_mul, List.prod_flatten]
  congr 2
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjm : j < m := by simpa using hj
  have hi (i : Fin n) (h) : (⟨j * n + i, h⟩ : Fin (m * n)) = finProdFinEquiv (⟨j, hjm⟩, i) :=
    Fin.ext (by simp; ring)
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, hi]
  exact hc ⟨j, hjm⟩

end Schreier

open Schreier

def schreierGen (m : ℕ) (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) : Fin (m * n + 1) ⊕ Fin (m * n + 1) → Γ :=
  let y (s : Fin n → Fin n ⊕ Fin n) (z : Fin m × Fin n) :=
    x (.inl 0) ^ z.1.1 * x (rest (s z.2)) * (x (.inl 0) ^ z.1.1)⁻¹
  cons (x (.inl 0) ^ m) (x (.inr 0))
    (Sum.elim (y .inl ∘ finProdFinEquiv.symm) (y .inr ∘ finProdFinEquiv.symm))

@[simp]
theorem schreierGen_inl (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) :
    schreierGen m x (.inl 0) = x (.inl 0) ^ m := rfl

@[simp]
theorem schreierGen_inr (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) :
    schreierGen m x (.inr 0) = x (.inr 0) := rfl

@[simp]
theorem schreierGen_sheet (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) (j : Fin m) (l : Fin n ⊕ Fin n) :
    schreierGen m x (sheet j l) = x (.inl 0) ^ j.1 * x (rest l) * (x (.inl 0) ^ j.1)⁻¹ := by
  cases l <;> simp [schreierGen, sheet]

theorem map_schreierGen {F : Type*} [FunLike F Γ Γ'] [MonoidHomClass F Γ Γ'] (f : F) (m : ℕ)
    (x : Fin (n + 1) ⊕ Fin (n + 1) → Γ) (i : Fin (m * n + 1) ⊕ Fin (m * n + 1)) :
    f (schreierGen m x i) = schreierGen m (fun i => f (x i)) i := by
  induction i using sheet_cases <;> simp

theorem surfaceRelator_schreierGen (m : ℕ) {x : Fin (n + 1) ⊕ Fin (n + 1) → Γ}
    (h : surfaceRelator x ∈ Subgroup.center Γ) :
    surfaceRelator (schreierGen m x) = surfaceRelator x ^ m := by
  let c (j : ℕ) := MulAut.conj (x (.inl 0) ^ j) (surfaceRelator fun l => x (rest l))
  rw [relator_sheets _ c fun j => by simp only [c, map_surfaceRelator, schreierGen_sheet]; rfl,
    schreierGen_inl, schreierGen_inr]
  induction m with
  | zero => simp
  | succ m ih =>
    calc _ = x (.inl 0) ^ m * surfaceRelator x * (x (.inl 0) ^ m)⁻¹ *
          ((c m)⁻¹ * surfaceRelator x ^ m * c m) := by
          rw [← ih, relator_succ x, List.prod_range_succ]
          generalize ((List.range m).map c).prod = P
          simp only [c, MulAut.conj_apply]
          group
      _ = _ := by
          rw [Subgroup.mem_center_iff.1 h, Subgroup.mem_center_iff.1 (pow_mem h m),
            mul_inv_cancel_right, inv_mul_cancel_right, pow_succ']

namespace Schreier

def HasEntry (w : Γ ≀ᵣ Multiplicative (ZMod m)) (i j : ZMod m) (h : Γ) : Prop :=
  w.right = .ofAdd (i - j) ∧ w.left (.ofAdd i) = h

variable {w w' : Γ ≀ᵣ Multiplicative (ZMod m)} {i j k : ZMod m} {h h' : Γ}

theorem HasEntry.one (i : ZMod m) : HasEntry 1 i i (1 : Γ) := by
  simp [HasEntry]

theorem HasEntry.mul (hw : HasEntry w i j h) (hw' : HasEntry w' j k h') :
    HasEntry (w * w') i k (h * h') := by
  simp [HasEntry, hw.1, hw.2, hw'.1, hw'.2]

theorem HasEntry.inv (hw : HasEntry w i j h) : HasEntry w⁻¹ j i h⁻¹ := by
  simp [HasEntry, hw.1, hw.2]

variable (Γ) in
def entryGraph (i : ZMod m) : Subgroup ((Γ ≀ᵣ Multiplicative (ZMod m)) × Γ) where
  carrier := {z | HasEntry z.1 i i z.2}
  one_mem' := HasEntry.one i
  mul_mem' := HasEntry.mul
  inv_mem' := HasEntry.inv

theorem HasEntry.relator {x : Fin n ⊕ Fin n → Γ ≀ᵣ Multiplicative (ZMod m)} {y : Fin n ⊕ Fin n → Γ}
    (h : ∀ l, HasEntry (x l) i i (y l)) : HasEntry (surfaceRelator x) i i (surfaceRelator y) := by
  have : HasEntry (MonoidHom.fst _ _ _) i i (MonoidHom.snd _ _ _) :=
    relator_mem (S := entryGraph Γ i) (x := fun l => (x l, y l)) h
  rwa [map_surfaceRelator, map_surfaceRelator] at this

omit [Group Γ] in
theorem exists_hasEntry (f : ℕ → Γ) (s : ZMod m) :
    ∃ w : Γ ≀ᵣ Multiplicative (ZMod m), ∀ j < m, HasEntry w j (j + s) (f j) :=
  ⟨⟨fun q => f q.toAdd.val, .ofAdd (-s)⟩, fun j hj => by simp [HasEntry, Nat.mod_eq_of_lt hj]⟩

theorem eq_one_of_hasEntry [NeZero m] (h : ∀ j < m, HasEntry w j j 1) : w = 1 := by
  ext1
  · ext q
    simpa using (h _ q.toAdd.val_lt).2
  · simpa using (h 0 (NeZero.pos m)).1

theorem exists_induced [NeZero m] {y : Fin (m * n + 1) ⊕ Fin (m * n + 1) → Γ}
    (hy : surfaceRelator y = 1) :
    ∃ x : Fin (n + 1) ⊕ Fin (n + 1) → Γ ≀ᵣ Multiplicative (ZMod m), surfaceRelator x = 1 ∧
      ∀ i, HasEntry (schreierGen m x i) 0 0 (y i) := by
  let c (j : ℕ) := surfaceRelator fun l => y (sheet (.ofNat m j) l)
  let P (j : ℕ) := ((List.range j).map c).prod
  have hP (j : ℕ) : P (j + 1) = P j * c j := List.prod_range_succ ..
  replace hy : _ * P m = 1 := (relator_sheets y c fun j => by simp [c]).symm.trans hy
  obtain ⟨a, ha⟩ := exists_hasEntry (m := m) (fun j => if j + 1 = m then y (.inl 0) else 1) 1
  obtain ⟨b, hb⟩ := exists_hasEntry (m := m) (fun j => (P j)⁻¹ * y (.inr 0)) 0
  choose x hx using fun l => exists_hasEntry (m := m) (fun j => y (sheet (.ofNat m j) l)) 0
  simp only [add_zero, ← Nat.cast_add_one] at ha hb hx
  have hb₀ : HasEntry b 0 0 (y (.inr 0)) := by simpa [P] using hb 0 (NeZero.pos m)
  have hpow : ∀ j ≤ m, HasEntry (a ^ j) 0 j (if j = m then y (.inl 0) else 1) := by
    intro j hj
    induction j with
    | zero => simpa [(NeZero.ne m).symm] using HasEntry.one (Γ := Γ) (0 : ZMod m)
    | succ j ih => simpa [pow_succ, Nat.ne_of_lt hj] using (ih (by omega)).mul (ha j hj)
  refine ⟨cons a b x, eq_one_of_hasEntry fun j hj => ?_, sheet_cases ?_ hb₀ fun j l => ?_⟩
  · have hc : HasEntry (surfaceRelator x) j j (c j) := .relator fun l => hx l j hj
    have key {β : Γ} (hβ : HasEntry b (j + 1 : ℕ) (j + 1 : ℕ) β) :=
      ((((ha j hj).mul hβ).mul (ha j hj).inv).mul (hb j hj).inv).mul hc
    rw [relator_succ]
    simp only [cons_rest]
    change HasEntry (a * b * a⁻¹ * b⁻¹ * surfaceRelator x) _ _ _
    by_cases hm : j + 1 = m
    · convert key (β := y (.inr 0)) (by simpa [hm] using hb₀) using 1
      rw [ite_eq_left hm, ← hy, ← congrArg P hm, hP]
      group
    · convert key (hb (j + 1) (by omega)) using 1
      rw [ite_eq_right hm, hP]
      group
  · change HasEntry (a ^ m) _ _ _
    simpa using hpow m le_rfl
  · rw [schreierGen_sheet, cons_rest]
    change HasEntry (a ^ j.1 * _ * (a ^ j.1)⁻¹) _ _ _
    simpa [j.2.ne] using ((hpow j j.2.le).mul (hx l j j.2)).mul (hpow j j.2.le).inv

end Schreier

end MainClauses.AnabelianReciprocity.Tower
