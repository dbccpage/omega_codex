namespace RG2
namespace Probe

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (T : Tr) (x y : Nat) : Bool :=
  decide (x = y) || T.any (fun e => isPair e x y && e.2.2)

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) : Prop :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (T : Tr) (p : Nat → Nat) : Prop :=
  ∀ e ∈ T, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (T : Tr) : Prop :=
  ∀ p q, Consistent T p → Consistent T q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def merge (u v a : Nat) : Nat := if a = v then u else a

theorem merge_eq_iff (u v a b : Nat) :
    merge u v a = merge u v b ↔
      a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro h
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact Or.inl (ha.trans hb.symm)
      · exact Or.inr (Or.inr ⟨ha, by simpa [merge, ha, hb] using h.symm⟩)
    · by_cases hb : b = v
      · exact Or.inr (Or.inl ⟨by simpa [merge, ha, hb] using h, hb⟩)
      · exact Or.inl (by simpa [merge, ha, hb] using h)
  · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [h]
    · subst a
      subst b
      by_cases h : u = v <;> simp [merge, h]
    · subst a
      subst b
      by_cases h : u = v <;> simp [merge, h]

def cls : Tr → Nat → Nat
  | [], z => z
  | (u, v, true) :: t, z => merge (cls t u) (cls t v) (cls t z)
  | (_, _, false) :: t, z => cls t z

def closureEval (T : Tr) : Eval := fun x y => decide (cls T x = cls T y)

inductive EqvSame (T : Tr) : Nat → Nat → Prop where
  | refl (x : Nat) : EqvSame T x x
  | step {u v : Nat} : (u, v, true) ∈ T → EqvSame T u v
  | symm {u v : Nat} : EqvSame T u v → EqvSame T v u
  | trans {u v w : Nat} : EqvSame T u v → EqvSame T v w → EqvSame T u w

theorem eqv_mono {T U : Tr} {x y : Nat}
    (hm : ∀ e ∈ T, e ∈ U) (h : EqvSame T x y) : EqvSame U x y := by
  induction h with
  | refl x => exact .refl x
  | step he => exact .step (hm _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem cls_eq_cons {e : Nat × Nat × Bool} {t : Tr} {x y : Nat}
    (h : cls t x = cls t y) : cls (e :: t) x = cls (e :: t) y := by
  rcases e with ⟨u, v, b⟩
  cases b with
  | false => simpa only [cls] using h
  | true => exact (merge_eq_iff _ _ _ _).2 (Or.inl h)

theorem cls_eq_of_positive {T : Tr} {u v : Nat} (h : (u, v, true) ∈ T) :
    cls T u = cls T v := by
  induction T with
  | nil => simp at h
  | cons e t ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst e
      exact (merge_eq_iff _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact cls_eq_cons (ih ht)

theorem cls_eq_of_eqvSame {T : Tr} {x y : Nat} (h : EqvSame T x y) :
    cls T x = cls T y := by
  induction h with
  | refl _ => rfl
  | step he => exact cls_eq_of_positive he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem eqvSame_of_cls_eq {T : Tr} {x y : Nat} (h : cls T x = cls T y) :
    EqvSame T x y := by
  induction T generalizing x y with
  | nil =>
    change x = y at h
    subst y
    exact .refl x
  | cons e t ih =>
    rcases e with ⟨u, v, b⟩
    cases b with
    | false =>
      simp only [cls] at h
      exact eqv_mono (fun _ hm => List.mem_cons_of_mem _ hm) (ih h)
    | true =>
      have lift (a b : Nat) (he : cls t a = cls t b) :
          EqvSame ((u, v, true) :: t) a b :=
        eqv_mono (fun _ hm => List.mem_cons_of_mem _ hm) (ih he)
      have huv : EqvSame ((u, v, true) :: t) u v := .step (by simp)
      simp only [cls] at h
      rcases (merge_eq_iff _ _ _ _).1 h with hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact lift x y hxy
      · exact .trans (lift x u hx) (.trans huv (lift v y hy.symm))
      · exact .trans (lift x v hx) (.trans (.symm huv) (lift u y hy.symm))

theorem eqvSame_iff_closureEval (T : Tr) (x y : Nat) :
    EqvSame T x y ↔ closureEval T x y = true := by
  constructor
  · intro h
    simpa [closureEval] using cls_eq_of_eqvSame h
  · intro h
    exact eqvSame_of_cls_eq (by simpa [closureEval] using h)

theorem eqvSame_respected {T : Tr} {p : Nat → Nat} {x y : Nat}
    (hp : Consistent T p) (h : EqvSame T x y) : p x = p y := by
  induction h with
  | refl _ => rfl
  | step he => exact of_decide_eq_true (hp _ he)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem consistent_factors_cls {T : Tr} {p : Nat → Nat} {x y : Nat}
    (hp : Consistent T p) (h : cls T x = cls T y) : p x = p y :=
  eqvSame_respected hp (eqvSame_of_cls_eq h)

theorem consistent_cls_of_consistent {T : Tr} {p : Nat → Nat}
    (hp : Consistent T p) : Consistent T (cls T) := by
  intro e he
  rcases e with ⟨u, v, b⟩
  cases b with
  | true =>
    change decide (cls T u = cls T v) = true
    simpa using cls_eq_of_positive he
  | false =>
    have hn : p u ≠ p v := by
      intro h
      have hq := hp (u, v, false) he
      change decide (p u = p v) = false at hq
      simp [h] at hq
    have hc : cls T u ≠ cls T v := fun h => hn (consistent_factors_cls hp h)
    change decide (cls T u = cls T v) = false
    simp [hc]

theorem acquires_implies_fixes {n : Nat} {T : Tr} {E : Eval}
    (h : ∀ p, Consistent T p → Sharp n E p) : Fixes n T := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr)
    (hf : Fixes n T) (p : Nat → Nat) (hp : Consistent T p) :
    Sharp n (closureEval T) p := by
  intro x hx y hy
  simpa [closureEval] using hf (cls T) p (consistent_cls_of_consistent hp) hp x hx y hy

theorem fixes_iff_closureEval_acquires (n : Nat) (T : Tr) :
    Fixes n T ↔ (∀ p, Consistent T p → Sharp n (closureEval T) p) :=
  ⟨fixes_implies_closureEval_acquires n T, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval (n : Nat) (T : Tr) :
    Fixes n T ↔ (∃ E : Eval, ∀ p, Consistent T p → Sharp n E p) := by
  constructor
  · intro hf
    exact ⟨closureEval T, fixes_implies_closureEval_acquires n T hf⟩
  · rintro ⟨E, hE⟩
    exact acquires_implies_fixes hE

theorem fixes_of_cls_total {n : Nat} {T : Tr}
    (h : ∀ x, x < n → ∀ y, y < n → cls T x = cls T y) : Fixes n T := by
  intro p q hp hq x hx y hy
  exact ⟨fun _ => consistent_factors_cls hq (h x hx y hy),
         fun _ => consistent_factors_cls hp (h x hx y hy)⟩

def T_chain : Tr := [(0, 1, true), (1, 2, true)]
def T_bridge : Tr := [(0, 2, true), (1, 2, true)]

theorem chain_length : T_chain.length = 2 ∧ T_chain.length < 3 := by decide

theorem chain_fixes : Fixes 3 T_chain := by
  apply fixes_of_cls_total
  intro x hx y hy
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx' with h | h | h <;> subst x <;>
    rcases hy' with h | h | h <;> subst y <;> decide

theorem chain_sharp : Sharp 3 (closureEval T_chain) (fun _ => 0) := by
  apply fixes_implies_closureEval_acquires 3 T_chain chain_fixes
  intro e he
  have h : e = (0, 1, true) ∨ e = (1, 2, true) := by
    simpa [T_chain] using he
  rcases h with h | h <;> subst e <;> decide

theorem chain_lookup_miss : sameT T_chain 0 2 = false := by decide

theorem chain_sameT_not_sharp : ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  intro h
  have ht := (h 0 (by decide) 2 (by decide)).2 rfl
  rw [chain_lookup_miss] at ht
  cases ht

theorem bridge_fixes : Fixes 2 T_bridge := by
  apply fixes_of_cls_total
  intro x hx y hy
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  rcases hx' with h | h <;> subst x <;>
    rcases hy' with h | h <;> subst y <;> decide

def restrict (n : Nat) (T : Tr) : Tr :=
  T.filter (fun e => decide (e.1 < n) && decide (e.2.1 < n))

theorem bridge_hit : closureEval T_bridge 0 1 = true := by decide
theorem bridge_restricted_miss : closureEval (restrict 2 T_bridge) 0 1 = false := by decide

end Probe

namespace Rung

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) : Nat × List Nat :=
  (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (i : Nat × List Nat) : Prop :=
  i ∈ r.insts ∨ i.1 ∈ r.rules

instance (r : RungRegime) (i : Nat × List Nat) : Decidable (derivableRung r i) :=
  inferInstanceAs (Decidable (i ∈ r.insts ∨ i.1 ∈ r.rules))

def wf (r : RungRegime) : Prop :=
  (∀ i ∈ r.insts, i.1 < r.forms.length ∧ i.2.length = r.forms.getD i.1 0 ∧
    ∀ d ∈ i.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

def slotOk (d : Nat) : Option Nat → Prop
  | none => True
  | some x => x < d

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
    none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) : Bool :=
  (List.range r.forms.length).any
    (fun f => decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j])))

def AllArityOne (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 1

theorem getD_mem {xs : List Nat} {f : Nat} (hf : f < xs.length) :
    xs.getD f 0 ∈ xs := by
  induction xs generalizing f with
  | nil => simp at hf
  | cons a xs ih =>
    cases f with
    | zero => simp [List.getD]
    | succ f =>
      have h : f < xs.length := by omega
      apply List.mem_cons_of_mem
      simpa [List.getD] using ih h

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] := by
  obtain ⟨hf, hl, hn, _⟩ := hc
  rw [ha _ (getD_mem hf)] at hl
  cases hs : c.slots with
  | nil => simp [hs] at hl
  | cons s t =>
    cases t with
    | nil =>
      have h : none = s := by simpa [hs] using hn
      exact congrArg (fun x => [x]) h.symm
    | cons s' t' => simp [hs] at hl

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form, [d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

theorem unary_ctx_wf {r : RungRegime} {f : Nat} (ha : AllArityOne r)
    (hf : f < r.forms.length) : wfCtx r ⟨f, [none]⟩ := by
  refine ⟨hf, ?_, by simp, ?_⟩
  · exact (ha _ (getD_mem hf)).symm
  · intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial

theorem decide_disagreement (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime} {i j : Nat}
    (_hw : wf r) (ha : AllArityOne r) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, h⟩
    have hc : wfCtx r ⟨f, [none]⟩ := unary_ctx_wf ha (List.mem_range.mp hf)
    refine ⟨⟨f, [none]⟩, hc, ?_⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j]
    exact (decide_disagreement _ _).mp h
  · rintro ⟨c, hc, h⟩
    refine ⟨c.form, List.mem_range.mpr hc.1, ?_⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j] at h
    exact (decide_disagreement _ _).mpr h

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime} {i j : Nat}
    (hw : wf r) (ha : AllArityOne r) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have he := unarySeparatedBool_iff_separable_of_arity_one (i := i) (j := j) hw ha
  constructor
  · intro hb c hc
    by_cases h : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j)
    · exact h
    · have ht := he.mpr ⟨c, hc, h⟩
      simp [hb] at ht
  · intro hc
    cases hb : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      rcases he.mp hb with ⟨c, hctx, hn⟩
      exact False.elim (hn (hc c hctx))

theorem unary_label_transport {r : RungRegime} {i j : Nat}
    (hw : wf r) (ha : AllArityOne r) (label : Bool) :
    unarySeparatedBool r i j = label ↔
      (if label then separable r i j else collapsed r i j) := by
  cases label with
  | false => exact not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha
  | true => exact unarySeparatedBool_iff_separable_of_arity_one hw ha

theorem any_transport {α : Type} (b : α → Bool) (P : α → Prop)
    (xs : List α) (h : ∀ x ∈ xs, b x = true ↔ P x) :
    xs.any b = true ↔ ∃ x, x ∈ xs ∧ P x := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hb⟩
    exact ⟨x, hx, (h x hx).mp hb⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (h x hx).mpr hp⟩

def firstTrue {α : Type} (b : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if b x then some 0 else (firstTrue b xs).map Nat.succ

def FirstAt {α : Type} (P : α → Prop) : List α → Nat → Prop
  | [], _ => False
  | x :: _, 0 => P x
  | x :: xs, k + 1 => ¬ P x ∧ FirstAt P xs k

theorem firstTrue_iff {α : Type} (b : α → Bool) (P : α → Prop)
    (xs : List α) (k : Nat) (h : ∀ x ∈ xs, b x = true ↔ P x) :
    firstTrue b xs = some k ↔ FirstAt P xs k := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [firstTrue, FirstAt]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh : ∀ y ∈ xs, b y = true ↔ P y :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    cases hb : b x with
    | true =>
      have hp : P x := hx.mp hb
      cases k <;> simp [firstTrue, FirstAt, hb, hp]
    | false =>
      have hn : ¬ P x := by
        intro hp
        have ht := hx.mpr hp
        simp [hb] at ht
      cases k with
      | zero =>
        cases ht : firstTrue b xs <;> simp [firstTrue, FirstAt, hb, hn, ht]
      | succ k =>
        have hi := ih (k := k) hh
        cases ht : firstTrue b xs <;>
          simpa [firstTrue, FirstAt, hb, hn, ht] using hi

def binaryForm : RungRegime :=
  ⟨2, [2], [(0, [0, 0])], [], []⟩

def unaryOnBinary : RungRegime :=
  ⟨2, [2], [(0, [0])], [], []⟩

theorem binaryForm_wf : wf binaryForm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : i = (0, [0, 0]) := by simpa [binaryForm] using hi
    subst i
    refine ⟨by decide, by decide, ?_⟩
    intro d hd
    have h : d = 0 := by simpa using hd
    subst d
    decide
  · simp [binaryForm]
  · simp [binaryForm]
  · intro a ha
    have h : a = 2 := by simpa [binaryForm] using ha
    subst a
    decide

theorem binaryForm_separable : separable binaryForm 0 1 := by
  refine ⟨⟨0, [none, none]⟩, ?_, ?_⟩
  · refine ⟨by decide, by decide, by simp, ?_⟩
    intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial
  · change ¬ (derivableRung binaryForm (0, [0, 0]) ↔
              derivableRung binaryForm (0, [1, 1]))
    decide

theorem binaryForm_unary_false : unarySeparatedBool binaryForm 0 1 = false := by decide

theorem unaryOnBinary_not_wf : ¬ wf unaryOnBinary := by
  intro h
  have hl := (h.1 (0, [0]) (by decide)).2.1
  change 1 = 2 at hl
  cases hl

theorem unaryOnBinary_unary_true : unarySeparatedBool unaryOnBinary 0 1 = true := by decide

theorem unaryOnBinary_not_separable : ¬ separable unaryOnBinary 0 1 := by
  rintro ⟨c, hc, hn⟩
  have hf : c.form < 1 := hc.1
  have hz : c.form = 0 := by omega
  have hl : c.slots.length = 2 := by
    simpa [unaryOnBinary, hz, List.getD] using hc.2.1
  have hnot (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
    intro hd
    rcases hd with hm | hm
    · have he : plugCtx c d = (0, [0]) := by simpa [unaryOnBinary] using hm
      have hh : c.slots.length = 1 := by
        simpa [plugCtx] using congrArg (fun q : Nat × List Nat => q.2.length) he
      omega
    · simpa [unaryOnBinary] using hm
  exact hn ⟨fun h => False.elim (hnot 0 h), fun h => False.elim (hnot 1 h)⟩

end Rung
end RG2

#check RG2.Probe.merge_eq_iff
#print axioms RG2.Probe.merge_eq_iff
#check RG2.Probe.eqv_mono
#print axioms RG2.Probe.eqv_mono
#check RG2.Probe.cls_eq_cons
#print axioms RG2.Probe.cls_eq_cons
#check RG2.Probe.cls_eq_of_positive
#print axioms RG2.Probe.cls_eq_of_positive
#check RG2.Probe.cls_eq_of_eqvSame
#print axioms RG2.Probe.cls_eq_of_eqvSame
#check RG2.Probe.eqvSame_of_cls_eq
#print axioms RG2.Probe.eqvSame_of_cls_eq
#check RG2.Probe.eqvSame_iff_closureEval
#print axioms RG2.Probe.eqvSame_iff_closureEval
#check RG2.Probe.eqvSame_respected
#print axioms RG2.Probe.eqvSame_respected
#check RG2.Probe.consistent_factors_cls
#print axioms RG2.Probe.consistent_factors_cls
#check RG2.Probe.consistent_cls_of_consistent
#print axioms RG2.Probe.consistent_cls_of_consistent
#check RG2.Probe.acquires_implies_fixes
#print axioms RG2.Probe.acquires_implies_fixes
#check RG2.Probe.fixes_implies_closureEval_acquires
#print axioms RG2.Probe.fixes_implies_closureEval_acquires
#check RG2.Probe.fixes_iff_closureEval_acquires
#print axioms RG2.Probe.fixes_iff_closureEval_acquires
#check RG2.Probe.fixes_iff_exists_sharp_eval
#print axioms RG2.Probe.fixes_iff_exists_sharp_eval
#check RG2.Probe.fixes_of_cls_total
#print axioms RG2.Probe.fixes_of_cls_total
#check RG2.Probe.chain_length
#print axioms RG2.Probe.chain_length
#check RG2.Probe.chain_fixes
#print axioms RG2.Probe.chain_fixes
#check RG2.Probe.chain_sharp
#print axioms RG2.Probe.chain_sharp
#check RG2.Probe.chain_lookup_miss
#print axioms RG2.Probe.chain_lookup_miss
#check RG2.Probe.chain_sameT_not_sharp
#print axioms RG2.Probe.chain_sameT_not_sharp
#check RG2.Probe.bridge_fixes
#print axioms RG2.Probe.bridge_fixes
#check RG2.Probe.bridge_hit
#print axioms RG2.Probe.bridge_hit
#check RG2.Probe.bridge_restricted_miss
#print axioms RG2.Probe.bridge_restricted_miss
#check RG2.Rung.getD_mem
#print axioms RG2.Rung.getD_mem
#check RG2.Rung.wfCtx_arity_one_slots
#print axioms RG2.Rung.wfCtx_arity_one_slots
#check RG2.Rung.plugCtx_arity_one
#print axioms RG2.Rung.plugCtx_arity_one
#check RG2.Rung.unary_ctx_wf
#print axioms RG2.Rung.unary_ctx_wf
#check RG2.Rung.decide_disagreement
#print axioms RG2.Rung.decide_disagreement
#check RG2.Rung.unarySeparatedBool_iff_separable_of_arity_one
#print axioms RG2.Rung.unarySeparatedBool_iff_separable_of_arity_one
#check RG2.Rung.not_unarySeparatedBool_iff_collapsed_of_arity_one
#print axioms RG2.Rung.not_unarySeparatedBool_iff_collapsed_of_arity_one
#check RG2.Rung.unary_label_transport
#print axioms RG2.Rung.unary_label_transport
#check RG2.Rung.any_transport
#print axioms RG2.Rung.any_transport
#check RG2.Rung.firstTrue_iff
#print axioms RG2.Rung.firstTrue_iff
#check RG2.Rung.binaryForm_wf
#print axioms RG2.Rung.binaryForm_wf
#check RG2.Rung.binaryForm_separable
#print axioms RG2.Rung.binaryForm_separable
#check RG2.Rung.binaryForm_unary_false
#print axioms RG2.Rung.binaryForm_unary_false
#check RG2.Rung.unaryOnBinary_not_wf
#print axioms RG2.Rung.unaryOnBinary_not_wf
#check RG2.Rung.unaryOnBinary_unary_true
#print axioms RG2.Rung.unaryOnBinary_unary_true
#check RG2.Rung.unaryOnBinary_not_separable
#print axioms RG2.Rung.unaryOnBinary_not_separable
