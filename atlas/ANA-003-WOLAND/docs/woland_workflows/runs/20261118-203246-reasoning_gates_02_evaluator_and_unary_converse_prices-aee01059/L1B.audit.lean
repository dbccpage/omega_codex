namespace RG2

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (t : Tr) (x y : Nat) : Bool :=
  decide (x = y) || t.any (fun e => isPair e x y && e.2.2)

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (t : Tr) (p : Nat → Nat) :=
  ∀ e ∈ t, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (t : Tr) :=
  ∀ p q, Consistent t p → Consistent t q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def merge (c : Nat → Nat) (u v z : Nat) :=
  if c z = c v then c u else c z

def cls : Tr → Nat → Nat
  | [], z => z
  | (u,v,true)::t, z => merge (cls t) u v z
  | (_,_,false)::t, z => cls t z

def closureEval (t : Tr) : Eval := fun x y => decide (cls t x = cls t y)

inductive EqvSame (t : Tr) : Nat → Nat → Prop where
  | idn (x) : EqvSame t x x
  | pos {x y} : (x,y,true) ∈ t → EqvSame t x y
  | rev {x y} : EqvSame t x y → EqvSame t y x
  | seq {x y z} : EqvSame t x y → EqvSame t y z → EqvSame t x z

private theorem liftRel {t : Tr} {x y} {a : Nat × Nat × Bool}
    (h : EqvSame t x y) : EqvSame (a::t) x y := by
  induction h with
  | idn => exact .idn _
  | pos hm => exact .pos (List.mem_cons_of_mem _ hm)
  | rev _ ih => exact .rev ih
  | seq _ _ ih ik => exact .seq ih ik

private theorem posEq (t : Tr) (x y : Nat) :
    (x,y,true) ∈ t → cls t x = cls t y := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rcases a with ⟨u,v,b⟩
    intro h
    rcases List.mem_cons.mp h with head | tail
    · cases head
      simp [cls, merge]
    · have eq := ih tail
      cases b <;> simp [cls, merge, eq]

private theorem relEq {t : Tr} {x y} (h : EqvSame t x y) :
    cls t x = cls t y := by
  induction h with
  | idn => rfl
  | pos hm => exact posEq _ _ _ hm
  | rev _ ih => exact ih.symm
  | seq _ _ ih ik => exact ih.trans ik

private theorem toRep (t : Tr) (x : Nat) : EqvSame t x (cls t x) := by
  induction t generalizing x with
  | nil => exact .idn _
  | cons a t ih =>
    rcases a with ⟨u,v,b⟩
    cases b with
    | false => exact liftRel (ih x)
    | true =>
      change EqvSame _ x (merge (cls t) u v x)
      unfold merge
      split
      next he =>
        have hx : EqvSame ((u,v,true)::t) x (cls t x) := liftRel (ih x)
        rw [he] at hx
        have huv : EqvSame ((u,v,true)::t) u v := .pos (by simp)
        exact .seq (.seq hx (.rev (liftRel (ih v))))
          (.seq (.rev huv) (liftRel (ih u)))
      next _ => exact liftRel (ih x)

private theorem eqRel {t : Tr} {x y} (h : cls t x = cls t y) :
    EqvSame t x y := by
  have hx := toRep t x
  rw [h] at hx
  exact .seq hx (.rev (toRep t y))

theorem eqvSame_iff_closureEval {t : Tr} {x y} :
    EqvSame t x y ↔ closureEval t x y = true := by
  simpa [closureEval] using
    (Iff.intro (@relEq t x y) (@eqRel t x y))

theorem consistent_factors_cls {t : Tr} {p : Nat → Nat} {x y}
    (hc : Consistent t p) (he : cls t x = cls t y) : p x = p y := by
  have path := eqRel he
  clear he
  induction path with
  | idn => rfl
  | pos hm => exact of_decide_eq_true (hc _ hm)
  | rev _ ih => exact ih.symm
  | seq _ _ ih ik => exact ih.trans ik

theorem consistent_cls_of_consistent {t : Tr} {p : Nat → Nat}
    (hc : Consistent t p) : Consistent t (cls t) := by
  intro e hm
  rcases e with ⟨u,v,b⟩
  cases b with
  | true =>
    change decide (cls t u = cls t v) = true
    simp [posEq t u v hm]
  | false =>
    have hp := hc _ hm
    change decide (p u = p v) = false at hp
    have hn : cls t u ≠ cls t v := by
      intro he
      simp [consistent_factors_cls hc he] at hp
    change decide (cls t u = cls t v) = false
    simp [hn]

theorem fixes_implies_closureEval_acquires (n : Nat) (t : Tr) (hf : Fixes n t) :
    ∀ p, Consistent t p → Sharp n (closureEval t) p := by
  intro p hp x hx y hy
  simpa [closureEval] using
    (hf (cls t) p (consistent_cls_of_consistent hp) hp x hx y hy)

theorem acquires_implies_fixes {n : Nat} {t : Tr} {E : Eval}
    (h : ∀ p, Consistent t p → Sharp n E p) : Fixes n t := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_iff_closureEval_acquires {n : Nat} {t : Tr} :
    Fixes n t ↔ ∀ p, Consistent t p → Sharp n (closureEval t) p :=
  ⟨fixes_implies_closureEval_acquires n t, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval {n : Nat} {t : Tr} :
    Fixes n t ↔ ∃ E : Eval, ∀ p, Consistent t p → Sharp n E p :=
  ⟨fun h => ⟨_, fixes_implies_closureEval_acquires n t h⟩,
   fun ⟨_,h⟩ => acquires_implies_fixes h⟩

def T_chain : Tr := [(0,1,true),(1,2,true)]
def T_bridge : Tr := [(0,2,true),(1,2,true)]

private theorem flatFix {n : Nat} {t : Tr}
    (h : ∀ x, x < n → cls t x = cls t 0) : Fixes n t := by
  intro p q hp hq x hx y hy
  have eq := (h x hx).trans (h y hy).symm
  exact ⟨fun _ => consistent_factors_cls hq eq,
    fun _ => consistent_factors_cls hp eq⟩

theorem chain_fixture :
    T_chain.length = 2 ∧ T_chain.length < 3 ∧ Fixes 3 T_chain ∧
    Sharp 3 (closureEval T_chain) (fun _ => 0) ∧
    sameT T_chain 0 2 = false ∧ ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  have flat (x : Nat) (hx : x < 3) : cls T_chain x = cls T_chain 0 := by
    have hs : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hs with h|h|h <;> subst x <;> decide
  refine ⟨rfl, by decide, flatFix flat, ?_, by decide, ?_⟩
  · intro x hx y hy
    simp [closureEval, (flat x hx).trans (flat y hy).symm]
  · intro h
    have bad := (h 0 (by decide) 2 (by decide)).mpr rfl
    exact Bool.noConfusion bad

theorem bridge_fixture :
    Fixes 2 T_bridge ∧ closureEval T_bridge 0 1 = true ∧
    closureEval (T_bridge.filter (fun e => decide (e.1 < 2 ∧ e.2.1 < 2))) 0 1 = false := by
  refine ⟨flatFix ?_, by decide, by decide⟩
  intro x hx
  have hs : x = 0 ∨ x = 1 := by omega
  rcases hs with h|h <;> subst x <;> decide

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) :=
  (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (p : Nat × List Nat) : Prop :=
  p ∈ r.insts ∨ p.1 ∈ r.rules

instance (r : RungRegime) (p : Nat × List Nat) : Decidable (derivableRung r p) := by
  unfold derivableRung
  infer_instance

def wf (r : RungRegime) : Prop :=
  (∀ a ∈ r.forms, 1 ≤ a) ∧
  (∀ p ∈ r.insts, p.1 < r.forms.length ∧
     p.2.length = r.forms.getD p.1 0 ∧ ∀ d ∈ p.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ p ∈ r.reqs, p.1 < p.2 ∧ p.2 < r.data)

def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some i => i < n

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
    none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) :=
  (List.range r.forms.length).any (fun f =>
    decide (derivableRung r (f,[i])) != decide (derivableRung r (f,[j])))

def AllArityOne (r : RungRegime) := ∀ a ∈ r.forms, a = 1

private theorem oneAt : ∀ (l : List Nat) (f : Nat),
    (∀ a ∈ l, a = 1) → f < l.length → l.getD f 0 = 1
  | [], _, _, hf => by simp at hf
  | a::_, 0, h, _ => h a (by simp)
  | _::l, f+1, h, hf =>
    oneAt l f (fun a ha => h a (by simp [ha])) (by simpa using hf)

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] := by
  have hl := hc.2.1.trans (oneAt _ _ ha hc.1)
  have hm := hc.2.2.1
  cases he : c.slots with
  | nil => simp [he] at hl
  | cons s ss =>
    cases ss with
    | nil =>
      have hs : (none : Option Nat) = s := by simpa [he] using hm
      rw [← hs]
    | cons v vs => simp [he] at hl

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form,[d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

private theorem bitDiff (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime}
    (_hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,hf,hd⟩
    have b := List.mem_range.mp hf
    refine ⟨⟨f,[none]⟩, ?_, (bitDiff _ _).mp hd⟩
    exact ⟨b, (oneAt _ _ ha b).symm, by simp, by simp [slotOk]⟩
  · rintro ⟨c,hc,hn⟩
    simp only [plugCtx_arity_one ha hc] at hn
    exact ⟨c.form, List.mem_range.mpr hc.1, (bitDiff _ _).mpr hn⟩

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime}
    (hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have pos := unarySeparatedBool_iff_separable_of_arity_one hw ha i j
  constructor
  · intro h c hc
    by_cases eq : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j)
    · exact eq
    · have e := pos.mpr ⟨c,hc,eq⟩
      simp [h] at e
  · intro h
    cases he : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      obtain ⟨c,hc,hn⟩ := pos.mp he
      exact False.elim (hn (h c hc))

def binaryForm : RungRegime := ⟨3,[2],[(0,[0,0])],[],[]⟩
def unaryOnBinary : RungRegime := ⟨3,[2],[(0,[0])],[],[]⟩

theorem binary_fixture :
    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [wf, binaryForm, List.getD]
  · refine ⟨⟨0,[none,none]⟩, ?_, ?_⟩
    · simp [wfCtx,binaryForm,slotOk,List.getD]
    · decide

theorem malformed_fixture :
    ¬ wf unaryOnBinary ∧ unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · intro hw
    have h := (hw.2.1 (0,[0]) (by decide)).2.1
    exact (by decide : ([0] : List Nat).length ≠ 2) h
  · rintro ⟨c,hc,hn⟩
    have hf := hc.1
    change c.form < 1 at hf
    have f : c.form = 0 := by omega
    have hl := hc.2.1
    rw [f] at hl
    change c.slots.length = 2 at hl
    have no (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
      intro h
      rcases h with m|m
      · have e : plugCtx c d = (0,[0]) := by simpa [unaryOnBinary] using m
        have len := congrArg (fun p : Nat × List Nat => p.2.length) e
        simp [plugCtx, hl] at len
      · exact List.not_mem_nil m
    exact hn ⟨fun h => False.elim (no 0 h), fun h => False.elim (no 1 h)⟩

theorem any_missed_pair {r : RungRegime} (hw : wf r) (ha : AllArityOne r)
    (qs : List (Nat × Nat)) :
    qs.any (fun q => !unarySeparatedBool r q.1 q.2) = true ↔
      ∃ q ∈ qs, collapsed r q.1 q.2 := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q,hm,h⟩
    exact ⟨q,hm,(not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha _ _).mp
      (by simpa using h)⟩
  · rintro ⟨q,hm,h⟩
    refine ⟨q,hm,?_⟩
    simp [(not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha _ _).mpr h]

def first? {α : Type} (b : α → Bool) : List α → Option Nat
  | [] => none
  | x::xs => if b x then some 0 else (first? b xs).map Nat.succ

def FirstAt {α : Type} (P : α → Prop) : List α → Nat → Prop
  | [], _ => False
  | x::_, 0 => P x
  | x::xs, k+1 => ¬ P x ∧ FirstAt P xs k

theorem first_scan {α : Type} (b : α → Bool) (P : α → Prop) (xs : List α)
    (h : ∀ x ∈ xs, b x = true ↔ P x) (k : Nat) :
    first? b xs = some k ↔ FirstAt P xs k := by
  induction xs generalizing k with
  | nil => simp [first?, FirstAt]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases he : b x with
    | true =>
      have hp := head.mp he
      cases k <;> simp [first?, FirstAt, he, hp]
    | false =>
      have hn : ¬ P x := fun hp => Bool.noConfusion (he.symm.trans (head.mpr hp))
      cases k with
      | zero =>
        cases e : first? b xs <;> simp [first?, FirstAt, he, hn, e]
      | succ k =>
        have recIff := tail k
        cases e : first? b xs <;>
          simpa [first?, FirstAt, he, hn, e] using recIff

end RG2

#check RG2.eqvSame_iff_closureEval
#print axioms RG2.eqvSame_iff_closureEval
#check RG2.consistent_factors_cls
#print axioms RG2.consistent_factors_cls
#check RG2.consistent_cls_of_consistent
#print axioms RG2.consistent_cls_of_consistent
#check RG2.fixes_implies_closureEval_acquires
#print axioms RG2.fixes_implies_closureEval_acquires
#check RG2.acquires_implies_fixes
#print axioms RG2.acquires_implies_fixes
#check RG2.fixes_iff_closureEval_acquires
#print axioms RG2.fixes_iff_closureEval_acquires
#check RG2.fixes_iff_exists_sharp_eval
#print axioms RG2.fixes_iff_exists_sharp_eval
#check RG2.chain_fixture
#print axioms RG2.chain_fixture
#check RG2.bridge_fixture
#print axioms RG2.bridge_fixture
#check RG2.wfCtx_arity_one_slots
#print axioms RG2.wfCtx_arity_one_slots
#check RG2.plugCtx_arity_one
#print axioms RG2.plugCtx_arity_one
#check RG2.unarySeparatedBool_iff_separable_of_arity_one
#print axioms RG2.unarySeparatedBool_iff_separable_of_arity_one
#check RG2.not_unarySeparatedBool_iff_collapsed_of_arity_one
#print axioms RG2.not_unarySeparatedBool_iff_collapsed_of_arity_one
#check RG2.binary_fixture
#print axioms RG2.binary_fixture
#check RG2.malformed_fixture
#print axioms RG2.malformed_fixture
#check RG2.any_missed_pair
#print axioms RG2.any_missed_pair
#check RG2.first_scan
#print axioms RG2.first_scan
