namespace RG2

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (t : Tr) (x y : Nat) : Bool :=
  decide (x = y) || t.any (fun e => isPair e x y && e.2.2)

def entries (u v : Nat) : List Tr := [[], [(u,v,true)], [(u,v,false)]]

def scan3 : List Tr :=
  (entries 0 1).flatMap fun a =>
    (entries 0 2).flatMap fun b =>
      (entries 1 2).map fun c => a ++ b ++ c

def raw (t : Tr) : Bool :=
  (List.range 3).any fun x => (List.range 3).any fun y =>
    (List.range 3).any fun z => sameT t x y && sameT t y z && !(sameT t x z)

theorem raw_iff (t : Tr) : raw t = true ↔
    ∃ x < 3, ∃ y < 3, ∃ z < 3,
      sameT t x y = true ∧ sameT t y z = true ∧ sameT t x z = false := by
  simp [raw, List.any_eq_true, and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_count :
    scan3.length = 27 ∧ scan3.Nodup ∧
    (scan3.filter raw).length = 6 ∧ (scan3.filter raw).length ≠ 3 := by
  decide

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) : Prop :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (t : Tr) (p : Nat → Nat) : Prop :=
  ∀ e ∈ t, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (t : Tr) : Prop :=
  ∀ p q, Consistent t p → Consistent t q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def extra : Tr := [(0,1,true),(0,2,false),(1,2,true)]

theorem extra_fixture :
    extra ∈ scan3 ∧ extra.length = 3 ∧ raw extra = true ∧
    ∀ p, ¬ Consistent extra p := by
  refine ⟨by decide, rfl, by decide, ?_⟩
  intro p hp
  have a : p 0 = p 1 := of_decide_eq_true (hp (0,1,true) (by decide))
  have b : p 1 = p 2 := of_decide_eq_true (hp (1,2,true) (by decide))
  have no := hp (0,2,false) (by decide)
  change decide (p 0 = p 2) = false at no
  simp [a.trans b] at no

def cls : Tr → Nat → Nat
  | [], z => z
  | (u,v,true)::t, z =>
    let c := cls t
    if c z = c v then c u else c z
  | (_,_,false)::t, z => cls t z

def closureEval (t : Tr) : Eval := fun x y => decide (cls t x = cls t y)

inductive EqvSame (t : Tr) : Nat → Nat → Prop where
  | refl (x) : EqvSame t x x
  | pos {x y} : (x,y,true) ∈ t → EqvSame t x y
  | symm {x y} : EqvSame t x y → EqvSame t y x
  | trans {x y z} : EqvSame t x y → EqvSame t y z → EqvSame t x z

private theorem up {t : Tr} {a : Nat × Nat × Bool} {x y}
    (h : EqvSame t x y) : EqvSame (a::t) x y := by
  induction h with
  | refl => exact .refl _
  | pos hm => exact .pos (List.mem_cons_of_mem _ hm)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik

private theorem posEq {t : Tr} {x y : Nat} (h : (x,y,true) ∈ t) :
    cls t x = cls t y := by
  induction t with
  | nil => simp at h
  | cons e t ih =>
    rcases List.mem_cons.mp h with head | tail
    · subst e
      simp [cls]
    · have he := ih tail
      rcases e with ⟨u,v,b⟩
      cases b <;> simp [cls, he]

private theorem relEq {t : Tr} {x y} (h : EqvSame t x y) :
    cls t x = cls t y := by
  induction h with
  | refl => rfl
  | pos hm => exact posEq hm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

private theorem toRep (t : Tr) (x : Nat) : EqvSame t x (cls t x) := by
  induction t generalizing x with
  | nil => exact .refl _
  | cons e t ih =>
    rcases e with ⟨u,v,b⟩
    cases b with
    | false => exact up (ih x)
    | true =>
      change EqvSame ((u,v,true)::t) x
        (if cls t x = cls t v then cls t u else cls t x)
      split
      next he =>
        have hx : EqvSame ((u,v,true)::t) x (cls t x) := up (ih x)
        rw [he] at hx
        have huv : EqvSame ((u,v,true)::t) u v := .pos (by simp)
        exact .trans (.trans hx (.symm (up (ih v))))
          (.trans (.symm huv) (up (ih u)))
      next _ => exact up (ih x)

private theorem eqRel {t : Tr} {x y} (h : cls t x = cls t y) :
    EqvSame t x y := by
  have hx := toRep t x
  rw [h] at hx
  exact .trans hx (.symm (toRep t y))

theorem eqvSame_iff_closureEval {t : Tr} {x y} :
    EqvSame t x y ↔ closureEval t x y = true := by
  simpa [closureEval] using (Iff.intro (@relEq t x y) (@eqRel t x y))

private theorem respects {t : Tr} {p : Nat → Nat} {x y}
    (hp : Consistent t p) (h : EqvSame t x y) : p x = p y := by
  induction h with
  | refl => rfl
  | pos hm => exact of_decide_eq_true (hp _ hm)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem consistent_factors_cls {t : Tr} {p : Nat → Nat} {x y}
    (hp : Consistent t p) (h : cls t x = cls t y) : p x = p y :=
  respects hp (eqRel h)

theorem consistent_cls_of_consistent {t : Tr} {p : Nat → Nat}
    (hp : Consistent t p) : Consistent t (cls t) := by
  intro e hm
  rcases e with ⟨u,v,b⟩
  cases b with
  | true =>
    change decide (cls t u = cls t v) = true
    simp [posEq hm]
  | false =>
    have h := hp _ hm
    change decide (p u = p v) = false at h
    have no : cls t u ≠ cls t v := by
      intro eq
      simp [consistent_factors_cls hp eq] at h
    change decide (cls t u = cls t v) = false
    simp [no]

theorem fixes_implies_closureEval_acquires (n : Nat) (t : Tr) (hf : Fixes n t) :
    ∀ p, Consistent t p → Sharp n (closureEval t) p := by
  intro p hp x hx y hy
  simpa [closureEval] using hf (cls t) p (consistent_cls_of_consistent hp) hp x hx y hy

theorem acquires_implies_fixes {n : Nat} {t : Tr} {E : Eval}
    (h : ∀ p, Consistent t p → Sharp n E p) : Fixes n t := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_iff_closureEval_acquires (n : Nat) (t : Tr) :
    Fixes n t ↔ ∀ p, Consistent t p → Sharp n (closureEval t) p :=
  ⟨fixes_implies_closureEval_acquires n t, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval (n : Nat) (t : Tr) :
    Fixes n t ↔ ∃ E : Eval, ∀ p, Consistent t p → Sharp n E p :=
  ⟨fun h => ⟨closureEval t, fixes_implies_closureEval_acquires n t h⟩,
   fun ⟨_,h⟩ => acquires_implies_fixes h⟩

def T_chain : Tr := [(0,1,true),(1,2,true)]
def T_bridge : Tr := [(0,2,true),(1,2,true)]

private theorem flatFix {n : Nat} {t : Tr}
    (h : ∀ x, x < n → cls t x = cls t 0) : Fixes n t := by
  intro p q hp hq x hx y hy
  have eq := (h x hx).trans (h y hy).symm
  exact ⟨fun _ => consistent_factors_cls hq eq, fun _ => consistent_factors_cls hp eq⟩

theorem chain_fixture :
    T_chain.length = 2 ∧ T_chain.length < 3 ∧ Fixes 3 T_chain ∧
    Sharp 3 (closureEval T_chain) (fun _ => 0) ∧
    sameT T_chain 0 2 = false ∧ ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  have flat (x : Nat) (hx : x < 3) : cls T_chain x = cls T_chain 0 := by
    have hs : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hs with e | e | e <;> subst x <;> decide
  refine ⟨rfl, by decide, flatFix flat, ?_, by decide, ?_⟩
  · intro x hx y hy
    simp [closureEval, (flat x hx).trans (flat y hy).symm]
  · intro h
    have bad := (h 0 (by decide) 2 (by decide)).mpr rfl
    change false = true at bad
    cases bad

theorem bridge_fixture :
    Fixes 2 T_bridge ∧ closureEval T_bridge 0 1 = true ∧
    closureEval (T_bridge.filter (fun e => decide (e.1 < 2 ∧ e.2.1 < 2))) 0 1 = false := by
  refine ⟨flatFix ?_, by decide, by decide⟩
  intro x hx
  have hs : x = 0 ∨ x = 1 := by omega
  rcases hs with e | e <;> subst x <;> decide

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) := (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (p : Nat × List Nat) : Prop :=
  p ∈ r.insts ∨ p.1 ∈ r.rules

instance (r : RungRegime) (p : Nat × List Nat) : Decidable (derivableRung r p) := by
  unfold derivableRung
  infer_instance

def wf (r : RungRegime) : Prop :=
  (∀ p ∈ r.insts, p.1 < r.forms.length ∧ p.2.length = r.forms.getD p.1 0 ∧
    ∀ d ∈ p.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ p ∈ r.reqs, p.1 < p.2 ∧ p.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some d => d < n

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
  none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) : Bool :=
  (List.range r.forms.length).any (fun f =>
    decide (derivableRung r (f,[i])) != decide (derivableRung r (f,[j])))

def AllArityOne (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 1

private theorem oneAt : ∀ (l : List Nat) (f : Nat),
    (∀ a ∈ l, a = 1) → f < l.length → l.getD f 0 = 1
  | [], _, _, hf => by simp at hf
  | a::_, 0, h, _ => h a (by simp)
  | a::l, f+1, h, hf =>
    oneAt l f (fun z hz => h z (List.mem_cons_of_mem a hz)) (by simpa using hf)

private theorem singletonHole (ss : List (Option Nat)) (hl : ss.length = 1)
    (hm : none ∈ ss) : ss = [none] := by
  cases ss with
  | nil => simp at hm
  | cons s tail =>
    cases tail with
    | nil =>
      have h : none = s := by simpa using hm
      exact congrArg (fun z => [z]) h.symm
    | cons v vs => simp at hl

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] :=
  singletonHole _ (hc.2.1.trans (oneAt _ _ ha hc.1)) hc.2.2.1

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form,[d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

private theorem diff (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime}
    (_hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,hf,hd⟩
    have b := List.mem_range.mp hf
    refine ⟨⟨f,[none]⟩, ?_, (diff _ _).mp hd⟩
    refine ⟨b, (oneAt _ _ ha b).symm, by simp, ?_⟩
    intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial
  · rintro ⟨c,hc,hn⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j] at hn
    exact ⟨c.form, List.mem_range.mpr hc.1, (diff _ _).mpr hn⟩

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime}
    (hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have pos := unarySeparatedBool_iff_separable_of_arity_one hw ha i j
  constructor
  · intro hb c hc
    if eq : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j) then
      exact eq
    else
      have ht := pos.mpr ⟨c,hc,eq⟩
      simp [hb] at ht
  · intro h
    cases hb : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      obtain ⟨c,hc,hn⟩ := pos.mp hb
      exact False.elim (hn (h c hc))

def binaryForm : RungRegime := ⟨3,[2],[(0,[0,0])],[],[]⟩
def unaryOnBinary : RungRegime := ⟨3,[2],[(0,[0])],[],[]⟩

theorem binary_fixture :
    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [wf,binaryForm,List.getD]
  · refine ⟨⟨0,[none,none]⟩, ?_, ?_⟩
    · simp [wfCtx,binaryForm,slotOk,List.getD]
    · change ¬ (derivableRung binaryForm (0,[0,0]) ↔ derivableRung binaryForm (0,[1,1]))
      decide

theorem malformed_fixture :
    ¬ wf unaryOnBinary ∧ unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · intro hw
    have h := (hw.1 (0,[0]) (by decide)).2.1
    change 1 = 2 at h
    cases h
  · rintro ⟨c,hc,hn⟩
    have hf : c.form < 1 := hc.1
    have hz : c.form = 0 := by omega
    have hl := hc.2.1
    rw [hz] at hl
    change c.slots.length = 2 at hl
    have no (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
      intro hd
      rcases hd with m | m
      · have e : plugCtx c d = (0,[0]) := by simpa [unaryOnBinary] using m
        have len := congrArg (fun p : Nat × List Nat => p.2.length) e
        simp [plugCtx,hl] at len
      · simp [unaryOnBinary] at m
    exact hn ⟨fun h => False.elim (no 0 h), fun h => False.elim (no 1 h)⟩

end RG2

#check RG2.raw_iff
#print axioms RG2.raw_iff
#check RG2.raw_count
#print axioms RG2.raw_count
#check RG2.extra_fixture
#print axioms RG2.extra_fixture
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
