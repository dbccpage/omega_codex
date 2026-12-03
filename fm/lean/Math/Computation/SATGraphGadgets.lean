import Computation.LocalTableau

namespace OmegaCodex.Computation.SATGraphGadgets

abbrev Lit (α : Type) := α × Bool
abbrev Triple (α : Type) := Lit α × Lit α × Lit α

/-- The sign is true for a positive literal. -/
def val (a : α → Bool) (l : Lit α) := if l.2 then a l.1 else !(a l.1)
def nae (x y z : Bool) := !(x == y && y == z)
def holds (a : α → Bool) (t : Triple α) := nae (val a t.1) (val a t.2.1) (val a t.2.2) = true
def Satisfies (a : α → Bool) (f : List (List (Lit α))) :=
  ∀ c ∈ f, c.any (val a) = true

inductive Wire (α : Type) where
  | input (i : α)
  | flag (suffix : List (Lit α))
  deriving DecidableEq

def flag (c : List (Lit α)) : Lit (Wire α) := (.flag c,true)
def bot : Lit (Wire α) := flag []
def chain : List (Lit α) → List (Triple (Wire α))
  | [] => []
  | l::ls => ((.input l.1,l.2), flag ls, (.flag (l::ls),false)) :: chain ls

def clauses (f : List (List (Lit α))) : List (Triple (Wire α)) :=
  f.flatMap fun c => (flag c,bot,bot) :: chain c

private theorem or_gate (x y : Bool) : nae x y (!(x || y)) = true := by cases x <;> cases y <;> decide

private theorem propagate_bit : ∀ (i pol out z : Bool),
    (if pol then Bool.xor i z else !(Bool.xor i z)) = false →
    nae (if pol then i else !i) z (!out) = true → out = z := by decide

theorem cnf_to_nae (f : List (List (Lit α))) :
    (∃ a, Satisfies a f) ↔ ∃ b, ∀ t ∈ clauses f, holds b t := by
  constructor
  · rintro ⟨a,ha⟩
    let b : Wire α → Bool | .input i => a i | .flag c => c.any (val a)
    have hc (c : List (Lit α)) : ∀ t ∈ chain c, holds b t := by
      induction c with
      | nil => simp [chain]
      | cons l ls ih =>
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hm
        · exact or_gate (val a l) (ls.any (val a))
        · exact ih t hm
    refine ⟨b,?_⟩
    intro t ht
    obtain ⟨c,hm,ht⟩ := List.mem_flatMap.mp ht
    rcases List.mem_cons.mp ht with rfl | hh
    · simp [b,holds,flag,bot,val,nae,ha c hm]
    · exact hc c t hh
  · rintro ⟨b,hb⟩
    let flip := b (.flag [])
    let a := fun i => Bool.xor (b (.input i)) flip
    have propagate (c : List (Lit α)) (hh : ∀ t ∈ chain c, holds b t) :
        b (.flag c) ≠ flip → c.any (val a) = true := by
      induction c with
      | nil => intro h; exact False.elim (h rfl)
      | cons l ls ih =>
        have head := hh _ (List.mem_cons_self ..)
        have tail := ih (fun t hm => hh t (List.mem_cons_of_mem _ hm))
        intro out
        cases hl : val a l with
        | true => simp [hl]
        | false =>
          have diff : b (.flag ls) ≠ flip := by
            intro he
            unfold holds at head
            rcases l with ⟨i,s⟩
            apply out
            apply propagate_bit (b (.input i)) s _ flip hl
            simpa only [val,flag,he,if_true,Bool.false_eq_true,if_false] using head
          simp [tail diff]
    refine ⟨a,?_⟩
    intro c hm
    have allc (t) (h : t ∈ (flag c,bot,bot)::chain c) := hb t (List.mem_flatMap.mpr ⟨c,hm,h⟩)
    have last := allc _ (List.mem_cons_self ..)
    apply propagate c (fun t h => allc t (List.mem_cons_of_mem _ h))
    intro eq
    unfold holds at last
    simp [val,flag,bot,nae,flip] at eq last
    simp [eq] at last

theorem chain_size (c : List (Lit α)) : (chain c).length = c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [chain,ih]

theorem clause_count (f : List (List (Lit α))) :
    (clauses f).length = f.length+(f.map List.length).sum := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    unfold clauses at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,chain_size,ih,
      List.map_cons,List.sum_cons]; omega

abbrev CutEdge (α : Type) := Lit α × Lit α
def opp (l : Lit α) : Lit α := (l.1,!l.2)
def pairEdge (l : Lit α) : CutEdge α := (l,opp l)
def cutBlock (t : Triple α) : List (CutEdge α) :=
  let (x,y,z) := t
  [pairEdge x,pairEdge y,pairEdge z,(x,y),(y,z),(z,x)]
def score (a : β → Bool) (edges : List (β × β)) :=
  (edges.map fun (x,y) => if a x = a y then 0 else 1).sum

def cutValue (p q : Bool) : Nat := if p=q then 0 else 1

private theorem six_bits : ∀ (a b c x y z : Bool),
    let k := cutValue a x + (cutValue b y + (cutValue c z +
      (cutValue a b + (cutValue b c + cutValue c a))))
    k ≤ 5 ∧ (k=5 ↔ a≠x ∧ b≠y ∧ c≠z ∧ nae a b c = true) := by decide

private theorem block_cut (a : Lit α → Bool) (t : Triple α) :
    let good := fun l => a l ≠ a (opp l)
    score a (cutBlock t) ≤ 5 ∧
    (score a (cutBlock t)=5 ↔ good t.1 ∧ good t.2.1 ∧ good t.2.2 ∧
      nae (a t.1) (a t.2.1) (a t.2.2) = true) := by
  simpa only [score, cutBlock, pairEdge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,cutValue] using six_bits (a t.1) (a t.2.1) (a t.2.2) (a (opp t.1))
      (a (opp t.2.1)) (a (opp t.2.2))

theorem score_append (a : β → Bool) (es fs : List (β × β)) :
    score a (es++fs) = score a es + score a fs := by simp [score,List.sum_append]

private theorem cut_upper (a : Lit α → Bool) (ts : List (Triple α)) :
    score a (ts.flatMap cutBlock) ≤ 5*ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.flatMap_cons,score_append,List.length_cons,Nat.mul_succ]
    have h := (block_cut a t).1
    omega

private theorem cut_top (a : Lit α → Bool) (ts : List (Triple α)) :
    5*ts.length ≤ score a (ts.flatMap cutBlock) ↔ ∀ t ∈ ts, score a (cutBlock t) = 5 := by
  induction ts with
  | nil => simp [score]
  | cons t ts ih =>
    have hh := (block_cut a t).1
    have ht := cut_upper a ts
    simp only [List.flatMap_cons,score_append,List.length_cons,Nat.mul_succ]
    constructor
    · intro h f hf
      rcases List.mem_cons.mp hf with rfl | hm
      · omega
      · exact ih.mp (by omega) f hm
    · intro h
      have he := h t (List.mem_cons_self ..)
      have hl := ih.mpr fun f hm => h f (List.mem_cons_of_mem _ hm)
      omega

private theorem agrees (a : Lit α → Bool) (l : Lit α) (h : a l ≠ a (opp l)) :
    val (fun i => a (i,true)) l = a l := by
  rcases l with ⟨i,s⟩; cases s
  · change a (i,false) ≠ a (i,true) at h
    change (!(a (i,true))) = a (i,false)
    cases h1 : a (i,true) <;> cases h2 : a (i,false) <;> simp_all
  · rfl

theorem nae_to_cut (ts : List (Triple α)) :
    (∃ b, ∀ t ∈ ts, holds b t) ↔
      ∃ a, 5*ts.length ≤ score a (ts.flatMap cutBlock) := by
  constructor
  · rintro ⟨b,hb⟩
    have oppVal (l : Lit α) : val b l ≠ val b (opp l) := by
      rcases l with ⟨i,s⟩; cases s <;> cases e : b i <;> simp [val,opp,e]
    exact ⟨val b, (cut_top _ _).mpr fun t hm => (block_cut _ t).2.mpr
      ⟨oppVal _,oppVal _,oppVal _,hb t hm⟩⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => a (i,true),?_⟩
    intro t hm
    obtain ⟨h1,h2,h3,h4⟩ := (block_cut _ _).2.mp ((cut_top _ _).mp ha t hm)
    unfold holds; rw [agrees a _ h1,agrees a _ h2,agrees a _ h3]; exact h4

inductive Vertex (α : Type)
  | base
  | pin (l : Lit α)
  | aux (t : Triple α) (i : Fin 3)

abbrev CEdge (α : Type) := Vertex α × Vertex α
def pinEdges (l : Lit α) : List (CEdge α) :=
  [(.base,.pin l),(.base,.pin (opp l)),(.pin l,.pin (opp l))]
def colourBlock (t : Triple α) : List (CEdge α) :=
  let (x,y,z) := t
  let u := Vertex.aux t 0
  let v := Vertex.aux t 1
  let w := Vertex.aux t 2
  pinEdges x ++ pinEdges y ++ pinEdges z ++
    [(u,v),(v,w),(w,u),(u,.pin x),(v,.pin y),(w,.pin z)]

def Proper (a : β → Fin 3) (es : List (β × β)) := ∀ e ∈ es, a e.1 ≠ a e.2
def pinColour (b : Bool) : Fin 3 := if b then 1 else 0
def decode (base value : Fin 3) : Bool :=
  if base=2 then value==1 else value==2

private theorem decode_pair : ∀ b x y : Fin 3, b≠x → b≠y → x≠y → decode b x ≠ decode b y := by decide
private theorem decode_nae : ∀ b x y z u v w : Fin 3,
    b≠x → b≠y → b≠z → u≠v → v≠w → w≠u → u≠x → v≠y → w≠z →
      nae (decode b x) (decode b y) (decode b z) = true := by decide +kernel

def filler (x y z : Bool) (i : Fin 3) : Fin 3 :=
  if x=y then
    if i=0 then pinColour (!x) else if i=1 then 2 else pinColour (!z)
  else if i=0 then pinColour (!x) else if i=1 then pinColour (!y) else 2

private theorem filler_valid : ∀ x y z : Bool, nae x y z = true →
    let f := filler x y z
    f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0 ∧
      f 0 ≠ pinColour x ∧ f 1 ≠ pinColour y ∧ f 2 ≠ pinColour z := by decide

theorem nae_to_colour (ts : List (Triple α)) :
    (∃ b, ∀ t ∈ ts, holds b t) ↔ ∃ a, Proper a (ts.flatMap colourBlock) := by
  constructor
  · rintro ⟨b,hb⟩
    let a : Vertex α → Fin 3
      | .base => 2
      | .pin l => pinColour (val b l)
      | .aux t i => filler (val b t.1) (val b t.2.1) (val b t.2.2) i
    have pin (l : Lit α) : Proper a (pinEdges l) := by
      rcases l with ⟨i,s⟩; cases s <;> cases h : b i <;>
        simp [Proper,pinEdges,a,pinColour,val,opp,h]
    refine ⟨a,?_⟩
    intro e he
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp he
    have aux := filler_valid _ _ _ (hb t ht)
    simp only [colourBlock,List.mem_append] at hm
    rcases hm with ((h|h)|h)|h
    · exact pin _ e h
    · exact pin _ e h
    · exact pin _ e h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact aux.1 | exact aux.2.1 | exact aux.2.2.1 | exact aux.2.2.2.1 | exact aux.2.2.2.2.1 | exact aux.2.2.2.2.2
  · rintro ⟨a,ha⟩
    let get := fun (l : Lit α) => decode (a .base) (a (.pin l))
    refine ⟨fun i => get (i,true),?_⟩
    intro t ht
    have h : Proper a (colourBlock t) := fun e he => ha e (List.mem_flatMap.mpr ⟨t,ht,he⟩)
    have solve (u v) (he : (u,v) ∈ colourBlock t) : a u ≠ a v := h (u,v) he
    have fact (l : Lit α) (hm : ∀ e ∈ pinEdges l, e ∈ colourBlock t) :
        val (fun i => get (i,true)) l = get l := by
      apply agrees get
      apply decode_pair
      · exact solve _ _ (hm _ (by simp [pinEdges]))
      · exact solve _ _ (hm _ (by simp [pinEdges]))
      · exact solve _ _ (hm _ (by simp [pinEdges]))
    unfold holds
    rw [fact t.1 (by intro e h; simp [colourBlock,h]),fact t.2.1 (by intro e h; simp [colourBlock,h]),
      fact t.2.2 (by intro e h; simp [colourBlock,h])]
    apply decode_nae (a .base) _ _ _ (a (.aux t 0)) (a (.aux t 1)) (a (.aux t 2))
    all_goals apply solve; simp [colourBlock,pinEdges]

theorem sat_to_three_colour (f : List (List (Lit α))) :
    (∃ a, Satisfies a f) ↔ ∃ a, Proper a ((clauses f).flatMap colourBlock) :=
  (cnf_to_nae f).trans (nae_to_colour _)

theorem sat_to_maxcut (f : List (List (Lit α))) :
    (∃ a, Satisfies a f) ↔ ∃ a, 5*(clauses f).length ≤ score a ((clauses f).flatMap cutBlock) :=
  (cnf_to_nae f).trans (nae_to_cut _)

theorem output_size (ts : List (Triple α)) :
    (ts.flatMap colourBlock).length = 15*ts.length ∧ (ts.flatMap cutBlock).length = 6*ts.length := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,ih.1,ih.2,List.length_cons,Nat.mul_succ]
    have h1 : (colourBlock t).length = 15 := rfl
    have h2 : (cutBlock t).length = 6 := rfl
    rw [h1,h2]; constructor <;> omega

theorem tableau_sat (f : LocalTableau.CNF α) (a : α → Bool) :
    LocalTableau.models a f ↔ Satisfies a f := by
  have lit (l : Lit α) : val a l = true ↔ a l.1 = l.2 := by
    rcases l with ⟨x,s⟩
    cases s <;> cases h : a x <;> simp [val,h]
  simp only [LocalTableau.models,Satisfies,List.any_eq_true,lit]

theorem machine_to_graphs {w} (m : LocalTableau.Machine w) (s : Fin w → Bool) (t : Nat) :
    let gs := clauses (LocalTableau.formula m s t)
    let accept := ∃ choices, LocalTableau.run m s choices t m.accept = true
    (accept ↔ ∃ a, Proper a (gs.flatMap colourBlock)) ∧
      (accept ↔ ∃ a, 5*gs.length ≤ score a (gs.flatMap cutBlock)) := by
  have h := (LocalTableau.tableau_iff m s t).symm
  simp only [tableau_sat] at h
  exact ⟨h.trans (sat_to_three_colour _),h.trans (sat_to_maxcut _)⟩

end OmegaCodex.Computation.SATGraphGadgets
