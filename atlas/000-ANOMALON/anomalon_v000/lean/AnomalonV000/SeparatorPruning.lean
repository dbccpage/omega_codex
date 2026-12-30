import AnomalonV000.TreewidthGluing

/-! F503. Bottom-up separator support before top-down gluing.
Tables can include dead rows. Failure concerns the supplied tables, so using it
to refute a CSP requires completeness of those tables for the CSP. -/
namespace AnomalonV000.TreewidthGluing

variable {n : Nat} {V : Type} [DecidableEq V]

def supported (b : List (Fin n)) (cs : List (TDNode n V)) (s : Fin n → V) : Bool :=
  cs.all fun c => c.sols.any (agreeOnB (sepBag b c.bag) s)

theorem supported_iff (b : List (Fin n)) (cs : List (TDNode n V)) (s : Fin n → V) :
    supported b cs s = true ↔
      ∀ c ∈ cs, ∃ r ∈ c.sols, agreeOn (sepBag b c.bag) s r := by
  simp [supported, List.all_eq_true, List.any_eq_true, agreeOnB_iff]

def prune : TDNode n V → TDNode n V
  | .node b ss cs =>
    let ds := cs.map prune
    .node b (ss.filter (supported b ds)) ds

@[simp] theorem prune_bag (t : TDNode n V) : (prune t).bag = t.bag := by
  cases t
  simp [prune, TDNode.bag]

theorem vars_prune (t : TDNode n V) (v : Fin n) :
    SubtreeVars (prune t) v → SubtreeVars t v := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune]
    intro h
    cases h with
    | here h => exact .here h
    | child hc hv =>
      obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc
      exact .child hc0 (ih c hc0 hv)

theorem rip_prune (t : TDNode n V) (h : HasRIP t) : HasRIP (prune t) := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, HasRIP]
    rw [HasRIP] at h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj hij v h₁ h₂
      rw [List.getElem_map] at h₁ h₂
      exact h.1 i j (by simpa using hi) (by simpa using hj) hij v
        (vars_prune _ _ h₁) (vars_prune _ _ h₂)
    · intro d hd v hv hvd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      rw [prune_bag]
      exact h.2.1 c hc v hv (vars_prune c v hvd)
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact ih c hc (h.2.2 c hc)

theorem prune_arc (t : TDNode n V) (h : (prune t).sols ≠ []) :
    IsTDArcConsistent (prune t) := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, IsTDArcConsistent]
    refine ⟨by simpa only [prune, TDNode.sols] using h, ?_⟩
    intro s hs d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    have hex := (supported_iff ..).mp (List.mem_filter.mp hs).2 (prune c)
      (List.mem_map_of_mem hc)
    obtain ⟨r, hr, _⟩ := id hex
    exact ⟨ih c hc (List.ne_nil_of_mem hr), hex⟩

omit [DecidableEq V] in
theorem valid_root {t : TDNode n V} {g : Fin n → V} (h : AllBagsValid t g) :
    ∃ s ∈ t.sols, agreeOn t.bag g s := by
  cases t
  rw [AllBagsValid] at h
  exact h.1

theorem valid_prune (t : TDNode n V) (g : Fin n → V) :
    AllBagsValid (prune t) g ↔ AllBagsValid t g := by
  induction t using prune.induct with
  | case1 b ss cs ih =>
    rw [prune, AllBagsValid, AllBagsValid]
    constructor
    · rintro ⟨⟨s, hs, ha⟩, hall⟩
      exact ⟨⟨s, (List.mem_filter.mp hs).1, ha⟩,
        fun c hc => (ih c hc).mp (hall _ (List.mem_map_of_mem hc))⟩
    · rintro ⟨⟨s, hs, ha⟩, hall⟩
      have hg : ∀ d ∈ cs.map prune, AllBagsValid d g := by
        intro d hd
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
        exact (ih c hc).mpr (hall c hc)
      refine ⟨⟨s, List.mem_filter.mpr ⟨hs, (supported_iff ..).mpr ?_⟩, ha⟩, hg⟩
      intro d hd
      obtain ⟨r, hr, har⟩ := valid_root (hg d hd)
      refine ⟨r, hr, ?_⟩
      intro v hv
      have hm := (mem_sepBag_iff ..).mp hv
      exact (ha v hm.1).symm.trans (har v hm.2)

def solveTD (t : TDNode n V) := glueTD (prune t)

theorem solveTD_spec (t : TDNode n V) (h : HasRIP t) :
    match solveTD t with
    | none => ¬ ∃ g, AllBagsValid t g
    | some g => AllBagsValid t g := by
  unfold solveTD
  by_cases he : (prune t).sols = []
  · have hn : glueTD (prune t) = none := by
      revert he
      cases prune t with
      | node b ss cs =>
        change ss = [] → _
        rintro rfl
        rfl
    rw [hn]
    rintro ⟨g, hg⟩
    obtain ⟨s, hs, _⟩ := valid_root ((valid_prune t g).mpr hg)
    exact List.ne_nil_of_mem hs he
  · obtain ⟨g, hsol, hg⟩ := arcConsistent_glueTD_valid _ (rip_prune t h) (prune_arc t he)
    rw [hsol]
    exact (valid_prune t g).mp hg

/-- Coverage may be witnessed below the root. -/
def Covered (u w : Fin n) (R : V → V → Prop) : TDNode n V → Prop
  | .node b ss cs =>
    (u ∈ b ∧ w ∈ b ∧ ∀ s ∈ ss, R (s u) (s w)) ∨ ∃ c, ∃ _ : c ∈ cs, Covered u w R c

omit [DecidableEq V] in
theorem covered_valid {t : TDNode n V} {g : Fin n → V} {u w : Fin n} {R : V → V → Prop}
    (hc : Covered u w R t) (hg : AllBagsValid t g) : R (g u) (g w) := by
  induction t using Covered.induct with
  | case1 b ss cs ih =>
    rw [Covered] at hc
    rcases hc with here | ⟨c, hc, he⟩
    · exact edge_constraints_satisfied_of_allBagsValid _ g u w R hg here
    · rw [AllBagsValid] at hg
      exact ih c hc he (hg.2 c hc)

/-- An outer none rejects an oversized decomposition. Only inner none
certifies incompatible tables, on the running intersection terms. -/
def solveBounded (k : Nat) (t : TDNode n V) : Option (Option (Fin n → V)) :=
  if maxBagSize t ≤ k + 1 then some (solveTD t) else none

theorem bounded_spec (k : Nat) (t : TDNode n V) (hr : HasRIP t) :
    match solveBounded k t with
    | none => ¬ HasWidthBound k t
    | some none => ¬ ∃ g, AllBagsValid t g
    | some (some g) => HasWidthBound k t ∧ AllBagsValid t g ∧
        ∀ u w R, Covered u w R t → R (g u) (g w) := by
  have hs := solveTD_spec t hr
  unfold solveBounded
  by_cases hk : maxBagSize t ≤ k + 1
  · rw [ite_eq_left hk]
    cases he : solveTD t <;> rw [he] at hs
    case none => exact hs
    case some g => exact ⟨hk, hs, fun _ _ _ hc => covered_valid hc hs⟩
  · rw [ite_eq_right hk]
    exact hk
/-- A greedy first row fails, even though a later row has a valid extension. -/
theorem dead_first_row :
    let t : TDNode 1 Bool := .node [0] [fun _ => false, fun _ => true]
      [.node [0] [fun _ => true] []]
    glueTD t = none ∧ (solveTD t).map (fun g => g 0) = some true := by
  simp only [solveTD, prune, List.map_cons, List.map_nil]
  exact ⟨rfl, rfl⟩

/-- Generate the separator table from the two path constraints, then
impose the closing edge. The inconsistent table is computed. -/
def triangleRows (close : Bool) : List (Fin 3 → Bool) :=
  [false, true].map (fun a i => if i.val = 1 then !a else a) |>.filter
    (fun s => !close || s 2 != s 0)

theorem triangle_rows_complete (close : Bool) (s : Fin 3 → Bool) :
    s ∈ triangleRows close ↔ s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ (close = true → s 2 ≠ s 0) := by
  unfold triangleRows
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, _, rfl⟩, h⟩
    cases close <;> cases a <;> simp_all
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨s 0, by cases s 0 <;> simp, ?_⟩, by cases close <;> simp_all⟩
    have eq : s 0 = s 2 := by cases e₀ : s 0 <;> cases e₁ : s 1 <;> cases e₂ : s 2 <;> simp_all
    have ne : (!s 0) = s 1 := by cases e₀ : s 0 <;> cases e₁ : s 1 <;> cases e₂ : s 2 <;> simp_all
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact ne
    | ⟨2, _⟩ => exact eq

theorem triangle_closed_rejected :
    solveBounded 2 (.node [0, 1, 2] (triangleRows true) []) = some none := by
  simp only [solveBounded, solveTD, prune, List.map_nil]
  rfl

/-! ## CSP-to-table bridge (`GAP-06`, supplied decomposition shape only) -/

/-- A finite binary CSP over variables `Fin n` and value type `V`. -/
structure FinCSP (n : Nat) (V : Type) where
  dom : List V
  edges : List (Fin n × Fin n × (V → V → Bool))

def SatisfiesCSP (C : FinCSP n V) (g : Fin n → V) : Prop :=
  ∀ e ∈ C.edges, e.2.2 (g e.1) (g e.2.1) = true

/-- Pure tree decomposition shape (bags and children, without supplied tables). -/
inductive TDShape (n : Nat) : Type
  | node (bag : List (Fin n)) (children : List (TDShape n))

def TDShape.bag : TDShape n → List (Fin n)
  | .node b _ => b

def TDShape.children : TDShape n → List (TDShape n)
  | .node _ cs => cs

def shapeMaxBagSize : TDShape n → Nat
  | .node b cs => max b.length (shapeMaxBagSizeList cs)
where
  shapeMaxBagSizeList : List (TDShape n) → Nat
    | [] => 0
    | c :: cs => max (shapeMaxBagSize c) (shapeMaxBagSizeList cs)

mutual
inductive ShapeVars : TDShape n → Fin n → Prop
  | here {b : List (Fin n)} {cs : List (TDShape n)} {v : Fin n} (hv : v ∈ b) :
      ShapeVars (.node b cs) v
  | child {b : List (Fin n)} {cs : List (TDShape n)} {c : TDShape n} {v : Fin n}
      (hc : c ∈ cs) (hv : ShapeVars c v) : ShapeVars (.node b cs) v
end

def shapeHasRIP : TDShape n → Prop
  | .node b cs =>
    (∀ i j (hi : i < cs.length) (hj : j < cs.length),
      i ≠ j → ∀ v, ShapeVars cs[i] v → ShapeVars cs[j] v → v ∈ b) ∧
    (∀ c ∈ cs, ∀ v, v ∈ b → ShapeVars c v → v ∈ c.bag) ∧
    (∀ c ∈ cs, shapeHasRIP c)

def CoversEdge (u w : Fin n) (r : V → V → Bool) : TDShape n → Prop
  | .node b cs => (u ∈ b ∧ w ∈ b) ∨ ∃ c, ∃ _ : c ∈ cs, CoversEdge u w r c

def CoversAllEdges (C : FinCSP n V) (sh : TDShape n) : Prop :=
  ∀ e ∈ C.edges, CoversEdge e.1 e.2.1 e.2.2 sh

def bagEdges (C : FinCSP n V) (b : List (Fin n)) : List (Fin n × Fin n × (V → V → Bool)) :=
  C.edges.filter fun e => decide (e.1 ∈ b ∧ e.2.1 ∈ b)

omit [DecidableEq V] in
theorem mem_bagEdges_iff (C : FinCSP n V) (b : List (Fin n)) (e : Fin n × Fin n × (V → V → Bool)) :
    e ∈ bagEdges C b ↔ e ∈ C.edges ∧ e.1 ∈ b ∧ e.2.1 ∈ b := by
  simp [bagEdges, List.mem_filter]

/-- Enumerate all assignments supported on `b` with values in `dom`, fixing off-bag coordinates to `d`. -/
def enumBagAssigns (dom : List V) (d : V) : List (Fin n) → List (Fin n → V)
  | [] => [fun _ => d]
  | v :: vs =>
    (enumBagAssigns dom d vs).flatMap fun f =>
      dom.map fun val => fun u => if u = v then val else f u

omit [DecidableEq V] in
theorem enumBagAssigns_complete (dom : List V) (d : V) (b : List (Fin n)) (g : Fin n → V)
    (hdom : ∀ v ∈ b, g v ∈ dom) :
    ∃ s ∈ enumBagAssigns dom d b, agreeOn b g s := by
  induction b with
  | nil =>
    exact ⟨fun _ => d, List.mem_cons_self .., fun _ h => by cases h⟩
  | cons v vs ih =>
    obtain ⟨s, hs, hagree⟩ := ih (fun u hu => hdom u (List.mem_cons_of_mem _ hu))
    let s' : Fin n → V := fun u => if u = v then g v else s u
    refine ⟨s', ?_, ?_⟩
    · simp only [enumBagAssigns, List.mem_flatMap, List.mem_map]
      exact ⟨s, hs, g v, hdom v (List.mem_cons_self ..), rfl⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp [s']
      · by_cases huv : u = v
        · subst huv; simp [s']
        · simp only [s', huv, ↓reduceIte]
          exact hagree u hu'

def buildBagTable (C : FinCSP n V) (d : V) (b : List (Fin n)) : List (Fin n → V) :=
  (enumBagAssigns C.dom d b).filter fun s =>
    (bagEdges C b).all fun e => e.2.2 (s e.1) (s e.2.1)

omit [DecidableEq V] in
theorem enumBagAssigns_mem_dom (dom : List V) (d : V) (b : List (Fin n))
    (s : Fin n → V) (hs : s ∈ enumBagAssigns dom d b) (v : Fin n) (hv : v ∈ b) :
    s v ∈ dom := by
  induction b generalizing s with
  | nil => simp at hv
  | cons u us ih =>
    obtain ⟨row, hrow, h⟩ := List.mem_flatMap.mp hs
    obtain ⟨val, hval, rfl⟩ := List.mem_map.mp h
    by_cases huv : v = u
    · simpa [huv] using hval
    · simpa [huv] using ih row hrow ((List.mem_cons.mp hv).resolve_left huv)

omit [DecidableEq V] in
theorem mem_buildBagTable_iff (C : FinCSP n V) (d : V) (b : List (Fin n)) (s : Fin n → V) :
    s ∈ buildBagTable C d b ↔
      s ∈ enumBagAssigns C.dom d b ∧
      ∀ e ∈ C.edges, e.1 ∈ b → e.2.1 ∈ b → e.2.2 (s e.1) (s e.2.1) = true := by
  simp [buildBagTable, List.mem_filter, List.all_eq_true, mem_bagEdges_iff]

def populateTD (C : FinCSP n V) (d : V) : TDShape n → TDNode n V
  | .node b cs => .node b (buildBagTable C d b) (cs.map (populateTD C d))

omit [DecidableEq V] in
@[simp] theorem populateTD_bag (C : FinCSP n V) (d : V) (sh : TDShape n) :
    (populateTD C d sh).bag = sh.bag := by
  cases sh
  simp [populateTD, TDNode.bag, TDShape.bag]

omit [DecidableEq V] in
theorem populateTD_maxBagSize (C : FinCSP n V) (d : V) (sh : TDShape n) :
    maxBagSize (populateTD C d sh) = shapeMaxBagSize sh := by
  induction sh using populateTD.induct with
  | case1 b cs ih =>
    simp only [populateTD, maxBagSize, shapeMaxBagSize]
    congr 1
    induction cs with
    | nil => rfl
    | cons c rest ihr =>
      simp only [List.map_cons, maxBagSize.maxBagSizeList, shapeMaxBagSize.shapeMaxBagSizeList]
      rw [ih c (List.mem_cons_self ..), ihr (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc'))]

omit [DecidableEq V] in
theorem vars_populateTD_iff (C : FinCSP n V) (d : V) (sh : TDShape n) (v : Fin n) :
    SubtreeVars (populateTD C d sh) v ↔ ShapeVars sh v := by
  induction sh using populateTD.induct with
  | case1 b cs ih =>
    rw [populateTD]
    constructor
    · intro h
      cases h with
      | here hv => exact .here hv
      | child hc hv =>
        obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc
        exact .child hc0 ((ih c hc0).mp hv)
    · intro h
      cases h with
      | here hv => exact .here hv
      | child hc hv =>
        exact .child (List.mem_map_of_mem hc) ((ih _ hc).mpr hv)

omit [DecidableEq V] in
theorem populateTD_rip (C : FinCSP n V) (d : V) (sh : TDShape n) (hr : shapeHasRIP sh) :
    HasRIP (populateTD C d sh) := by
  induction sh using populateTD.induct with
  | case1 b cs ih =>
    rw [populateTD, HasRIP]
    rw [shapeHasRIP] at hr
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj hij v h₁ h₂
      rw [List.getElem_map] at h₁ h₂
      exact hr.1 i j (by simpa using hi) (by simpa using hj) hij v
        ((vars_populateTD_iff C d _ v).mp h₁)
        ((vars_populateTD_iff C d _ v).mp h₂)
    · intro ch hch v hv hcv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
      rw [populateTD_bag]
      exact hr.2.1 c hc v hv ((vars_populateTD_iff C d c v).mp hcv)
    · intro ch hch
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
      exact ih c hc (hr.2.2 c hc)

def ShapeSatisfies (C : FinCSP n V) (sh : TDShape n) (g : Fin n → V) : Prop :=
  ∀ e ∈ C.edges, CoversEdge e.1 e.2.1 e.2.2 sh → e.2.2 (g e.1) (g e.2.1) = true

omit [DecidableEq V] in
theorem populateTD_allBagsValid_iff (C : FinCSP n V) (d : V) (sh : TDShape n) (g : Fin n → V)
    (hdom : ∀ v, ShapeVars sh v → g v ∈ C.dom) :
    AllBagsValid (populateTD C d sh) g ↔ ShapeSatisfies C sh g := by
  induction sh using populateTD.induct with
  | case1 b cs ih =>
    rw [populateTD, AllBagsValid]
    constructor
    · rintro ⟨⟨s, hs, hagree⟩, hch⟩ e he hcov
      have htb := (mem_buildBagTable_iff C d b s).mp hs
      rw [CoversEdge] at hcov
      rcases hcov with ⟨hu, hw⟩ | ⟨c, hc, hcovc⟩
      · rw [hagree e.1 hu, hagree e.2.1 hw]
        exact htb.2 e he hu hw
      · exact ((ih c hc (fun v hv => hdom v (.child hc hv))).mp
          (hch _ (List.mem_map_of_mem hc))) e he hcovc
    · intro hsat
      refine ⟨?_, ?_⟩
      · obtain ⟨s, hs, hagree⟩ :=
          enumBagAssigns_complete C.dom d b g (fun v hv => hdom v (.here hv))
        refine ⟨s, (mem_buildBagTable_iff C d b s).mpr ⟨hs, ?_⟩, hagree⟩
        intro e he hu hw
        rw [← hagree e.1 hu, ← hagree e.2.1 hw]
        exact hsat e he (by rw [CoversEdge]; exact Or.inl ⟨hu, hw⟩)
      · intro ch hch
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
        exact (ih c hc (fun v hv => hdom v (.child hc hv))).mpr
          (fun e he hcovc => hsat e he (by rw [CoversEdge]; exact Or.inr ⟨c, hc, hcovc⟩))

omit [DecidableEq V] in
theorem populateTD_allBagsValid_iff_satisfies (C : FinCSP n V) (d : V) (sh : TDShape n)
    (hcov : CoversAllEdges C sh) (g : Fin n → V) (hdom : ∀ v, g v ∈ C.dom) :
    AllBagsValid (populateTD C d sh) g ↔ SatisfiesCSP C g := by
  rw [populateTD_allBagsValid_iff C d sh g (fun v _ => hdom v)]
  exact ⟨fun h e he => h e he (hcov e he), fun h e he _ => h e he⟩

omit [DecidableEq V] in
theorem populateTD_valid_mem_dom (C : FinCSP n V) (d : V) (sh : TDShape n)
    (g : Fin n → V) (h : AllBagsValid (populateTD C d sh) g) (v : Fin n)
    (hv : ShapeVars sh v) : g v ∈ C.dom := by
  induction sh using populateTD.induct with
  | case1 b cs ih =>
    rw [populateTD, AllBagsValid] at h
    cases hv with
    | here hv =>
      obtain ⟨s, hs, hagree⟩ := h.1
      rw [hagree v hv]
      exact enumBagAssigns_mem_dom C.dom d b s ((mem_buildBagTable_iff C d b s).mp hs).1 v hv
    | child hc hv => exact ih _ hc (h.2 _ (List.mem_map_of_mem hc)) hv

omit [DecidableEq V] in
theorem coversEdge_vars (sh : TDShape n) (u w : Fin n) (r : V → V → Bool)
    (h : CoversEdge u w r sh) : ShapeVars sh u ∧ ShapeVars sh w := by
  induction sh using CoversEdge.induct with
  | case1 b cs ih =>
    rw [CoversEdge] at h
    rcases h with ⟨hu, hw⟩ | ⟨c, hc, he⟩
    · exact ⟨.here hu, .here hw⟩
    · obtain ⟨hu, hw⟩ := ih c hc he
      exact ⟨.child hc hu, .child hc hw⟩

/-- End-to-end bounded-width CSP solver from a pure decomposition shape (no hand-supplied tables).
The shape `sh`, RIP proof, and edge coverage remain explicit terms. Variables outside
the bags are unconstrained and are filled from the domain when needed. -/
def solveCSPBounded (k : Nat) (C : FinCSP n V) (d : V) (sh : TDShape n) :
    Option (Option (Fin n → V)) :=
  match solveBounded k (populateTD C d sh) with
  | some (some g) => some (match C.dom.head? with
      | none => if n = 0 then some g else none
      | some fill => some fun v => if g v ∈ C.dom then g v else fill)
  | outcome => outcome

theorem solveCSPBounded_spec (k : Nat) (C : FinCSP n V) (d : V) (sh : TDShape n)
    (hr : shapeHasRIP sh) (hcov : CoversAllEdges C sh) :
    match solveCSPBounded k C d sh with
    | none => ¬ shapeMaxBagSize sh ≤ k + 1
    | some none => ¬ ∃ g, (∀ v, g v ∈ C.dom) ∧ SatisfiesCSP C g
    | some (some g) => shapeMaxBagSize sh ≤ k + 1 ∧ (∀ v, g v ∈ C.dom) ∧ SatisfiesCSP C g := by
  have hb := bounded_spec k (populateTD C d sh) (populateTD_rip C d sh hr)
  unfold solveCSPBounded
  cases hs : solveBounded k (populateTD C d sh) with
  | none =>
    rw [hs] at hb
    unfold HasWidthBound at hb
    rwa [populateTD_maxBagSize] at hb
  | some opt =>
    cases opt with
    | none =>
      rw [hs] at hb
      rintro ⟨g, hdom, hsat⟩
      exact hb ⟨g, (populateTD_allBagsValid_iff_satisfies C d sh hcov g hdom).mpr hsat⟩
    | some g =>
      rw [hs] at hb
      have hw : shapeMaxBagSize sh ≤ k + 1 := by
        have hw := hb.1
        unfold HasWidthBound at hw
        rwa [populateTD_maxBagSize] at hw
      have hdom := populateTD_valid_mem_dom C d sh g hb.2.1
      have hsat : SatisfiesCSP C g := by
        intro e he
        exact ((populateTD_allBagsValid_iff C d sh g hdom).mp hb.2.1) e he (hcov e he)
      cases hhead : C.dom.head? with
      | none =>
        by_cases hn : n = 0
        · subst n
          exact ⟨hw, fun v => Fin.elim0 v, hsat⟩
        · simp only [ite_eq_right hn]
          have hnil := List.head?_eq_none_iff.mp hhead
          rintro ⟨g', hg', _⟩
          simpa [hnil] using hg' ⟨0, Nat.pos_of_ne_zero hn⟩
      | some fill =>
        have hfill : fill ∈ C.dom := List.mem_of_head? hhead
        refine ⟨hw, fun v => ?_, fun e he => ?_⟩
        · by_cases hv : g v ∈ C.dom <;> simp [hv, hfill]
        · obtain ⟨hu, hv⟩ := coversEdge_vars sh e.1 e.2.1 e.2.2 (hcov e he)
          simpa [hdom _ hu, hdom _ hv] using hsat e he

example :
    ((solveCSPBounded 0 ({ dom := [true], edges := [] } : FinCSP 1 Bool) false (.node [] [])).map
      (Option.map fun g => g 0)) = some (some true) := by
  simp [solveCSPBounded, solveBounded, maxBagSize, maxBagSize.maxBagSizeList, solveTD, prune,
    populateTD, buildBagTable, enumBagAssigns, bagEdges, List.filter_cons, supported, glueTD,
    glueTDFrom.glueTDChildren]

example :
    ((solveCSPBounded 0 ({ dom := [], edges := [] } : FinCSP 1 Bool) false (.node [] [])).map
      (Option.map fun g => g 0)) = some none := by
  simp [solveCSPBounded, solveBounded, maxBagSize, maxBagSize.maxBagSizeList, solveTD, prune,
    populateTD, buildBagTable, enumBagAssigns, bagEdges, List.filter_cons, supported, glueTD,
    glueTDFrom.glueTDChildren]

/-- Computed `C_4` 2-coloring CSP witness: no hand-supplied tables. -/
def c4CSP : FinCSP 4 Bool where
  dom := [false, true]
  edges :=
    [(0, 1, (· != ·)), (1, 2, (· != ·)), (2, 3, (· != ·)), (3, 0, (· != ·))]

def c4Shape : TDShape 4 :=
  .node [0, 1, 2] [.node [0, 2, 3] []]

theorem c4_csp_solved :
    ∃ g, solveCSPBounded 2 c4CSP false c4Shape = some (some g) ∧
      SatisfiesCSP c4CSP g := by
  have hrip : shapeHasRIP c4Shape := by
    rw [c4Shape, shapeHasRIP]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj hij
      simp at hi hj
      omega
    · intro c hc v hv hcv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa using hv
      rcases hv' with rfl | rfl | rfl
      · simp [TDShape.bag]
      · exfalso
        cases hcv with
        | here h => simp at h
        | child hc' _ => cases hc'
      · simp [TDShape.bag]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      rw [shapeHasRIP]
      refine ⟨fun _ _ h => by simp at h, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
  have hcov : CoversAllEdges c4CSP c4Shape := by
    intro e he
    simp only [c4CSP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [c4Shape, CoversEdge]; exact Or.inl ⟨by decide, by decide⟩
    · rw [c4Shape, CoversEdge]; exact Or.inl ⟨by decide, by decide⟩
    · rw [c4Shape, CoversEdge]
      exact Or.inr ⟨.node [0, 2, 3] [], List.mem_cons_self ..,
        by rw [CoversEdge]; exact Or.inl ⟨by decide, by decide⟩⟩
    · rw [c4Shape, CoversEdge]
      exact Or.inr ⟨.node [0, 2, 3] [], List.mem_cons_self ..,
        by rw [CoversEdge]; exact Or.inl ⟨by decide, by decide⟩⟩
  have hspec := solveCSPBounded_spec 2 c4CSP false c4Shape hrip hcov
  let g0 : Fin 4 → Bool := fun i => i.val % 2 == 1
  have hdom0 : ∀ v : Fin 4, g0 v ∈ c4CSP.dom := by decide
  have hsat0 : SatisfiesCSP c4CSP g0 := by
    intro e he
    simp only [c4CSP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hwidth : shapeMaxBagSize c4Shape ≤ 2 + 1 := by decide
  cases hres : solveCSPBounded 2 c4CSP false c4Shape with
  | none =>
    rw [hres] at hspec
    exact absurd hwidth hspec
  | some opt =>
    cases opt with
    | none =>
      rw [hres] at hspec
      exact absurd ⟨g0, hdom0, hsat0⟩ hspec
    | some g =>
      rw [hres] at hspec
      exact ⟨g, rfl, hspec.2.2⟩

/-- Computed `K_3` 2-coloring CSP refutation (`CM29`): no hand-supplied tables. -/
def k3CSP : FinCSP 3 Bool where
  dom := [false, true]
  edges := [(0, 1, (· != ·)), (1, 2, (· != ·)), (2, 0, (· != ·))]

def k3Shape : TDShape 3 :=
  .node [0, 1, 2] []

theorem k3_csp_refuted :
    solveCSPBounded 2 k3CSP false k3Shape = some none ∧
    ¬ ∃ g : Fin 3 → Bool, SatisfiesCSP k3CSP g := by
  have hres : solveCSPBounded 2 k3CSP false k3Shape = some none := by
    unfold solveCSPBounded populateTD solveBounded solveTD prune
    rfl
  have hrip : shapeHasRIP k3Shape := by
    rw [k3Shape, shapeHasRIP]
    refine ⟨fun _ _ h => by simp at h, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
  have hcov : CoversAllEdges k3CSP k3Shape := by
    intro e he
    simp only [k3CSP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> (rw [k3Shape, CoversEdge]; exact Or.inl ⟨by decide, by decide⟩)
  have hspec := solveCSPBounded_spec 2 k3CSP false k3Shape hrip hcov
  rw [hres] at hspec
  refine ⟨hres, ?_⟩
  rintro ⟨g, hsat⟩
  exact hspec ⟨g, fun v => by cases g v <;> simp [k3CSP], hsat⟩

end AnomalonV000.TreewidthGluing
