import Init.Data.List.Count

namespace ContextGraphBoundary

variable {V : Type} [DecidableEq V]

abbrev Edge (V : Type) := V × V

def point (a x : V) : Bool := decide (a = x)

def parity {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | x :: xs => f x ^^ parity f xs

def edgeValue (e : Edge V) (v : V) : Bool :=
  point e.1 v ^^ point e.2 v

def boundary (edges : List (Edge V)) (v : V) : Bool :=
  parity (fun e => edgeValue e v) edges

def syndrome (vertices : List V) (component : V → V) (target : V → Bool) (root : V) : Bool :=
  parity (fun v => target v && point (component v) root) vertices

def Supported (graph chain : List (Edge V)) : Prop :=
  ∀ e ∈ chain, e ∈ graph

inductive Walk (graph : List (Edge V)) : V → V → List (Edge V) → Prop where
  | nil (v) : Walk graph v v []
  | forward {a b c tail} : (a, b) ∈ graph → Walk graph b c tail →
      Walk graph a c ((a, b) :: tail)
  | backward {a b c tail} : (b, a) ∈ graph → Walk graph b c tail →
      Walk graph a c ((b, a) :: tail)

private theorem xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_cancel_rev (a b c : Bool) : ((b ^^ a) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_swap (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_mask (a b mask : Bool) :
    ((a ^^ b) && mask) = ((a && mask) ^^ (b && mask)) := by
  cases a <;> cases b <;> cases mask <;> decide

private theorem xor_zero_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem parity_append {A : Type} (f : A → Bool) (xs ys : List A) :
    parity f (xs ++ ys) = (parity f xs ^^ parity f ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih]

private theorem parity_xor {A : Type} (f g : A → Bool) (xs : List A) :
    parity (fun x => f x ^^ g x) xs = (parity f xs ^^ parity g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [parity, ih, xor_swap]

private theorem parity_congr {A : Type} {f g : A → Bool} (xs : List A)
    (same : ∀ x ∈ xs, f x = g x) : parity f xs = parity g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, parity, same x List.mem_cons_self,
      ih (fun a h => same a (List.mem_cons_of_mem x h))]

private theorem parity_zero {A : Type} (xs : List A) : parity (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [parity, ih]

theorem parity_counts_odd {A : Type} (f : A → Bool) (xs : List A) :
    parity f xs = decide (xs.countP f % 2 = 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, ih, List.countP_cons]
    cases active : f x
    · simp
    · by_cases odd : xs.countP f % 2 = 1
      · have nextEven : (xs.countP f + 1) % 2 ≠ 1 := by omega
        simp [odd, nextEven]
      · have nextOdd : (xs.countP f + 1) % 2 = 1 := by omega
        simp [odd, nextOdd]

private theorem parity_point (vertices : List V) (f : V → Bool) (v : V)
    (unique : vertices.Nodup) :
    parity (fun x => f x && point x v) vertices = (f v && decide (v ∈ vertices)) := by
  induction vertices with
  | nil => simp [parity]
  | cons x xs ih =>
    rw [parity, ih (List.nodup_cons.mp unique).2]
    by_cases same : x = v
    · subst x
      have outside := (List.nodup_cons.mp unique).1
      simp [point, outside]
    · have other : v ≠ x := Ne.symm same
      simp [point, same, other, List.mem_cons]

theorem walk_boundary {graph : List (Edge V)} {a b : V} {path : List (Edge V)}
    (walk : Walk graph a b path) : boundary path = fun v => point a v ^^ point b v := by
  funext v
  induction walk with
  | nil v' => simp [boundary, parity]
  | forward _ _ ih =>
    unfold boundary at *
    rw [parity, ih]
    exact xor_cancel _ _ _
  | backward _ _ ih =>
    unfold boundary at *
    rw [parity, ih]
    exact xor_cancel_rev _ _ _

omit [DecidableEq V] in
private theorem walk_supported {graph : List (Edge V)} {a b : V} {path : List (Edge V)}
    (walk : Walk graph a b path) : Supported graph path := by
  induction walk with
  | nil _ => simp [Supported]
  | forward member _ ih | backward member _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact member
    · exact ih e tail

private theorem syndrome_xor (vertices : List V) (component : V → V)
    (f g : V → Bool) (root : V) :
    syndrome vertices component (fun v => f v ^^ g v) root =
      (syndrome vertices component f root ^^ syndrome vertices component g root) := by
  unfold syndrome
  simp only [xor_mask, parity_xor]

private theorem syndrome_single (vertices : List V) (component : V → V) (a root : V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices) :
    syndrome vertices component (point a) root = point (component a) root := by
  unfold syndrome
  calc
    _ = parity (fun v => point (component v) root && point v a) vertices := by
      apply parity_congr vertices
      intro v _
      simp [point, eq_comm, Bool.and_comm]
    _ = _ := by simp [parity_point, unique, all]

theorem boundary_has_zero_syndrome (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph chain : List (Edge V)) (supported : Supported graph chain)
    (internal : ∀ e ∈ graph, component e.1 = component e.2) :
    ∀ root, syndrome vertices component (boundary chain) root = false := by
  intro root
  induction chain with
  | nil => simpa [boundary, syndrome, parity] using parity_zero vertices
  | cons e chain ih =>
    have head := internal e (supported e List.mem_cons_self)
    have tail := ih (fun a ha => supported a (List.mem_cons_of_mem e ha))
    change syndrome vertices component (fun v => (point e.1 v ^^ point e.2 v) ^^ boundary chain v) root = false
    rw [syndrome_xor, syndrome_xor, tail,
      syndrome_single vertices component e.1 root unique all,
      syndrome_single vertices component e.2 root unique all, head]
    simp

def routeChain (route : V → List (Edge V)) (target : V → Bool) (vertices : List V) :
    List (Edge V) := (vertices.filter target).flatMap route

private theorem route_chain_boundary (vertices : List V) (component : V → V)
    (route : V → List (Edge V)) (target : V → Bool) (x : V)
    (ends : ∀ v, boundary (route v) = fun w => point (component v) w ^^ point v w) :
    boundary (routeChain route target vertices) x =
      (syndrome vertices component target x ^^ parity (fun v => target v && point v x) vertices) := by
  induction vertices with
  | nil => rfl
  | cons v vs ih =>
    have routeHead := congrFun (ends v) x
    cases active : target v
    · simpa [routeChain, syndrome, parity, active] using ih
    · simp only [routeChain, List.filter_cons, active, ite_true, List.flatMap_cons]
      have append : boundary (route v ++ routeChain route target vs) x =
          (boundary (route v) x ^^ boundary (routeChain route target vs) x) :=
        parity_append _ _ _
      change boundary (route v ++ routeChain route target vs) x = _
      rw [append, routeHead, ih]
      simp only [syndrome, parity, active, Bool.true_and, xor_swap]

theorem route_residual (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph : List (Edge V)) (route : V → List (Edge V))
    (walk : ∀ v, Walk graph (component v) v (route v)) (target : V → Bool) :
    Supported graph (routeChain route target vertices) ∧
    ∀ v, syndrome vertices component target v = (boundary (routeChain route target vertices) v ^^ target v) := by
  constructor
  · intro e he
    obtain ⟨v, _, member⟩ := List.mem_flatMap.mp he
    exact walk_supported (walk v) e member
  · intro v
    have ends := route_chain_boundary vertices component route target v (fun w => walk_boundary (walk w))
    rw [parity_point vertices target v unique] at ends
    simp only [all, decide_true, Bool.and_true] at ends
    rw [ends, Bool.xor_assoc]
    simp

theorem boundary_iff_zero_syndrome (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph : List (Edge V)) (route : V → List (Edge V))
    (walk : ∀ v, Walk graph (component v) v (route v))
    (internal : ∀ e ∈ graph, component e.1 = component e.2) (target : V → Bool) :
    (∃ chain, Supported graph chain ∧ boundary chain = target) ↔
      ∀ v, syndrome vertices component target v = false := by
  constructor
  · rintro ⟨chain, supported, rfl⟩
    exact boundary_has_zero_syndrome vertices component unique all graph chain supported internal
  · intro even
    obtain ⟨supported, residual⟩ := route_residual vertices component unique all graph route walk target
    refine ⟨_, supported, funext fun v => ?_⟩
    have same := residual v
    rw [even] at same
    exact (xor_zero_iff _ _).mp same.symm

def DualNull (graph : List (Edge V)) (probe : V → Bool) : Prop :=
  ∀ e ∈ graph, probe e.1 = probe e.2

omit [DecidableEq V] in
private theorem walk_preserves_dual {graph : List (Edge V)} {a b : V} {path : List (Edge V)}
    (walk : Walk graph a b path) (probe : V → Bool) (null : DualNull graph probe) :
    probe a = probe b := by
  induction walk with
  | nil _ => rfl
  | forward edge _ ih => exact (null _ edge).trans ih
  | backward edge _ ih => exact (null _ edge).symm.trans ih

omit [DecidableEq V] in
theorem dual_null_iff_constant_on_components (component : V → V) (graph : List (Edge V))
    (route : V → List (Edge V)) (walk : ∀ v, Walk graph (component v) v (route v))
    (internal : ∀ e ∈ graph, component e.1 = component e.2) (probe : V → Bool) :
    DualNull graph probe ↔ ∀ v, probe (component v) = probe v := by
  constructor
  · intro null v
    exact walk_preserves_dual (walk v) probe null
  · intro constant e member
    rw [← constant e.1, ← constant e.2, internal e member]

def pairing (vertices : List V) (f g : V → Bool) : Bool :=
  parity (fun v => f v && g v) vertices

theorem boundary_iff_orthogonal_to_dual_null (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph : List (Edge V)) (route : V → List (Edge V))
    (walk : ∀ v, Walk graph (component v) v (route v))
    (internal : ∀ e ∈ graph, component e.1 = component e.2) (target : V → Bool) :
    (∃ chain, Supported graph chain ∧ boundary chain = target) ↔
      ∀ probe, DualNull graph probe → pairing vertices target probe = false := by
  constructor
  · rintro ⟨chain, supported, rfl⟩ probe null
    have single (a : V) : pairing vertices (point a) probe = probe a := by
      unfold pairing
      calc
        _ = parity (fun v => probe v && point v a) vertices := by
          apply parity_congr vertices
          intro v _
          simp [point, eq_comm, Bool.and_comm]
        _ = _ := by simp [parity_point, unique, all]
    induction chain with
    | nil => simpa [boundary, pairing, parity] using parity_zero vertices
    | cons e chain ih =>
      have tail := ih (fun a ha => supported a (List.mem_cons_of_mem e ha))
      have endpoints := null e (supported e List.mem_cons_self)
      change parity (fun v => ((point e.1 v ^^ point e.2 v) ^^ boundary chain v) && probe v) vertices = false
      simp only [xor_mask, parity_xor]
      change ((pairing vertices (point e.1) probe ^^ pairing vertices (point e.2) probe) ^^
        pairing vertices (boundary chain) probe) = false
      rw [single, single, endpoints, tail]
      simp
  · intro orthogonal
    apply (boundary_iff_zero_syndrome vertices component unique all graph route walk internal target).mpr
    intro root
    exact orthogonal (fun v => point (component v) root)
      (fun e member => congrArg (fun v => point v root) (internal e member))

theorem same_syndrome_iff_boundary_difference (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph : List (Edge V)) (route : V → List (Edge V))
    (walk : ∀ v, Walk graph (component v) v (route v))
    (internal : ∀ e ∈ graph, component e.1 = component e.2) (f g : V → Bool) :
    (∃ chain, Supported graph chain ∧ boundary chain = (fun v => f v ^^ g v)) ↔
      ∀ v, syndrome vertices component f v = syndrome vertices component g v := by
  rw [boundary_iff_zero_syndrome vertices component unique all graph route walk internal]
  simp only [syndrome_xor, xor_zero_iff]

theorem fixed_root_chain_realizes_its_syndrome (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (record : V → Bool) (rootOnly : ∀ v, record v = true → component v = v) :
    syndrome vertices component record = record := by
  funext root
  unfold syndrome
  calc
    _ = parity (fun v => record v && point v root) vertices := by
      apply parity_congr vertices
      intro v _
      cases active : record v
      · simp
      · rw [rootOnly v active]
    _ = _ := by simp [parity_point, unique, all]

theorem syndrome_zero_off_roots (vertices : List V) (component : V → V)
    (fixed : ∀ v, component (component v) = component v)
    (target : V → Bool) (v : V) (offRoot : component v ≠ v) :
    syndrome vertices component target v = false := by
  unfold syndrome
  rw [parity_congr vertices (g := fun _ => false) (fun w _ => ?_), parity_zero]
  have other : component w ≠ v := by
    intro same
    exact offRoot (same ▸ fixed w)
  simp [point, other]

private theorem count_xor_point (vertices : List V) (a : V) (f : V → Bool)
    (unique : vertices.Nodup) :
    vertices.countP (fun v => point a v ^^ f v) ≤ vertices.countP f + 1 := by
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    have tail := ih (List.nodup_cons.mp unique).2
    by_cases same : a = v
    · subst v
      have absent := (List.nodup_cons.mp unique).1
      have unchanged : vs.countP (fun v => point a v ^^ f v) = vs.countP f := by
        apply List.countP_congr
        intro w member
        have other : a ≠ w := by
          intro eq
          exact absent (eq ▸ member)
        simp [point, other]
      simp only [List.countP_cons, unchanged]
      split <;> split <;> omega
    · rw [List.countP_cons, List.countP_cons]
      have inactive : point a v = false := by simp [point, same]
      rw [inactive, Bool.false_xor]
      omega

private theorem syndrome_weight_le (source vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (target : V → Bool) :
    vertices.countP (syndrome source component target) ≤ source.countP target := by
  induction source with
  | nil =>
    have empty : ∀ l : List V, l.countP (syndrome [] component target) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons w ws ih => rw [List.countP_cons, ih]; rfl
    rw [empty]
    exact Nat.zero_le _
  | cons v vs ih =>
    cases active : target v
    · have same : syndrome (v :: vs) component target = syndrome vs component target := by
        funext root
        simp [syndrome, parity, active]
      simpa [same, List.countP_cons, active] using ih
    · have toggled : syndrome (v :: vs) component target =
          (fun root => point (component v) root ^^ syndrome vs component target root) := by
        funext root
        simp [syndrome, parity, active]
      have bound := count_xor_point vertices (component v) (syndrome vs component target) unique
      rw [toggled, List.countP_cons, active]
      change _ ≤ vs.countP target + 1
      omega

theorem minimum_boundary_distance (vertices : List V) (component : V → V)
    (unique : vertices.Nodup) (all : ∀ v, v ∈ vertices)
    (graph : List (Edge V)) (route : V → List (Edge V))
    (walk : ∀ v, Walk graph (component v) v (route v))
    (internal : ∀ e ∈ graph, component e.1 = component e.2) (target : V → Bool) :
    let distance := fun chain => vertices.countP (fun v => boundary chain v ^^ target v)
    let oddCount := vertices.countP (syndrome vertices component target)
    (∀ chain, Supported graph chain → oddCount ≤ distance chain) ∧
      ∃ chain, Supported graph chain ∧ distance chain = oddCount := by
  dsimp only
  constructor
  · intro chain supported
    have zero := boundary_has_zero_syndrome vertices component unique all graph chain supported internal
    have same : syndrome vertices component (fun v => boundary chain v ^^ target v) =
        syndrome vertices component target := by
      funext root
      rw [syndrome_xor, zero]
      simp
    have bound := syndrome_weight_le vertices vertices component unique
      (fun v => boundary chain v ^^ target v)
    rwa [same] at bound
  · obtain ⟨supported, residual⟩ := route_residual vertices component unique all graph route walk target
    exact ⟨_, supported, congrArg (List.countP · vertices) (funext residual).symm⟩

def archivedGraph : List (Edge (Fin 9)) :=
  [(0,2), (0,1), (0,3), (0,4), (1,2), (1,5), (1,6), (2,7), (2,8),
   (3,4), (3,7), (3,5), (4,6), (4,8), (5,6), (5,7), (6,8), (7,8)]

def archivedRoute : Fin 9 → List (Edge (Fin 9))
  | 0 => []
  | 1 => [(0,1)]
  | 2 => [(0,2)]
  | 3 => [(0,3)]
  | 4 => [(0,4)]
  | 5 => [(0,1),(1,5)]
  | 6 => [(0,1),(1,6)]
  | 7 => [(0,2),(2,7)]
  | _ => [(0,2),(2,8)]

theorem archived_context_connected (v : Fin 9) : Walk archivedGraph 0 v (archivedRoute v) := by
  have which : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
    omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Walk.nil _
    | exact Walk.forward (by decide) (Walk.nil _)
    | exact Walk.forward (by decide) (Walk.forward (by decide) (Walk.nil _))

private def archivedVertices : List (Fin 9) := List.ofFn id

private theorem archived_vertex_coverage (v : Fin 9) : v ∈ archivedVertices :=
  List.mem_ofFn.mpr ⟨v, rfl⟩

theorem archived_boundary_iff_even (target : Fin 9 → Bool) :
    (∃ chain, Supported archivedGraph chain ∧ boundary chain = target) ↔
      parity target archivedVertices = false := by
  rw [boundary_iff_zero_syndrome archivedVertices (fun _ => 0) (by decide)
    archived_vertex_coverage archivedGraph archivedRoute archived_context_connected (by intros; rfl)]
  constructor
  · intro even
    simpa [syndrome, point] using even 0
  · intro even v
    by_cases root : (0 : Fin 9) = v
    · rw [← root]
      simpa [syndrome, point] using even
    · have inactive : (fun w : Fin 9 => target w && point (0 : Fin 9) v) = fun _ => false := by
        funext w
        simp [point, root]
      simpa only [syndrome, inactive] using parity_zero archivedVertices

theorem archived_ones_minimum_distance :
    (∀ chain, Supported archivedGraph chain →
      1 ≤ archivedVertices.countP (fun v => !(boundary chain v))) ∧
    ∃ chain, Supported archivedGraph chain ∧
      archivedVertices.countP (fun v => !(boundary chain v)) = 1 := by
  have result := minimum_boundary_distance archivedVertices (fun _ => 0) (by decide)
    archived_vertex_coverage archivedGraph archivedRoute archived_context_connected
    (by intros; rfl) (fun _ => true)
  have one : archivedVertices.countP (syndrome archivedVertices (fun _ => 0) (fun _ => true)) = 1 := by
    decide +kernel
  simpa [one] using result

theorem archived_ones_not_a_boundary :
    ¬ ∃ chain, Supported archivedGraph chain ∧ boundary chain = (fun _ => true) := by
  rw [archived_boundary_iff_even]
  decide +kernel

def starGraph : List (Edge (Fin 4)) := [(0,1), (0,2), (0,3)]

theorem even_star_ones_are_boundary : boundary starGraph = fun _ => true := by
  funext v
  have which : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases which with rfl | rfl | rfl | rfl <;> decide +kernel

def incidentClicks (graph : List (Edge V)) (choose : Edge V → Bool) (v : V) : Nat :=
  graph.countP (fun e => choose e && (point e.1 v || point e.2 v))

theorem one_click_implies_boundary_ones (graph : List (Edge V)) (choose : Edge V → Bool)
    (loopless : ∀ e ∈ graph, e.1 ≠ e.2) (one : ∀ v, incidentClicks graph choose v = 1) :
    boundary (graph.filter choose) = fun _ => true := by
  funext v
  have count := one v
  have selected : boundary (graph.filter choose) v =
      parity (fun e => choose e && edgeValue e v) graph := by
    clear loopless count one
    induction graph with
    | nil => rfl
    | cons e es ih =>
      cases selected : choose e <;> simp [boundary, parity, selected] at ih ⊢ <;> rw [ih]
  have mask : ∀ e ∈ graph, (choose e && edgeValue e v) =
      (choose e && (point e.1 v || point e.2 v)) := by
    intro e member
    have distinct := loopless e member
    unfold edgeValue point
    by_cases left : e.1 = v <;> by_cases right : e.2 = v
    · exact (distinct (left.trans right.symm)).elim
    all_goals simp [left, right]
  rw [selected, parity_congr graph mask, parity_counts_odd,
    ← show incidentClicks graph choose v =
      graph.countP (fun e => choose e && (point e.1 v || point e.2 v)) from rfl, count]
  decide

theorem even_star_no_one_click (choose : Edge (Fin 4) → Bool)
    (one : ∀ v, incidentClicks starGraph choose v = 1) : False := by
  have center := one 0
  have leaf1 := one 1
  have leaf2 := one 2
  have leaf3 := one 3
  cases first : choose (0,1) <;> cases second : choose (0,2) <;> cases third : choose (0,3) <;>
    simp [incidentClicks, starGraph, point, first, second, third, List.countP_cons] at *

#print axioms walk_boundary
#print axioms parity_counts_odd
#print axioms boundary_has_zero_syndrome
#print axioms route_residual
#print axioms boundary_iff_zero_syndrome
#print axioms dual_null_iff_constant_on_components
#print axioms boundary_iff_orthogonal_to_dual_null
#print axioms same_syndrome_iff_boundary_difference
#print axioms fixed_root_chain_realizes_its_syndrome
#print axioms syndrome_zero_off_roots
#print axioms minimum_boundary_distance
#print axioms archived_context_connected
#print axioms archived_boundary_iff_even
#print axioms archived_ones_minimum_distance
#print axioms archived_ones_not_a_boundary
#print axioms even_star_ones_are_boundary
#print axioms one_click_implies_boundary_ones
#print axioms even_star_no_one_click

end ContextGraphBoundary
