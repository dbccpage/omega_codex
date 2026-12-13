import Aleph.«0.4.4.0.54.FreeAbelian»

/-!
# Aleph.«0.4.4.0.59.GraphHomology»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/GraphHomology.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/- Imported so that this repository carries its own Lean evidence.
   Original sha256: ca85b02417bf1ce3d0d61ee15bf04c4842f107f69671bed4a35255219bdf0d52 (bytes as found)
   Imported on    : 2026-10-22
   Module         : Imported.PreGenesisToMssn.GraphHomology
   Changes        : local import lines rewritten to the Imported namespace; line endings normalised to LF;
                    no declaration, proof or comment of the original was edited.
                    Port notes (version drift): none.
   AuthorityEffect: None. -/

/-! Integral zeroth graph homology is free on the connected components.
Graphs have separately typed vertices and edges; loops and parallel edges are
allowed. Connectivity ignores edge orientation but the chain boundary retains it.
The construction works for arbitrary carriers, including the empty graph.
-/
namespace PreMssn.GraphHomology
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology FreeAbelian
universe u

structure Graph where
  Vertex : Type u
  Edge : Type u
  source : Edge → Vertex
  target : Edge → Vertex

inductive Connected (G : Graph.{u}) : G.Vertex → G.Vertex → Prop where
  | refl (v) : Connected G v v
  | edge (e) : Connected G (G.source e) (G.target e)
  | symm {v w} : Connected G v w → Connected G w v
  | trans {v w z} : Connected G v w → Connected G w z → Connected G v z

def componentSetoid (G : Graph.{u}) : Setoid G.Vertex where
  r := Connected G
  iseqv := ⟨Connected.refl, Connected.symm, Connected.trans⟩

def Component (G : Graph.{u}) := Quotient (componentSetoid G)
def component (G : Graph.{u}) (v : G.Vertex) : Component G := Quotient.mk _ v

theorem component_eq_iff (G : Graph.{u}) (v w : G.Vertex) :
    component G v = component G w ↔ Connected G v w :=
  ⟨fun h => Quotient.exact (s := componentSetoid G) h,
   fun h => Quotient.sound (s := componentSetoid G) h⟩

def boundary (G : Graph.{u}) : AddHom (Free G.Edge) (Free G.Vertex) :=
  extend (fun e => gen (G.target e) - gen (G.source e))

theorem boundary_gen (G : Graph.{u}) (e : G.Edge) :
    boundary G (gen e) = gen (G.target e) - gen (G.source e) := rfl

theorem loop_boundary_zero (G : Graph.{u}) (e : G.Edge)
    (loop : G.target e = G.source e) : boundary G (gen e) = 0 := by
  rw [boundary_gen, loop, sub_self]

abbrev H0 (G : Graph.{u}) := ImageQuotient (boundary G)
def vertexClass (G : Graph.{u}) (v : G.Vertex) : H0 G :=
  quotientProjection (boundary G) (gen v)

theorem vertexClass_connected (G : Graph.{u}) {v w : G.Vertex}
    (h : Connected G v w) : vertexClass G v = vertexClass G w := by
  induction h with
  | refl => rfl
  | edge e =>
    have hz : quotientProjection (boundary G) (boundary G (gen e)) = 0 :=
      (quotient_class_zero_iff (boundary G) _).mpr ⟨gen e, rfl⟩
    rw [boundary_gen, (quotientProjection (boundary G)).map_sub] at hz
    exact (sub_eq_zero_iff.mp hz).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def componentClass (G : Graph.{u}) : Component G → H0 G := fun c =>
  Quotient.liftOn c (vertexClass G) (fun _ _ h => vertexClass_connected G h)

def componentProjection (G : Graph.{u}) : AddHom (Free G.Vertex) (Free (Component G)) :=
  FreeAbelian.map (component G)

theorem componentProjection_boundary (G : Graph.{u}) (b : Free G.Edge) :
    componentProjection G (boundary G b) = 0 := by
  apply hom_ext ((componentProjection G).comp (boundary G))
    (AddHom.zero (Free G.Edge) (Free (Component G))) _ b
  intro e
  change componentProjection G (boundary G (gen e)) = 0
  rw [boundary_gen, (componentProjection G).map_sub]
  change gen (component G (G.target e)) - gen (component G (G.source e)) = 0
  rw [(component_eq_iff G _ _).mpr (Connected.edge e), sub_self]

def toComponents (G : Graph.{u}) : AddHom (H0 G) (Free (Component G)) :=
  quotientDescend (boundary G) (componentProjection G) (componentProjection_boundary G)

def fromComponents (G : Graph.{u}) : AddHom (Free (Component G)) (H0 G) :=
  extend (componentClass G)

theorem from_to_vertex (G : Graph.{u}) (v : G.Vertex) :
    fromComponents G (toComponents G (vertexClass G v)) = vertexClass G v := rfl

theorem from_to (G : Graph.{u}) (q : H0 G) :
    fromComponents G (toComponents G q) = q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    exact hom_ext
      ((fromComponents G).comp ((toComponents G).comp (quotientProjection (boundary G))))
      (quotientProjection (boundary G)) (from_to_vertex G) x

theorem to_from (G : Graph.{u}) (q : Free (Component G)) :
    toComponents G (fromComponents G q) = q := by
  apply hom_ext ((toComponents G).comp (fromComponents G)) (AddHom.identity _) _ q
  intro c
  induction c using Quotient.inductionOn with
  | _ v => rfl

/-- The integral boundary quotient is isomorphic to the free abelian group
on the actual orientation-forgetting connected-component quotient. -/
def h0ComponentIso (G : Graph.{u}) : AddIso (H0 G) (Free (Component G)) where
  forward := toComponents G
  backward := fromComponents G
  left_inverse := from_to G
  right_inverse := to_from G

theorem vertex_class_eq_iff_connected (G : Graph.{u}) (v w : G.Vertex) :
    vertexClass G v = vertexClass G w ↔ Connected G v w := by
  constructor
  · intro h
    have hgen : gen (component G v) = gen (component G w) := congrArg (toComponents G) h
    classical
    let distinguish : Component G → Int := fun c => if c = component G v then 1 else 0
    have heq := congrArg (extend distinguish) hgen
    change distinguish (component G v) = distinguish (component G w) at heq
    have hc : component G w = component G v := by
      by_cases hn : component G w = component G v
      · exact hn
      · simp [distinguish, hn] at heq
    exact (component_eq_iff G v w).mp hc.symm
  · exact vertexClass_connected G

instance punitGroup : AddCommGroup PUnit where
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  add_zero _ := Subsingleton.elim _ _
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  neg_add_cancel _ := rfl
  sub_eq_add_neg _ _ := rfl

/-- The degree-zero chain fragment of the graph, with zero outgoing group. -/
def complex (G : Graph.{u}) : Complex where
  upper := Free G.Edge
  middle := Free G.Vertex
  lower := PUnit
  boundary := boundary G
  differential := AddHom.zero _ _
  square_zero _ := rfl

def asCycle (G : Graph.{u}) : AddHom (Free G.Vertex) (Cycle (complex G)) where
  toFun x := ⟨x, rfl⟩
  map_zero := rfl
  map_add _ _ := rfl

def cycleValue (G : Graph.{u}) : AddHom (Cycle (complex G)) (Free G.Vertex) where
  toFun x := x.val
  map_zero := rfl
  map_add _ _ := rfl

def toH0 (G : Graph.{u}) : AddHom (Homology (complex G)) (H0 G) :=
  quotientDescend (boundaryCycle (complex G))
    ((quotientProjection (boundary G)).comp (cycleValue G)) (by
      intro b
      exact (quotient_class_zero_iff (boundary G) _).mpr ⟨b, rfl⟩)

def fromH0 (G : Graph.{u}) : AddHom (H0 G) (Homology (complex G)) :=
  quotientDescend (boundary G)
    ((quotientProjection (boundaryCycle (complex G))).comp (asCycle G)) (by
      intro b
      exact (quotient_class_zero_iff (boundaryCycle (complex G)) _).mpr ⟨b, rfl⟩)

/-- Identifies the graph presentation quotient with the previously constructed
kernel/image homology group, not merely a group named H0. -/
def homologyH0Iso (G : Graph.{u}) : AddIso (Homology (complex G)) (H0 G) where
  forward := toH0 G
  backward := fromH0 G
  left_inverse q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      apply congrArg (quotientProjection (boundaryCycle (complex G)))
      exact Subtype.ext rfl
  right_inverse q := by
    induction q using Quotient.inductionOn with
    | _ x => rfl

end PreMssn.GraphHomology

namespace PreMssn.GraphHomology.Finite

/-- A finite closure calculation for the bounded runtime replay. Its comparison
with the other runtimes is tested separately from the carrier-general theorem. -/
def adjacent (endpoints : List Int) (a b : Nat) : Bool :=
  (List.range (endpoints.length / 2)).any fun k =>
    let s := endpoints.getD (2*k) 0
    let t := endpoints.getD (2*k+1) 0
    (s == (a : Int) && t == (b : Int)) || (s == (b : Int) && t == (a : Int))

def reach (n : Nat) (endpoints : List Int) (v : Nat) : Nat → List Nat
  | 0 => [v]
  | k+1 =>
    let old := reach n endpoints v k
    (List.range n).filter fun w => old.any fun x => x == w || adjacent endpoints x w

def root (n : Nat) (endpoints : List Int) (v : Nat) : Nat :=
  (reach n endpoints v n).foldl Nat.min v

def componentTotals (n : Nat) (endpoints coefficients : List Int) : List Int :=
  ((List.range n).filter (fun v => root n endpoints v == v)).flatMap fun (v : Nat) =>
    [(v : Int), ((List.range n).map fun w =>
      if root n endpoints w == v then coefficients.getD w 0 else 0).sum]

/-- Well-formedness of an integer endpoint-pair list for vertices `Fin n`. -/
def ValidEndpoints (n : Nat) (endpoints : List Int) : Prop :=
  ∀ k : Nat, k < endpoints.length / 2 →
    (0 : Int) ≤ endpoints.getD (2 * k) 0 ∧ endpoints.getD (2 * k) 0 < (n : Int) ∧
    (0 : Int) ≤ endpoints.getD (2 * k + 1) 0 ∧ endpoints.getD (2 * k + 1) 0 < (n : Int)

private theorem int_toNat_lt {x : Int} {n : Nat} (h0 : (0 : Int) ≤ x) (hn : x < (n : Int)) :
    x.toNat < n := by
  cases x with
  | ofNat m => exact Int.ofNat_lt.mp hn
  | negSucc k => exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero k))

/-- Graph on `Fin n` induced by a valid flat endpoint-pair list `endpoints`. -/
def toGraph (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints) : Graph.{0} where
  Vertex := Fin n
  Edge := Fin (endpoints.length / 2)
  source e := ⟨(endpoints.getD (2 * e.1) 0).toNat,
    int_toNat_lt (hvalid e.1 e.2).1 (hvalid e.1 e.2).2.1⟩
  target e := ⟨(endpoints.getD (2 * e.1 + 1) 0).toNat,
    int_toNat_lt (hvalid e.1 e.2).2.2.1 (hvalid e.1 e.2).2.2.2⟩

theorem adjacent_symm (endpoints : List Int) (a b : Nat) :
    adjacent endpoints a b = adjacent endpoints b a := by
  unfold adjacent
  congr 1
  funext k
  exact Bool.or_comm _ _

private theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => h ▸ decide_eq_true rfl⟩

private theorem int_beq_nat_iff {x : Int} (hx : (0 : Int) ≤ x) (m : Nat) :
    (x == (m : Int)) = true ↔ x.toNat = m := by
  cases x with
  | ofNat k =>
      constructor
      · intro heq
        exact Int.ofNat.inj (of_decide_eq_true heq)
      · intro heq
        cases heq
        exact decide_eq_true rfl
  | negSucc k => exact absurd hx (Int.not_le.mpr (Int.negSucc_lt_zero k))

/-- Boolean `adjacent` holds iff an edge in `toGraph` joins `a` and `b` in either orientation. -/
theorem adjacent_iff_edge (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    (a b : Fin n) :
    adjacent endpoints a.1 b.1 = true ↔
      ∃ e : (toGraph n endpoints hvalid).Edge,
        ((toGraph n endpoints hvalid).source e = a ∧ (toGraph n endpoints hvalid).target e = b) ∨
        ((toGraph n endpoints hvalid).source e = b ∧ (toGraph n endpoints hvalid).target e = a) := by
  unfold adjacent
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hkmem, hpair⟩
    have hk : k < endpoints.length / 2 := List.mem_range.mp hkmem
    have hv := hvalid k hk
    let e : (toGraph n endpoints hvalid).Edge := ⟨k, hk⟩
    refine ⟨e, ?_⟩
    rcases (Bool.or_eq_true _ _).mp hpair with h1 | h2
    · have h1' := (Bool.and_eq_true _ _).mp h1
      left
      exact ⟨Fin.ext ((int_beq_nat_iff hv.1 a.1).mp h1'.1),
             Fin.ext ((int_beq_nat_iff hv.2.2.1 b.1).mp h1'.2)⟩
    · have h2' := (Bool.and_eq_true _ _).mp h2
      right
      exact ⟨Fin.ext ((int_beq_nat_iff hv.1 b.1).mp h2'.1),
             Fin.ext ((int_beq_nat_iff hv.2.2.1 a.1).mp h2'.2)⟩
  · rintro ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · refine ⟨e.1, List.mem_range.mpr e.2, (Bool.or_eq_true _ _).mpr (Or.inl ?_)⟩
      have hv := hvalid e.1 e.2
      have hsa : (endpoints.getD (2 * e.1) 0).toNat = a.1 := congrArg Fin.val hs
      have htb : (endpoints.getD (2 * e.1 + 1) 0).toNat = b.1 := congrArg Fin.val ht
      exact (Bool.and_eq_true _ _).mpr
        ⟨(int_beq_nat_iff hv.1 a.1).mpr hsa, (int_beq_nat_iff hv.2.2.1 b.1).mpr htb⟩
    · refine ⟨e.1, List.mem_range.mpr e.2, (Bool.or_eq_true _ _).mpr (Or.inr ?_)⟩
      have hv := hvalid e.1 e.2
      have hsb : (endpoints.getD (2 * e.1) 0).toNat = b.1 := congrArg Fin.val hs
      have hta : (endpoints.getD (2 * e.1 + 1) 0).toNat = a.1 := congrArg Fin.val ht
      exact (Bool.and_eq_true _ _).mpr
        ⟨(int_beq_nat_iff hv.1 b.1).mpr hsb, (int_beq_nat_iff hv.2.2.1 a.1).mpr hta⟩

theorem mem_reach_lt (n : Nat) (endpoints : List Int) {v : Nat} (hv : v < n) :
    ∀ k w : Nat, w ∈ reach n endpoints v k → w < n
  | 0, w, hw => by
      dsimp [reach] at hw
      cases List.mem_singleton.mp hw
      exact hv
  | k + 1, w, hw => by
      dsimp [reach] at hw
      exact List.mem_range.mp (List.mem_filter.mp hw).1

theorem mem_reach_self (n : Nat) (endpoints : List Int) {v : Nat} (hv : v < n) :
    ∀ k : Nat, v ∈ reach n endpoints v k
  | 0 => List.Mem.head _
  | k + 1 => by
      dsimp [reach]
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hv, List.any_eq_true.mpr ?_⟩
      exact ⟨v, mem_reach_self n endpoints hv k, (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))⟩

theorem mem_reach_step (n : Nat) (endpoints : List Int) {v : Nat} (k : Nat)
    {x w : Nat} (hx : x ∈ reach n endpoints v k) (hw : w < n)
    (hadj : adjacent endpoints x w = true) :
    w ∈ reach n endpoints v (k + 1) := by
  dsimp [reach]
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr hw, List.any_eq_true.mpr ⟨x, hx, (Bool.or_eq_true _ _).mpr (Or.inr hadj)⟩⟩

theorem mem_reach_mono (n : Nat) (endpoints : List Int) {v : Nat} (hv : v < n) (k : Nat)
    {w : Nat} (hw : w ∈ reach n endpoints v k) :
    w ∈ reach n endpoints v (k + 1) := by
  dsimp [reach]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (mem_reach_lt n endpoints hv k w hw), List.any_eq_true.mpr ?_⟩
  exact ⟨w, hw, (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))⟩

theorem mem_reach_mono_le (n : Nat) (endpoints : List Int) {v : Nat} (hv : v < n)
    {k₁ k₂ w : Nat} (hle : k₁ ≤ k₂) (hw : w ∈ reach n endpoints v k₁) :
    w ∈ reach n endpoints v k₂ := by
  induction hle with
  | refl => exact hw
  | step _ ih => exact mem_reach_mono n endpoints hv _ ih

/-- Soundness of `reach`: every vertex in `reach n endpoints v.1 k` is `Connected` to `v` in `toGraph`. -/
theorem mem_reach_sound (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    (v : Fin n) : ∀ k : Nat, ∀ w : Fin n,
      w.1 ∈ reach n endpoints v.1 k → Connected (toGraph n endpoints hvalid) v w
  | 0, w, hw => by
      dsimp [reach] at hw
      have hvw : w.1 = v.1 := List.mem_singleton.mp hw
      have hveq : v = w := Fin.ext hvw.symm
      rw [hveq]
      exact @Connected.refl (toGraph n endpoints hvalid) w
  | k + 1, w, hw => by
      dsimp [reach] at hw
      have hany := (List.mem_filter.mp hw).2
      rcases List.any_eq_true.mp hany with ⟨x, hx, hstep⟩
      let xFin : Fin n := ⟨x, mem_reach_lt n endpoints v.2 k x hx⟩
      have hconn_x : Connected (toGraph n endpoints hvalid) v xFin :=
        mem_reach_sound n endpoints hvalid v k xFin hx
      rcases (Bool.or_eq_true _ _).mp hstep with heq | hadj
      · have hxw : x = w.1 := of_decide_eq_true heq
        have hfeq : xFin = w := Fin.ext hxw
        rw [← hfeq]
        exact hconn_x
      · rcases (adjacent_iff_edge n endpoints hvalid xFin w).mp hadj with ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
        · have he : Connected (toGraph n endpoints hvalid) xFin w := by
            rw [← hs, ← ht]
            exact Connected.edge e
          exact Connected.trans hconn_x he
        · have he : Connected (toGraph n endpoints hvalid) xFin w := by
            rw [← hs, ← ht]
            exact Connected.symm (Connected.edge e)
          exact Connected.trans hconn_x he

/-- Walk of `adjacent` steps on vertices `< n` used to shorten connected paths constructively. -/
private inductive AdjWalk (n : Nat) (endpoints : List Int) (v : Nat) : Nat → List Nat → Prop where
  | start (hv : v < n) : AdjWalk n endpoints v v [v]
  | step {x w : Nat} {xs : List Nat} :
      AdjWalk n endpoints v x xs → w < n → adjacent endpoints x w = true →
      AdjWalk n endpoints v w (xs ++ [w])

private theorem adjWalk_source_lt {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) : v < n := by
  induction h with
  | start hv => exact hv
  | step _ _ _ ih => exact ih

private theorem adjWalk_target_lt {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) : w < n := by
  induction h with
  | start hv => exact hv
  | step _ hw _ _ => exact hw

private theorem adjWalk_mem_lt {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) : ∀ z : Nat, z ∈ xs → z < n := by
  induction h with
  | start hv =>
      intro z hz
      cases List.mem_singleton.mp hz
      exact hv
  | step _ hw _ ih =>
      intro z hz
      rcases List.mem_append.mp hz with hz' | hz'
      · exact ih z hz'
      · cases List.mem_singleton.mp hz'
        exact hw

private theorem adjWalk_nonempty {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) : xs ≠ [] := by
  cases h with
  | start => exact List.cons_ne_nil _ _
  | step _ _ _ => exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

private theorem adjWalk_append {n : Nat} {endpoints : List Int} {a b c : Nat} {xs ys : List Nat}
    (h1 : AdjWalk n endpoints a b xs) (h2 : AdjWalk n endpoints b c ys) :
    ∃ zs : List Nat, AdjWalk n endpoints a c zs := by
  induction h2 with
  | start => exact ⟨xs, h1⟩
  | step _ hw hadj ih =>
      obtain ⟨zs, hzs⟩ := ih
      exact ⟨zs ++ [_], AdjWalk.step hzs hw hadj⟩

private theorem adjWalk_symm {n : Nat} {endpoints : List Int} {a b : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints a b xs) :
    ∃ ys : List Nat, AdjWalk n endpoints b a ys := by
  induction h with
  | start hv => exact ⟨[_], AdjWalk.start hv⟩
  | step hax hw hadj ih =>
      obtain ⟨ys, hys⟩ := ih
      rw [adjacent_symm] at hadj
      let hstep := AdjWalk.step (AdjWalk.start hw) (adjWalk_target_lt hax) hadj
      exact adjWalk_append hstep hys

private theorem adjWalk_of_connected (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    {v w : (toGraph n endpoints hvalid).Vertex} (hc : Connected (toGraph n endpoints hvalid) v w) :
    ∃ xs : List Nat, AdjWalk n endpoints (v : Fin n).1 (w : Fin n).1 xs := by
  induction hc with
  | refl u => exact ⟨[(u : Fin n).1], AdjWalk.start (u : Fin n).2⟩
  | edge e =>
      have hadj : adjacent endpoints ((toGraph n endpoints hvalid).source e).1
          ((toGraph n endpoints hvalid).target e).1 = true :=
        (adjacent_iff_edge n endpoints hvalid
          ((toGraph n endpoints hvalid).source e) ((toGraph n endpoints hvalid).target e)).mpr
          ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨_, AdjWalk.step (AdjWalk.start ((toGraph n endpoints hvalid).source e).2)
        ((toGraph n endpoints hvalid).target e).2 hadj⟩
  | symm _ ih =>
      obtain ⟨xs, hxs⟩ := ih
      exact adjWalk_symm hxs
  | trans _ _ ih1 ih2 =>
      obtain ⟨xs, hxs⟩ := ih1
      obtain ⟨ys, hys⟩ := ih2
      exact adjWalk_append hxs hys

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (y == x) || memNat x ys

private theorem memNat_iff (x : Nat) (xs : List Nat) : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | cons y ys ih =>
      dsimp [memNat]
      rw [Bool.or_eq_true, nat_beq_iff, ih]
      constructor
      · rintro (rfl | hmem)
        · exact List.Mem.head _
        · exact List.Mem.tail _ hmem
      · intro hmem
        cases hmem with
        | head => exact Or.inl rfl
        | tail _ h => exact Or.inr h

private def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && allDistinctNat xs

private theorem allDistinctNat_append_left {xs ys : List Nat}
    (h : allDistinctNat (xs ++ ys) = true) : allDistinctNat xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append, allDistinctNat, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      constructor
      · cases hm : memNat a xs with
        | false => rfl
        | true =>
            have hmem : a ∈ xs ++ ys := List.mem_append.mpr (Or.inl ((memNat_iff a xs).mp hm))
            have hmemb : memNat a (xs ++ ys) = true := (memNat_iff a (xs ++ ys)).mpr hmem
            rw [hmemb] at h
            cases h.1
      · exact ih h.2

private theorem allDistinctNat_append_singleton {xs : List Nat} {x : Nat}
    (hd : allDistinctNat xs = true) (hnot : memNat x xs = false) :
    allDistinctNat (xs ++ [x]) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true'] at hd
      dsimp [memNat] at hnot
      have hnot_ax : (a == x) = false := by
        cases h1 : (a == x) with
        | false => rfl
        | true => rw [h1] at hnot; simp at hnot
      have hnot_xs : memNat x xs = false := by
        cases h2 : memNat x xs with
        | false => rfl
        | true => rw [h2] at hnot; simp at hnot
      simp only [List.cons_append, allDistinctNat, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · cases hm : memNat a (xs ++ [x]) with
        | false => rfl
        | true =>
            rcases List.mem_append.mp ((memNat_iff a (xs ++ [x])).mp hm) with hleft | hright
            · have hm1 := (memNat_iff a xs).mpr hleft
              rw [hm1] at hd
              cases hd.1
            · have hax : a = x := List.mem_singleton.mp hright
              have hxx : (x == x) = true := decide_eq_true rfl
              rw [hax, hxx] at hnot_ax
              cases hnot_ax
      · exact ih hd.2 hnot_xs

private theorem adjWalk_prefix_of_mem {n : Nat} {endpoints : List Int} {v z w : Nat}
    {xs : List Nat}
    (hwalk : AdjWalk n endpoints v z xs)
    (hdist : allDistinctNat xs = true)
    (hmem : memNat w xs = true) :
    ∃ ys : List Nat, AdjWalk n endpoints v w ys ∧ allDistinctNat ys = true := by
  induction hwalk with
  | start hv =>
      have hvw : v = w := of_decide_eq_true (by simpa [memNat] using hmem)
      subst hvw
      exact ⟨_, AdjWalk.start hv, rfl⟩
  | step hpre hlast hadj ih =>
      rcases List.mem_append.mp ((memNat_iff w _).mp hmem) with hleft | hright
      · exact ih (allDistinctNat_append_left hdist) ((memNat_iff w _).mpr hleft)
      · cases List.mem_singleton.mp hright
        exact ⟨_, AdjWalk.step hpre hlast hadj, hdist⟩

private theorem adjWalk_to_allDistinct {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) :
    ∃ ys : List Nat, AdjWalk n endpoints v w ys ∧ allDistinctNat ys = true := by
  induction h with
  | start hv => exact ⟨[v], AdjWalk.start hv, rfl⟩
  | step hpre hw hadj ih =>
      obtain ⟨ys, hys, hdist⟩ := ih
      cases hmem : memNat _ ys with
      | false =>
          exact ⟨ys ++ [_], AdjWalk.step hys hw hadj, allDistinctNat_append_singleton hdist hmem⟩
      | true =>
          exact adjWalk_prefix_of_mem hys hdist hmem

private def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseNat x ys

private theorem mem_eraseNat_of_ne {x y : Nat} {xs : List Nat}
    (hne : x ≠ y) (hy : y ∈ xs) : y ∈ eraseNat x xs := by
  induction xs with
  | nil => cases hy
  | cons a xs ih =>
      dsimp [eraseNat]
      cases hxa : x == a with
      | true =>
          have heq : x = a := of_decide_eq_true hxa
          cases hy with
          | head => exact absurd heq hne
          | tail _ hy' => exact hy'
      | false =>
          cases hy with
          | head => exact List.Mem.head _
          | tail _ hy' => exact List.Mem.tail _ (ih hy')

private theorem length_eraseNat_lt {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (eraseNat x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      dsimp [eraseNat]
      cases hxa : x == a with
      | true => rfl
      | false =>
          cases hx with
          | head =>
              have hxx : (x == x) = true := decide_eq_true rfl
              rw [hxx] at hxa
              cases hxa
          | tail _ hx' =>
              have := ih hx'
              simp [List.length_cons, this]

private theorem allDistinctNat_length_le_of_subset :
    ∀ (xs ys : List Nat), allDistinctNat xs = true → (∀ z, z ∈ xs → z ∈ ys) →
      xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hdist, hsub => by
      simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true'] at hdist
      have hx : x ∈ ys := hsub x (List.Mem.head _)
      have hlen := length_eraseNat_lt hx
      have hsub' : ∀ z, z ∈ xs → z ∈ eraseNat x ys := by
        intro z hz
        have hzx : x ≠ z := by
          intro heq
          subst heq
          have hm := (memNat_iff x xs).mpr hz
          rw [hm] at hdist
          cases hdist.1
        exact mem_eraseNat_of_ne hzx (hsub z (List.Mem.tail _ hz))
      have ih := allDistinctNat_length_le_of_subset xs (eraseNat x ys) hdist.2 hsub'
      calc (x :: xs).length = xs.length + 1 := rfl
        _ ≤ (eraseNat x ys).length + 1 := Nat.succ_le_succ ih
        _ = ys.length := hlen

private theorem adjWalk_mem_reach {n : Nat} {endpoints : List Int} {v w : Nat} {xs : List Nat}
    (h : AdjWalk n endpoints v w xs) :
    w ∈ reach n endpoints v (xs.length - 1) := by
  induction h with
  | start _ => exact List.Mem.head _
  | @step _ w xs hpre hw hadj ih =>
      have heq : (xs ++ [w]).length - 1 = (xs.length - 1) + 1 := by
        cases hpre <;> simp [List.length_append]
      rw [heq]
      exact mem_reach_step n endpoints _ ih hw hadj

/-- Completeness of `reach n endpoints v.1 n`: every vertex `Connected` to `v` in `toGraph`
appears in `reach n endpoints v.1 n`. -/
theorem mem_reach_complete (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    {v w : Fin n} (hc : Connected (toGraph n endpoints hvalid) v w) :
    w.1 ∈ reach n endpoints v.1 n := by
  obtain ⟨xs, hxs⟩ := adjWalk_of_connected n endpoints hvalid hc
  obtain ⟨ys, hys, hdist⟩ := adjWalk_to_allDistinct hxs
  have hlen : ys.length ≤ n := by
    have hsub : ∀ z, z ∈ ys → z ∈ List.range n := fun z hz =>
      List.mem_range.mpr (adjWalk_mem_lt hys z hz)
    have hl := allDistinctNat_length_le_of_subset ys (List.range n) hdist hsub
    simpa [List.length_range] using hl
  have hreach := adjWalk_mem_reach hys
  have hle : ys.length - 1 ≤ n := Nat.le_trans (Nat.sub_le _ 1) hlen
  exact mem_reach_mono_le n endpoints v.2 hle hreach

/-- Exact equivalence between finite `reach n endpoints v.1 n` membership and `Connected` in `toGraph`. -/
theorem mem_reach_n_iff_connected (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    (v w : Fin n) :
    w.1 ∈ reach n endpoints v.1 n ↔ Connected (toGraph n endpoints hvalid) v w :=
  ⟨mem_reach_sound n endpoints hvalid v n w, mem_reach_complete n endpoints hvalid⟩

private theorem foldl_min_le_init (xs : List Nat) (acc : Nat) :
    xs.foldl Nat.min acc ≤ acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons a xs ih =>
      exact Nat.le_trans (ih (Nat.min acc a)) (Nat.min_le_left acc a)

private theorem foldl_min_le_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) (acc : Nat) :
    xs.foldl Nat.min acc ≤ x := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a xs ih =>
      dsimp [List.foldl]
      cases hx with
      | head => exact Nat.le_trans (foldl_min_le_init xs (Nat.min acc x)) (Nat.min_le_right acc x)
      | tail _ hx' => exact ih hx' (Nat.min acc a)

private theorem foldl_min_mem_or_eq (xs : List Nat) (acc : Nat) :
    xs.foldl Nat.min acc = acc ∨ xs.foldl Nat.min acc ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
      dsimp [List.foldl]
      rcases ih (Nat.min acc a) with heq | hmem
      · rw [heq]
        rcases Nat.le_total acc a with hle | hle
        · exact Or.inl (Nat.min_eq_left hle)
        · have hmin : Nat.min acc a = a := Nat.min_eq_right hle
          rw [hmin]
          exact Or.inr (List.Mem.head _)
      · exact Or.inr (List.Mem.tail _ hmem)

theorem root_mem_reach (n : Nat) (endpoints : List Int) {v : Nat} (hv : v < n) :
    root n endpoints v ∈ reach n endpoints v n := by
  unfold root
  rcases foldl_min_mem_or_eq (reach n endpoints v n) v with heq | hmem
  · rw [heq]
    exact mem_reach_self n endpoints hv n
  · exact hmem

theorem root_le_of_mem_reach (n : Nat) (endpoints : List Int) (v : Nat) {w : Nat}
    (hw : w ∈ reach n endpoints v n) :
    root n endpoints v ≤ w :=
  foldl_min_le_mem hw v

/-- Two vertices `v, w : Fin n` have equal `root` values iff they are `Connected` in `toGraph`. -/
theorem root_eq_iff_connected (n : Nat) (endpoints : List Int) (hvalid : ValidEndpoints n endpoints)
    (v w : Fin n) :
    root n endpoints v.1 = root n endpoints w.1 ↔
      Connected (toGraph n endpoints hvalid) v w := by
  constructor
  · intro hroot
    have hrv_mem : root n endpoints v.1 ∈ reach n endpoints v.1 n :=
      root_mem_reach n endpoints v.2
    have hrv_lt : root n endpoints v.1 < n :=
      mem_reach_lt n endpoints v.2 n _ hrv_mem
    let r : Fin n := ⟨root n endpoints v.1, hrv_lt⟩
    have hvr : Connected (toGraph n endpoints hvalid) v r :=
      mem_reach_sound n endpoints hvalid v n r hrv_mem
    have hrw_mem : r.1 ∈ reach n endpoints w.1 n := by
      change root n endpoints v.1 ∈ reach n endpoints w.1 n
      rw [hroot]
      exact root_mem_reach n endpoints w.2
    have hwr : Connected (toGraph n endpoints hvalid) w r :=
      mem_reach_sound n endpoints hvalid w n r hrw_mem
    exact Connected.trans hvr (Connected.symm hwr)
  · intro hconn
    have hrv_mem_v : root n endpoints v.1 ∈ reach n endpoints v.1 n :=
      root_mem_reach n endpoints v.2
    have hrv_lt : root n endpoints v.1 < n :=
      mem_reach_lt n endpoints v.2 n _ hrv_mem_v
    let rv : Fin n := ⟨root n endpoints v.1, hrv_lt⟩
    have hvr : Connected (toGraph n endpoints hvalid) v rv :=
      mem_reach_sound n endpoints hvalid v n rv hrv_mem_v
    have hwr : Connected (toGraph n endpoints hvalid) w rv :=
      Connected.trans (Connected.symm hconn) hvr
    have hrv_mem_w : rv.1 ∈ reach n endpoints w.1 n :=
      mem_reach_complete n endpoints hvalid hwr
    have hle1 : root n endpoints w.1 ≤ root n endpoints v.1 :=
      root_le_of_mem_reach n endpoints w.1 hrv_mem_w
    have hrw_mem_w : root n endpoints w.1 ∈ reach n endpoints w.1 n :=
      root_mem_reach n endpoints w.2
    have hrw_lt : root n endpoints w.1 < n :=
      mem_reach_lt n endpoints w.2 n _ hrw_mem_w
    let rwFin : Fin n := ⟨root n endpoints w.1, hrw_lt⟩
    have hwrw : Connected (toGraph n endpoints hvalid) w rwFin :=
      mem_reach_sound n endpoints hvalid w n rwFin hrw_mem_w
    have hvrw : Connected (toGraph n endpoints hvalid) v rwFin :=
      Connected.trans hconn hwrw
    have hrw_mem_v : rwFin.1 ∈ reach n endpoints v.1 n :=
      mem_reach_complete n endpoints hvalid hvrw
    have hle2 : root n endpoints v.1 ≤ root n endpoints w.1 :=
      root_le_of_mem_reach n endpoints v.1 hrw_mem_v
    exact Nat.le_antisymm hle2 hle1

/-- Specification bridge to `GraphHomology.component`: two vertices have the same `root`
iff they lie in the same quotient `component` of `toGraph`. -/
theorem root_eq_iff_component_eq (n : Nat) (endpoints : List Int)
    (hvalid : ValidEndpoints n endpoints) (v w : Fin n) :
    root n endpoints v.1 = root n endpoints w.1 ↔
      component (toGraph n endpoints hvalid) v = component (toGraph n endpoints hvalid) w := by
  rw [root_eq_iff_connected n endpoints hvalid v w]
  exact (component_eq_iff (toGraph n endpoints hvalid) v w).symm

end PreMssn.GraphHomology.Finite
