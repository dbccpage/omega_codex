/-!
# Signed-graph balance (Z/2 gauge iff every closed walk is even), n-cycle parity, F2 triangle minimum

Source: PFP (github.com/dbccpage/proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths used:
* `papers/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md` (Section 2) and
  `.../code/tests/test_manuscript_examples.py` (`test_running_matrix_gauge_and_sign_change`,
  `test_all_positive_triangle_and_odd_self_loop_are_obstructions`);
* `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/aggregate_recreated_run/original_recovery_v1/final_v4/source_files/research/mssn_sn_tower/demos/demo_2/sign_switching.py`
  (`classify_sign_gauge`) and `.../demo_2/test_run_demo2_r1.py` (two-site TFI matrix);
* `workflows/dag/workflow_dag.json` (`WF9.math`; `WF18.math` is cited only);
* `workflows/wf18_dossier_replay_campaign/pilots/pilot_0000188/misc/source/claim.md`.
The legacy has no Lean for these; this module is a Lean 4.33 core-only reconstruction from
the prose and the Python statements, not a copy.

Layer: structural obstruction (a Z/2 gauge exists exactly when no closed walk is odd, for
graphs given with supplied component-wise root walks, see `RootPaths`). It
is not an algorithm for finding a gauge, not a frustration-index computation, not an
operational specification and not a performed witnessing, and it carries no reading of
the mathematics as a statement about any physical system.

Content. An edge is a record `(u, v, c)` with `c : Bool`; loops and repeated edges are
allowed. A gauge is `alpha : Nat -> Bool` with `alpha u ^^ alpha v = c` on every edge. A
step is an edge with a direction, `walkB a b w` checks that the steps chain from `a` to
`b`, and `parity w` is the xor of the labels. Theorems:
* `gauge_walk_parity`: if a gauge exists, every walk from `a` to `b` on the graph has
  parity `alpha a ^^ alpha b` (necessity, general); `even_of_gauge`: every closed walk is
  even; `odd_closed_walk_no_gauge`: one odd closed walk rules out every gauge.
* `edge_loop`, `gauge_or_odd_closed_walk`, `gauge_of_even_closed`: under the named
  admission `RootPaths` (a root map `rt` with `rt u = rt v` on every edge and, for each
  vertex `v` occurring in an edge, a supplied walk `path v` from `rt v` to `v` on the
  graph) the candidate `alpha v := parity (path v)` is a gauge, or some edge `e` has an
  odd closed walk `loop path e` at `rt e.u` (the gauge-or-odd-cycle certificate, stated
  with the candidate and the edge loop); if every closed walk is even the candidate is a
  gauge (sufficiency).
* `gauge_iff_even_closed`: the iff under `RootPaths`. The root map makes it component-wise:
  disconnected graphs are covered once a root and root walks are supplied per component.
  The admission asserts that every vertex occurring in an edge is reached from its root,
  and that edges stay within one root class.
* Fixtures: `odd_self_loop_no_gauge`, `odd_triangle_no_gauge` and
  `sufficiency_needs_paths_fixture` (negative); `running_example_gauge` (labels 1,1,0, gauge
  0,1,0, constant gauge fails); `disconnected_roots_fixture` (two loops: a per-vertex root
  map satisfies `RootPaths` and a gauge exists); `single_root_never` (negative: on the same
  two loops, no single root with any supplied paths satisfies `RootPaths`).
* `cycle_parity_iff`: for a label list `l` of arbitrary length, an assignment `s` with
  `s i ^^ s ((i+1) % n) = l i` for `i < n = l.length` exists iff `xorAll l = false`;
  `cycle_prefix_assignment` builds it as the prefix xor; `cycle_gauge_iff_xor` ties this to
  the gauge of the edge list `cycleEdges l`; fixtures `cycle_three_odd_no_assignment`,
  `cycle_one_odd_no_assignment`, `cycle_three_even_prefix`.
* F2 triangle: `resWt s0 s1 s2` is the Hamming weight of `(1,1,1) xor d0 s` on the
  triangle with edges (0,1),(1,2),(2,0). `tri_residual_ge_one`, `tri_residual_attained`,
  `tri_residual_weight_one_or_three`, `tri_minimiser_count`, `tri_minimiser_not_unique`.
* Two-site TFI table (entries scaled by 2): `tfi_table_symmetric`,
  `tfi_offdiag_nonpositive`, `tfi_labels_false`, `tfi_identity_gauge`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: vertices are `Nat`, labels and gauges are `Bool` (Z/2 coefficients); a
  graph is a finite edge list, a cycle is a list of labels.
* `RootPaths` (root and supplied walks): the sufficiency direction is carried with the
  paths given, one root per component through the root map `rt`. Spanning-forest
  construction and connectivity are not carried; `RootPaths` supplies them.
* `DecidableEq` on the edge and step records, derived.
* Chosen readout: the cycle vertex `i+1` is read as `(i+1) % n`; the xor-fold `xorAll` is
  a right fold; the TFI table is carried on `Int` after scaling by 2 (the legacy entries
  -1/2 become -1, the diagonal -1,1,1,-1 becomes -2,2,2,-2). That covers rational data
  only; no real-valued statement is made.
* The TFI table and the triangle are fixed named constants (J = 1, h = 1/2 as chosen in the
  legacy demo).

Restated.
* Legacy `classify_sign_gauge` is a BFS procedure returning a gauge or a simple odd cycle.
  Here the certificate is the statement `gauge_or_odd_closed_walk` (odd closed walk, not
  necessarily simple, from supplied paths), not an algorithm.
* Legacy WF9 also names a minimal repair (argmin); only the existence iff and the
  constructed assignment are carried.
* `cycle_parity_iff` needs no hypothesis `n >= 1`: for the empty list both sides hold, so
  the statement is stated for every list (stronger than the spec's `n >= 1`).
* The legacy frustration claim is about the weight of the residual; the verifier notes
  the minimiser is not unique, and `tri_minimiser_count` states 6 of 8 assignments attain
  weight 1 (the other two, the constant assignments, have weight 3).
* The legacy TFI check asserts all 16 entries; here the sign pattern and symmetry are
  carried, and the identity gauge is shown for the labels `[H_ij > 0]`.

Left out: frustration index and minimal repair argmin (a later slice), spanning-forest
construction, connectivity, a general gauge-or-odd-cycle algorithm, the WF18 triangle
(duplicate of `FoundationalBridges.frustrated_spin_cycle_no_joint_assignment`, cited, not
re-derived), weighted cycle duality, the seven original controls of the legacy demo.

Negative fixtures. `odd_self_loop_no_gauge` and `odd_triangle_no_gauge` show that an odd
closed walk blocks every gauge, so the evenness condition of `gauge_iff_even_closed` is
needed. `sufficiency_needs_paths_fixture` shows the candidate `parity (path v)` is not a
gauge when the supplied paths are not walks from the root, so `RootPaths` is needed for
that construction. `cycle_three_odd_no_assignment` and `cycle_one_odd_no_assignment` show
the xor condition is needed. `single_root_never` shows no single root with any supplied paths serves the two-loop
disconnected graph (`disconnected_roots_fixture` shows a root map does), which is why the root is a map. `tri_minimiser_not_unique` shows the
minimiser is not unique. The positive fixtures `running_example_gauge`, `tfi_labels_false`
and `tfi_identity_gauge` are not negative fixtures.

Minimum. `tri_residual_ge_one` with `tri_residual_attained`: TASK satisfy the three
antiferromagnetic bonds of the triangle (residual zero); COMPARISON CLASS all 8 spin
assignments `s : Bool^3`; COST MEASURE Hamming weight of the residual `(1,1,1) xor d0 s`.
The minimum over that class is 1. No other class or cost is claimed.
-/

namespace WitnessedDifference.SignedGraphBalance
structure Edge where
  u : Nat
  v : Nat
  c : Bool
  deriving DecidableEq

structure Step where
  e : Edge
  fwd : Bool
  deriving DecidableEq

def Step.src (s : Step) : Nat := if s.fwd then s.e.u else s.e.v
def Step.dst (s : Step) : Nat := if s.fwd then s.e.v else s.e.u
def Step.flip (s : Step) : Step := { e := s.e, fwd := !s.fwd }

def walkB : Nat → Nat → List Step → Bool
  | a, b, [] => a == b
  | a, b, s :: t => s.src == a && walkB s.dst b t

def parity : List Step → Bool
  | [] => false
  | s :: t => s.e.c ^^ parity t

def revW : List Step → List Step
  | [] => []
  | s :: t => revW t ++ [s.flip]

def OnGraph (es : List Edge) (w : List Step) : Prop := ∀ s ∈ w, s.e ∈ es
def Gauge (es : List Edge) (α : Nat → Bool) : Prop := ∀ e ∈ es, (α e.u ^^ α e.v) = e.c
def EvenClosed (es : List Edge) : Prop :=
  ∀ a w, OnGraph es w → walkB a a w = true → parity w = false
instance (es : List Edge) (w : List Step) : Decidable (OnGraph es w) := by
  unfold OnGraph
  infer_instance

def Occurs (es : List Edge) (v : Nat) : Prop := ∃ e ∈ es, e.u = v ∨ e.v = v
def RootPaths (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step) : Prop :=
  (∀ e ∈ es, rt e.u = rt e.v) ∧
    ∀ v, Occurs es v → OnGraph es (path v) ∧ walkB (rt v) v (path v) = true

theorem flip_src (s : Step) : s.flip.src = s.dst := by
  cases s with | mk e f => cases f <;> rfl
theorem flip_dst (s : Step) : s.flip.dst = s.src := by
  cases s with | mk e f => cases f <;> rfl

theorem walkB_append : ∀ (w1 w2 : List Step) (a m b : Nat),
    walkB a m w1 = true → walkB m b w2 = true → walkB a b (w1 ++ w2) = true := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 a m b h1 h2
    have : a = m := beq_iff_eq.1 h1
    subst this
    exact h2
  | cons s t ih =>
    intro w2 a m b h1 h2
    simp only [List.cons_append, walkB, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih w2 _ m b h1.2 h2⟩

theorem walkB_revW : ∀ (w : List Step) (a b : Nat),
    walkB a b w = true → walkB b a (revW w) = true := by
  intro w
  induction w with
  | nil =>
    intro a b h
    have : a = b := beq_iff_eq.1 h
    subst this
    exact beq_iff_eq.2 rfl
  | cons s t ih =>
    intro a b h
    simp only [walkB, Bool.and_eq_true] at h
    have h1 : s.src = a := beq_iff_eq.1 h.1
    refine walkB_append (revW t) [s.flip] b s.dst a (ih _ b h.2) ?_
    simp only [walkB, Bool.and_eq_true]
    exact ⟨beq_iff_eq.2 (flip_src s), beq_iff_eq.2 ((flip_dst s).trans h1)⟩

theorem onGraph_revW (es : List Edge) : ∀ w : List Step, OnGraph es w → OnGraph es (revW w) := by
  intro w
  induction w with
  | nil => intro _ s hs; simp [revW] at hs
  | cons x t ih =>
    intro h s hs
    rcases List.mem_append.1 hs with h1 | h1
    · exact ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) s h1
    · have : s = x.flip := List.mem_singleton.1 h1
      subst this
      exact h x (List.mem_cons_self ..)

theorem parity_append : ∀ (w1 w2 : List Step), parity (w1 ++ w2) = (parity w1 ^^ parity w2) := by
  intro w1 w2
  induction w1 with
  | nil => simp [parity]
  | cons s t ih => simp [parity, ih]

theorem parity_revW : ∀ w : List Step, parity (revW w) = parity w := by
  intro w
  induction w with
  | nil => rfl
  | cons s t ih => simp [revW, parity_append, parity, ih, Step.flip, Bool.xor_comm]

theorem bx1 : ∀ x y z : Bool, ((x ^^ y) ^^ (y ^^ z)) = (x ^^ z) := by decide
theorem bx2 : ∀ x y z : Bool, ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z) := by decide

theorem gauge_walk_parity (es : List Edge) (α : Nat → Bool) (hg : Gauge es α) :
    ∀ (w : List Step) (a b : Nat), OnGraph es w → walkB a b w = true →
      parity w = (α a ^^ α b) := by
  intro w
  induction w with
  | nil =>
    intro a b _ h
    have := beq_iff_eq.1 h
    subst this
    simp [parity]
  | cons s t ih =>
    intro a b hon h
    simp only [walkB, Bool.and_eq_true] at h
    have hsrc : s.src = a := beq_iff_eq.1 h.1
    have hs := hg s.e (hon s (List.mem_cons_self ..))
    have h2 := ih s.dst b (fun x hx => hon x (List.mem_cons_of_mem _ hx)) h.2
    simp only [parity]
    rw [h2]
    subst hsrc
    cases s with
    | mk e f =>
      cases f
      · simp only [Step.src, Step.dst] at *
        rw [← hs]
        exact bx2 _ _ _
      · simp only [Step.src, Step.dst] at *
        rw [← hs]
        exact bx1 _ _ _

theorem even_of_gauge (es : List Edge) (α : Nat → Bool) (hg : Gauge es α) : EvenClosed es := by
  intro a w hon h
  rw [gauge_walk_parity es α hg w a a hon h]
  exact Bool.xor_self _

def loop (path : Nat → List Step) (e : Edge) : List Step :=
  path e.u ++ ({ e := e, fwd := true } :: revW (path e.v))

theorem edge_loop (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step)
    (hp : RootPaths es rt path) (e : Edge) (he : e ∈ es) :
    OnGraph es (loop path e) ∧ walkB (rt e.u) (rt e.u) (loop path e) = true ∧
      parity (loop path e) = (parity (path e.u) ^^ (e.c ^^ parity (path e.v))) := by
  have hu := hp.2 e.u ⟨e, he, Or.inl rfl⟩
  have hv := hp.2 e.v ⟨e, he, Or.inr rfl⟩
  have hr := hp.1 e he
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.1 hs with h1 | h1
    · exact hu.1 s h1
    · rcases List.mem_cons.1 h1 with h2 | h2
      · subst h2; exact he
      · exact onGraph_revW es _ hv.1 s h2
  · apply walkB_append _ _ (rt e.u) e.u (rt e.u) hu.2
    simp only [walkB, Bool.and_eq_true]
    refine ⟨beq_iff_eq.2 rfl, ?_⟩
    rw [hr]
    exact walkB_revW _ _ _ hv.2
  · unfold loop
    rw [parity_append]
    simp only [parity, parity_revW]

theorem gauge_or_odd_closed_walk (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step)
    (hp : RootPaths es rt path) :
    Gauge es (fun v => parity (path v)) ∨
      ∃ e ∈ es, OnGraph es (loop path e) ∧ walkB (rt e.u) (rt e.u) (loop path e) = true ∧
        parity (loop path e) = true := by
  have key : ∀ l : List Edge, (∀ e ∈ l, ((parity (path e.u) ^^ parity (path e.v)) == e.c) = true) ∨
      ∃ e ∈ l, ((parity (path e.u) ^^ parity (path e.v)) == e.c) = false := by
    intro l
    induction l with
    | nil => exact Or.inl (fun e he => by simp at he)
    | cons x t ih =>
      cases hx : ((parity (path x.u) ^^ parity (path x.v)) == x.c) with
      | true =>
        rcases ih with h | ⟨e, he, h⟩
        · refine Or.inl (fun e he => ?_)
          rcases List.mem_cons.1 he with h2 | h2
          · subst h2; exact hx
          · exact h e h2
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩
      | false => exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
  rcases key es with h | ⟨e, he, h⟩
  · exact Or.inl (fun e he => beq_iff_eq.1 (h e he))
  · obtain ⟨h1, h2, h3⟩ := edge_loop es rt path hp e he
    refine Or.inr ⟨e, he, h1, h2, ?_⟩
    rw [h3]
    revert h
    generalize parity (path e.u) = x
    generalize parity (path e.v) = y
    generalize e.c = c
    revert x y c
    decide

theorem gauge_of_even_closed (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step)
    (hp : RootPaths es rt path) (hev : EvenClosed es) : ∃ α, Gauge es α := by
  rcases gauge_or_odd_closed_walk es rt path hp with h | ⟨e, _, h1, h2, h3⟩
  · exact ⟨_, h⟩
  · have := hev _ _ h1 h2
    rw [h3] at this
    exact absurd this (by decide)

theorem gauge_iff_even_closed (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step)
    (hp : RootPaths es rt path) : (∃ α, Gauge es α) ↔ EvenClosed es :=
  ⟨fun ⟨α, hg⟩ => even_of_gauge es α hg, gauge_of_even_closed es rt path hp⟩

theorem odd_closed_walk_no_gauge (es : List Edge) (a : Nat) (w : List Step)
    (hon : OnGraph es w) (hw : walkB a a w = true) (hodd : parity w = true) :
    ¬ ∃ α, Gauge es α := by
  intro ⟨α, hg⟩
  have := even_of_gauge es α hg a w hon hw
  rw [hodd] at this
  exact absurd this (by decide)

/-! ## Fixtures on small graphs -/

def selfLoop : List Edge := [{ u := 0, v := 0, c := true }]

theorem odd_self_loop_no_gauge : ¬ ∃ α, Gauge selfLoop α :=
  odd_closed_walk_no_gauge selfLoop 0 [{ e := { u := 0, v := 0, c := true }, fwd := true }]
    (by decide) (by decide) (by decide)

def triOdd : List Edge :=
  [{ u := 0, v := 1, c := true }, { u := 1, v := 2, c := true }, { u := 2, v := 0, c := true }]

theorem odd_triangle_no_gauge : ¬ ∃ α, Gauge triOdd α :=
  odd_closed_walk_no_gauge triOdd 0
    [{ e := { u := 0, v := 1, c := true }, fwd := true },
     { e := { u := 1, v := 2, c := true }, fwd := true },
     { e := { u := 2, v := 0, c := true }, fwd := true }]
    (by decide) (by decide) (by decide)

def triRunning : List Edge :=
  [{ u := 0, v := 1, c := true }, { u := 1, v := 2, c := true }, { u := 2, v := 0, c := false }]

theorem running_example_gauge :
    Gauge triRunning (fun v => v == 1) ∧ ¬ Gauge triRunning (fun _ => false) := by
  refine ⟨?_, ?_⟩
  · unfold Gauge triRunning
    decide
  · unfold Gauge triRunning
    decide

def twoLoops : List Edge :=
  [{ u := 0, v := 0, c := false }, { u := 1, v := 1, c := false }]

theorem disconnected_roots_fixture :
    RootPaths twoLoops (fun v => v) (fun _ => []) ∧ Gauge twoLoops (fun _ => false) := by
  refine ⟨?_, ?_⟩
  · unfold RootPaths twoLoops
    refine ⟨by decide, fun v hv => ⟨fun s hs => absurd hs (by simp), ?_⟩⟩
    obtain ⟨e, he, h⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases h with h | h <;> subst h <;> decide
  · unfold Gauge twoLoops
    decide

theorem loops_walk_stays : ∀ (w : List Step) (a b : Nat), OnGraph twoLoops w →
    walkB a b w = true → a = b := by
  intro w
  induction w with
  | nil => intro a b _ h; exact beq_iff_eq.1 h
  | cons s t ih =>
    intro a b hon h
    simp only [walkB, Bool.and_eq_true] at h
    have hs := hon s (List.mem_cons_self ..)
    have hsd : s.src = s.dst := by
      rcases s with ⟨e, f⟩
      simp [twoLoops] at hs
      rcases hs with rfl | rfl <;> cases f <;> rfl
    have := ih s.dst b (fun x hx => hon x (List.mem_cons_of_mem _ hx)) h.2
    rw [← this, ← hsd]
    exact (beq_iff_eq.1 h.1).symm

theorem single_root_never :
    ∀ (r : Nat) (path : Nat → List Step), ¬ RootPaths twoLoops (fun _ => r) path := by
  intro r path hp
  have h0 := hp.2 0 ⟨_, List.mem_cons_self .., Or.inl rfl⟩
  have h1 := hp.2 1 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inl rfl⟩
  have a := loops_walk_stays _ _ _ h0.1 h0.2
  have b := loops_walk_stays _ _ _ h1.1 h1.2
  simp only at a b
  omega

theorem sufficiency_needs_paths_fixture :
    ¬ Gauge [{ u := 0, v := 1, c := true }] (fun v => parity ((fun _ => []) v)) := by
  unfold Gauge
  decide

/-! ## n-cycle parity (WF9) -/

def xorAll : List Bool → Bool
  | [] => false
  | x :: t => x ^^ xorAll t

def pfx : List Bool → Nat → Bool
  | [], _ => false
  | _ :: _, 0 => false
  | x :: t, k + 1 => x ^^ pfx t k

theorem pfx_zero (l : List Bool) : pfx l 0 = false := by
  cases l <;> rfl

theorem pfx_succ : ∀ (l : List Bool) (i : Nat), i < l.length →
    pfx l (i + 1) = (pfx l i ^^ l.getD i false) := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x t ih =>
    intro i h
    cases i with
    | zero => simp only [pfx, pfx_zero, Bool.xor_false, Bool.false_xor, List.getD_cons_zero]
    | succ k =>
      have hk : k < t.length := by simp at h; omega
      have := ih k hk
      simp only [pfx, List.getD_cons_succ]
      rw [this]
      exact (Bool.xor_assoc _ _ _).symm

theorem pfx_length : ∀ l : List Bool, pfx l l.length = xorAll l := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih => simp [pfx, xorAll, ih]

theorem cycle_telescope (l : List Bool) (s : Nat → Bool)
    (hs : ∀ i, i < l.length → (s i ^^ s ((i + 1) % l.length)) = l.getD i false) :
    ∀ m, m ≤ l.length → pfx l m = (s 0 ^^ s (m % l.length)) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [pfx_zero, Nat.zero_mod]
    exact (Bool.xor_self _).symm
  | succ m ih =>
    intro hm
    have hlt : m < l.length := hm
    rw [pfx_succ l m hlt, ih (Nat.le_of_lt hlt), ← hs m hlt, Nat.mod_eq_of_lt hlt]
    exact bx1 _ _ _

theorem cycle_prefix_assignment (l : List Bool) (hx : xorAll l = false) :
    ∀ i, i < l.length → (pfx l i ^^ pfx l ((i + 1) % l.length)) = l.getD i false := by
  intro i hi
  have h1 := pfx_succ l i hi
  rcases Nat.lt_or_ge (i + 1) l.length with h2 | h2
  · rw [Nat.mod_eq_of_lt h2, h1]
    exact (by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) _ _
  · have h3 : i + 1 = l.length := by omega
    have h4 : pfx l (i + 1) = false := by rw [h3, pfx_length, hx]
    rw [h3, Nat.mod_self, pfx_zero]
    rw [h4] at h1
    exact (by decide : ∀ p q : Bool, false = (p ^^ q) → (p ^^ false) = q) _ _ h1

theorem cycle_parity_iff (l : List Bool) :
    (∃ s : Nat → Bool, ∀ i, i < l.length → (s i ^^ s ((i + 1) % l.length)) = l.getD i false)
      ↔ xorAll l = false := by
  constructor
  · intro ⟨s, hs⟩
    have h := cycle_telescope l s hs l.length (Nat.le_refl _)
    rw [pfx_length, Nat.mod_self] at h
    rw [h]
    exact Bool.xor_self _
  · intro hx
    exact ⟨pfx l, cycle_prefix_assignment l hx⟩

def cycleEdges (l : List Bool) : List Edge :=
  (List.range l.length).map (fun i => { u := i, v := (i + 1) % l.length, c := l.getD i false })

theorem gauge_cycleEdges_iff (l : List Bool) (s : Nat → Bool) :
    Gauge (cycleEdges l) s ↔
      ∀ i, i < l.length → (s i ^^ s ((i + 1) % l.length)) = l.getD i false := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact h i (List.mem_range.1 hi)

theorem cycle_gauge_iff_xor (l : List Bool) :
    (∃ s, Gauge (cycleEdges l) s) ↔ xorAll l = false := by
  rw [← cycle_parity_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨s, (gauge_cycleEdges_iff l s).1 h⟩,
    fun ⟨s, h⟩ => ⟨s, (gauge_cycleEdges_iff l s).2 h⟩⟩

theorem cycle_three_odd_no_assignment :
    ¬ ∃ s : Nat → Bool, ∀ i, i < 3 → (s i ^^ s ((i + 1) % 3)) = [true, true, true].getD i false := by
  intro h
  have := (cycle_parity_iff [true, true, true]).1 h
  revert this
  decide

theorem cycle_one_odd_no_assignment :
    ¬ ∃ s : Nat → Bool, ∀ i, i < 1 → (s i ^^ s ((i + 1) % 1)) = [true].getD i false := by
  intro h
  have := (cycle_parity_iff [true]).1 h
  revert this
  decide

theorem cycle_three_even_prefix :
    ∀ i, i < 3 → (pfx [true, true, false] i ^^ pfx [true, true, false] ((i + 1) % 3))
      = [true, true, false].getD i false :=
  cycle_prefix_assignment [true, true, false] (by decide)

/-! ## F2 triangle: minimum residual weight -/

def b2n (b : Bool) : Nat := if b then 1 else 0

def resWt (s0 s1 s2 : Bool) : Nat :=
  b2n (true ^^ (s0 ^^ s1)) + b2n (true ^^ (s1 ^^ s2)) + b2n (true ^^ (s2 ^^ s0))

def allSpins : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem tri_residual_ge_one : ∀ s0 s1 s2 : Bool, 1 ≤ resWt s0 s1 s2 := by decide

theorem tri_residual_attained : resWt false true false = 1 := by decide

theorem tri_residual_weight_one_or_three :
    ∀ s0 s1 s2 : Bool, resWt s0 s1 s2 = 1 ∨ resWt s0 s1 s2 = 3 := by decide

theorem tri_minimiser_count :
    (∀ s0 s1 s2 : Bool, (s0, s1, s2) ∈ allSpins) ∧
    (allSpins.filter (fun s => resWt s.1 s.2.1 s.2.2 == 1)).length = 6 := by
  exact ⟨by decide, by decide⟩

theorem tri_minimiser_not_unique :
    resWt false true false = 1 ∧ resWt true false true = 1 ∧
      ((false, true, false) : Bool × Bool × Bool) ≠ (true, false, true) := by decide

/-! ## Two-site TFI table, scaled by 2 -/

def tfiOff : List (Nat × Nat) := [(0, 1), (0, 2), (1, 3), (2, 3)]

def tfiH (i j : Nat) : Int :=
  if i == j then [(-2 : Int), 2, 2, -2].getD i 0
  else if tfiOff.contains (i, j) || tfiOff.contains (j, i) then -1 else 0

def tfiEdges : List Edge :=
  tfiOff.map (fun p => { u := p.1, v := p.2, c := decide (0 < tfiH p.1 p.2) })

theorem tfi_table_symmetric :
    ∀ i : Fin 4, ∀ j : Fin 4, tfiH i j = tfiH j i := by decide

theorem tfi_offdiag_nonpositive :
    ∀ i : Fin 4, ∀ j : Fin 4, i ≠ j → tfiH i j ≤ 0 := by decide

theorem tfi_labels_false : ∀ e ∈ tfiEdges, e.c = false := by decide

theorem tfi_identity_gauge : Gauge tfiEdges (fun _ => false) := by
  unfold Gauge
  decide

end WitnessedDifference.SignedGraphBalance
