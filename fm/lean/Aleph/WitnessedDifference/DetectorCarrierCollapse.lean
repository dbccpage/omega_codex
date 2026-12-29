import WitnessedDifference.GuardedChainTransport
import WitnessedDifference.GenesisIncidence

/-!
# Detector carrier collapse: forests, in-stars, triangles, the digon and holonomy-sum basis dependence

Source: PFP (`proposal_fidelity_protocol_pfp`) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths and declarations read:
* `pfp/documentation/detector_adequacy/prereg_da_001.md`, Section 3 (the detector table: `D0_E0_tree`
  "every cochain on a forest is a coboundary", `D1_E0b_citation_graph` "defects on two edges
  into one step cancel around a cycle", `D2_E1_disjoint_triangles`) and Section 4.4 (predictions);
* `pfp/documentation/detector_adequacy/results/stage_a_2026-10-15/README.md` and
  `stage_a_summary.json` (Stage A counts);
* `pfp/use_cases/detector_adequacy/detectors.py` (`extract_e0_tree`, `extract_e0b_citation_graph`,
  `extract_e1_disjoint_triangles`, `relation_defects`);
* `workflows/wf21_structural_prompt_rewriting/pilots/acset_cochain_rewriting/checker.py`
  (`check_gradient`) and `tests/test_acset_cochain_rewriting.py`
  (`test_parallel_cancellation_does_not_establish_exactness`, `test_self_loop_requires_zero_weight`);
* `pfp/domain/solvers/simplicial_cochain.py` (module docstring, `find_spanning_tree`,
  `find_fundamental_cycles`, `evaluate_cycle_holonomy`, `cycle_holonomy_sum`,
  `compute_vertex_potentials`) and `pfp/domain/solvers/cochain_gradient_hook.py`
  (`run_simplicial_retraction_loop`).
This module is a Lean 4.33 core-only reconstruction of the statements, not a copy.

Layer: structural obstruction (which carriers can and cannot certify a nonzero defect) with
formal distinctions (exactness against a zero residual sum, against a holonomy sum over one basis).
No detector rate is explained: the Stage A false greens of `D1` on M3, H1 and H6 come from skipped,
drifted and leniently paired relations, and nothing here is a statement about them.

Carrier. A weighted edge list `List WEdge` (`src tgt : Nat`, weight `w : Int`); repeated and
parallel edges and loops are allowed, so it is a finite directed multigraph with a 1-cochain.
`Exact ws` means some potential `p : Nat → Int` has `e.w = p e.tgt - p e.src` on every listed edge.
`shape ws` forgets the weights. Integer weights and potentials only; rational data is covered only
where a common denominator is cleared explicitly (`k4_phi1_lower`); no real-valued version is claimed.

Theorems.
* Forest collapse. `Peel s`: every edge, read from the end of the list, has two distinct ends and
  at least one end new to the edges after it (a leaf-peeling order of a forest, any orientation).
  `pot ws` is the prefix-sum potential that integrates along that order. `peel_exact`,
  `forest_exact`: `Peel (shape ws)` gives `Exact ws` for every weighting. `e0Tree` is the `E0`
  extractor (one edge per step, from its first citation, carrying the step's defect when it was
  evaluated); `e0_tree_exact`: when every first citation points to an earlier step (only the
  head citation is read, so only it is constrained), the extracted cochain
  is exact for every defect assignment.
* In-star at a sink. `inStar es v d` puts `d` on every edge into `v` and `0` elsewhere;
  `in_star_sink_exact`: if no edge leaves `v`, it equals the coboundary of `d · δ_v`.
* Triangles. On the cyclic triangle `0→1→2→0` (`cyc`): exact iff the three weights sum to zero
  (`cyc_exact_iff`), so `(d, -d, 0)` is exact for every `d` and is the coboundary of `d · δ_1`
  (`cyc_cancel_exact`) while one nonzero edge is not (`cyc_single_not_exact`). On the edge basis
  `(01, 02, 12)` of `GenesisIncidence` (`gtri`): exact iff the cochain vanishes on the kernel of
  `GenesisIncidence.d1` (`gtri_exact_iff_kernel`), iff `x - y + z = 0` (`gtri_exact_iff`); there the
  same literal `(d, -d, 0)` is not exact for `d ≠ 0` (`gtri_cancel_literal_not_exact`). The `E1`
  triangle `(0, 0, d)` is exact iff `d = 0` (`e1_triangle_exact_iff`), and a list of such triangles
  is exact iff every defect is zero (`e1_exact_iff_all_zero`). `e1Tri` labels the triangles with
  disjoint vertices `3k, 3k+1, 3k+2`, and only that labelling is stated; the proof does not use the
  disjointness, but no shared-vertex version is carried.
* Digon. `digon_not_exact`, `digon_sum_zero`: two parallel edges `0→1` with `+1, -1` sum to zero and
  are not exact; `single_edge_exact`: one edge with `1` is exact with nonzero sum
  (`zero_sum_neither_necessary_nor_sufficient`). The same digon as a `GuardedChainTransport`
  `ChainWindow` with parallel boundary columns: `digon_window_not_exact` is an instance of
  `Cochain.nonzero_pairing_not_exact` on the cycle `(1, -1)` with pairing `2`.
* Holonomy sums. For a tree list `T` and chords `C`, `hol T c` is the chord weight minus the tree
  potential difference and `holSum T C` the sum of absolute holonomies. `tree_potential_l1`: under
  `Peel`, the L1 residual of `T ++ C` at the tree potential equals `holSum T C`. `gauge_constant`:
  under `ConnPeel`, every potential fitting the tree differs from `pot T` by one constant on the
  tree's vertices. `holSum_zero_iff`:
  under `ConnPeel` (connected peeling order) and chord ends on the tree, `holSum T C = 0` iff
  `T ++ C` is exact. On K4 (vertices 1 to 4) with the unit cochain on edge 12: star at 3 gives 1,
  path 3-1-2-4 gives 3, star at 1 gives 2, path 1-2-3-4 gives 2 (`k4_holonomy_sums`, with
  `k4_bases_connected`), the cochain is not exact
  (`k4_unit_not_exact` on `k4Unit`, from `k4_star3_not_exact` through `holSum_zero_iff`),
  and the L1 distance to coboundaries is 1 on every one of the four orderings of the same six edges
  (`k4_phi1_lower`, `k4_phi1_attained`, `k4_reorder`, `k4_phi1_basis_free`): the quantity defined
  without a basis does not move while the basis-dependent sum takes three values. The legacy
  retraction loop (`run_simplicial_retraction_loop`) reports descent in this holonomy sum while its
  docstring speaks of Phi_1; by `tree_potential_l1` the sum is the residual at one admissible
  potential, hence an upper bound on the minimum residual.

Minimum. `k4_phi1_lower` / `k4_phi1_basis_free`: TASK: write the unit cochain on edge 12 of K4 as a
coboundary plus a residual; COMPARISON CLASS: every rational potential `q / N` with `q : Nat → Int`
and `N > 0` (denominators cleared; the inequality is stated for every integer `N`, and for `N ≤ 0`
it carries no rational reading); COST MEASURE: the unweighted L1 norm of the residual, scaled by
`N`. The minimum `1` is attained at the zero potential. The lower bound is the triangle `1 2 3`:
its three residuals sum, with signs, to `N`. `tree_potential_l1` places every holonomy sum
in the same comparison class (the tree potential), so it bounds that minimum from above.

Countermodels for the hypotheses. `peel_needs_no_loop` (a loop of weight 1), `peel_needs_fresh_end`
(the digon), `e0_tree_needs_earlier_citations` (two steps citing each other), `in_star_needs_sink`
(the in-star at vertex 1 of the cyclic triangle is the single-edge defect), `holSum_iff_needs_connected`
(a two-component tree under an exact path cochain), `holSum_iff_needs_chord_on_tree` (a chord to a
vertex off the tree).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: vertices `Nat`, weights and potentials `Int`, edges `WEdge` records in a list;
  edge identity is list position, so parallel edges are distinct entries.
* Supplied data: the citation function and the `Option Int` defects of `e0Tree`; the tree/chord
  split and the list order of each K4 basis (the legacy picks them by BFS).
* `DecidableEq` on `Nat`, `Int` and the derived one on `WEdge` (fixtures only).

Differences from the legacy. The legacy states forest collapse as a design rationale and runs the
exact rational terminalizer of paper 033 on extracted carriers; here forest exactness is a theorem on
an integer cochain with an explicit potential, the forest is a leaf-peeling order rather than a
graph property (the converse, that every forest has such an order, is not carried), and the `E0`
extractor is restated on steps `0..n-1` with first citations to earlier steps (the condition the
verifier names, narrowed to the cited head; the legacy sorts string ids). The in-star statement is sink-only; the general sum of in-stars
is not exact and no general cancellation reason for `D1` greens is claimed. Exactness here is "some
potential fits"; the legacy `check_gradient` checks one supplied potential, so its refusal of the
digon is weaker than `digon_not_exact`. The legacy self-loop check is already on main
(`RootGaugeNormalization.normal_preserves_loops`) and is not carried; edge reversal is not carried
(the verifier note narrows the multigraph part to the digon, and the legacy judge refuses a
reversed edge on topology grounds, `test_orientation_change_is_refused`). The forest slice of
`NaturalSectionHolonomy` (`Forest`, `section_iff_generators`) treats a forest as walk data over
observer sections with no integer cochain; cited, not imported.
On K4 the instance follows the verifier's correction (star at 3 against path 3-1-2-4); the original
"star 1 / path 3" pairing at star 1 gives 2 and 2. Forest exactness is not on main: DER-192
(`forestRP`, `rootPaths_exist`) builds root paths for Z/2 signings, DER-47 and DER-64 normalise
complete tables by a root star; neither gives integer exactness on an arbitrary forest, and both are
cited, not imported. `RationalPhaseBoundary.path_coboundary_telescopes` is the two-step path case and
`LocalGlobalObstruction.oq02_vortex_not_in_im_d0` a single triangle defect; cited, not imported.
-/

namespace WitnessedDifference.DetectorCarrierCollapse

open WitnessedDifference.GuardedChainTransport

/-! ## Carrier -/

structure WEdge where
  src : Nat
  tgt : Nat
  w : Int
deriving DecidableEq, Repr

def Exact (ws : List WEdge) : Prop :=
  ∃ p : Nat → Int, ∀ e ∈ ws, e.w = p e.tgt - p e.src

def shape : List WEdge → List (Nat × Nat)
  | [] => []
  | e :: t => (e.src, e.tgt) :: shape t

def Occurs (v : Nat) : List (Nat × Nat) → Prop
  | [] => False
  | e :: t => v = e.1 ∨ v = e.2 ∨ Occurs v t

def occB (v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | e :: t => (v == e.1 || v == e.2) || occB v t

theorem occB_iff (v : Nat) : ∀ s, occB v s = true ↔ Occurs v s := by
  intro s
  induction s with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => h.elim⟩
  | cons e t ih =>
    simp only [occB, Occurs, Bool.or_eq_true, beq_iff_eq, ih]
    exact ⟨fun h => h.elim (fun h' => h'.elim Or.inl (fun x => Or.inr (Or.inl x)))
        (fun x => Or.inr (Or.inr x)),
      fun h => h.elim (fun x => Or.inl (Or.inl x))
        (fun h' => h'.elim (fun x => Or.inl (Or.inr x)) Or.inr)⟩

theorem mem_occurs {f : WEdge} : ∀ {t : List WEdge}, f ∈ t →
    Occurs f.src (shape t) ∧ Occurs f.tgt (shape t)
  | [], h => absurd h (List.not_mem_nil)
  | g :: t, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · have ih := mem_occurs h'
      exact ⟨Or.inr (Or.inr ih.1), Or.inr (Or.inr ih.2)⟩

/-! ## Forest collapse -/

/-- Leaf-peeling order: every edge has two distinct ends, one of them new to the rest. -/
def Peel : List (Nat × Nat) → Prop
  | [] => True
  | e :: t => e.1 ≠ e.2 ∧ (¬ Occurs e.2 t ∨ ¬ Occurs e.1 t) ∧ Peel t

/-- Prefix-sum potential along the peeling order. -/
def pot : List WEdge → Nat → Int
  | [], _ => 0
  | e :: t, v =>
    if occB e.tgt (shape t) = true then (if v = e.src then pot t e.tgt - e.w else pot t v)
    else (if v = e.tgt then pot t e.src + e.w else pot t v)

theorem pot_cons (e : WEdge) (t : List WEdge) (v : Nat) :
    pot (e :: t) v =
      if occB e.tgt (shape t) = true then (if v = e.src then pot t e.tgt - e.w else pot t v)
      else (if v = e.tgt then pot t e.src + e.w else pot t v) := rfl

theorem pot_old (e : WEdge) (t : List WEdge)
    (hstep : ¬ Occurs e.tgt (shape t) ∨ ¬ Occurs e.src (shape t))
    {x : Nat} (hx : Occurs x (shape t)) : pot (e :: t) x = pot t x := by
  rw [pot_cons]
  by_cases ho : occB e.tgt (shape t) = true
  · rw [if_pos ho]
    have hs : ¬ Occurs e.src (shape t) :=
      hstep.elim (fun h => absurd ((occB_iff _ _).1 ho) h) id
    have hne : x ≠ e.src := fun h => hs (h ▸ hx)
    rw [if_neg hne]
  · rw [if_neg ho]
    have ht : ¬ Occurs e.tgt (shape t) := fun h => ho ((occB_iff _ _).2 h)
    have hne : x ≠ e.tgt := fun h => ht (h ▸ hx)
    rw [if_neg hne]

theorem pot_head (e : WEdge) (t : List WEdge) (hne : e.src ≠ e.tgt) :
    e.w = pot (e :: t) e.tgt - pot (e :: t) e.src := by
  rw [pot_cons, pot_cons]
  by_cases ho : occB e.tgt (shape t) = true
  · rw [if_pos ho, if_pos ho, if_pos rfl, if_neg (fun h => hne h.symm)]
    omega
  · rw [if_neg ho, if_neg ho, if_pos rfl, if_neg hne]
    omega

theorem peel_exact : ∀ ws : List WEdge, Peel (shape ws) →
    ∀ e ∈ ws, e.w = pot ws e.tgt - pot ws e.src
  | [], _, e, he => absurd he (List.not_mem_nil)
  | g :: t, h, e, he => by
    obtain ⟨hne, hstep, hrest⟩ := h
    rcases List.mem_cons.1 he with rfl | he'
    · exact pot_head e t hne
    · have ho := mem_occurs he'
      rw [pot_old g t hstep ho.1, pot_old g t hstep ho.2]
      exact peel_exact t hrest e he'

/-- Forest collapse: on a peeling order every weighting is exact. -/
theorem forest_exact (ws : List WEdge) (h : Peel (shape ws)) : Exact ws :=
  ⟨pot ws, peel_exact ws h⟩

theorem peel_needs_no_loop :
    (¬ Occurs 0 (shape []) ∧ Peel (shape [])) ∧ ¬ Exact [⟨0, 0, 1⟩] := by
  refine ⟨⟨fun h => h, trivial⟩, ?_⟩
  rintro ⟨p, hp⟩
  have h := hp ⟨0, 0, 1⟩ (List.mem_cons_self ..)
  simp only [Int.sub_self] at h
  exact absurd h (by decide)

def digon : List WEdge := [⟨0, 1, 1⟩, ⟨0, 1, -1⟩]

theorem digon_not_exact : ¬ Exact digon := by
  rintro ⟨p, hp⟩
  have h1 := hp ⟨0, 1, 1⟩ (by decide)
  have h2 := hp ⟨0, 1, -1⟩ (by decide)
  simp only at h1 h2
  omega

theorem peel_needs_fresh_end :
    (∀ e ∈ shape digon, e.1 ≠ e.2) ∧ ¬ Exact digon := by
  refine ⟨?_, digon_not_exact⟩
  intro e he
  simp only [digon, shape, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

/-! ## The E0 extractor -/

def e0Edge : List Nat → Option Int → Nat → Option WEdge
  | c :: _, some x, k => some ⟨c, k, x⟩
  | _, _, _ => none

theorem e0Edge_spec {cs : List Nat} {d : Option Int} {k : Nat} {e : WEdge}
    (h : e0Edge cs d k = some e) : e.tgt = k ∧ ∃ rest, cs = e.src :: rest := by
  cases cs with
  | nil => simp [e0Edge] at h
  | cons c cs =>
    cases d with
    | none => simp [e0Edge] at h
    | some x =>
      have h' : (⟨c, k, x⟩ : WEdge) = e := Option.some.inj h
      subst h'
      exact ⟨rfl, cs, rfl⟩

/-- One edge per step `k`, from its first citation, carrying its defect when it was evaluated. -/
def e0Tree (cites : Nat → List Nat) (defect : Nat → Option Int) : Nat → List WEdge
  | 0 => []
  | k + 1 =>
    match e0Edge (cites k) (defect k) k with
    | some e => e :: e0Tree cites defect k
    | none => e0Tree cites defect k

theorem e0_tree_inv (cites : Nat → List Nat) (defect : Nat → Option Int) (n : Nat)
    (hc : ∀ k, k < n → ∀ c rest, cites k = c :: rest → c < k) :
    ∀ k, k ≤ n → Peel (shape (e0Tree cites defect k)) ∧
      ∀ v, Occurs v (shape (e0Tree cites defect k)) → v < k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨trivial, fun _ h => h.elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨hp, hv⟩ := ih (Nat.le_of_succ_le hk)
    cases he : e0Edge (cites k) (defect k) k with
    | none =>
      simp only [e0Tree, he]
      exact ⟨hp, fun v h => Nat.lt_succ_of_lt (hv v h)⟩
    | some e =>
      simp only [e0Tree, he]
      obtain ⟨ht, hs⟩ := e0Edge_spec he
      obtain ⟨rest, hrest⟩ := hs
      have hlt : e.src < k := hc k (Nat.lt_of_succ_le hk) e.src rest hrest
      refine ⟨⟨?_, Or.inl ?_, hp⟩, ?_⟩
      · show e.src ≠ e.tgt
        rw [ht]; exact Nat.ne_of_lt hlt
      · show ¬ Occurs e.tgt (shape (e0Tree cites defect k))
        rw [ht]; exact fun h => Nat.lt_irrefl k (hv k h)
      · intro v h
        rcases h with h | h | h
        · rw [h]; exact Nat.lt_succ_of_lt hlt
        · rw [h, ht]; exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hv v h)

/-- `E0` collapse: with first citations to earlier steps the extracted cochain is exact for every
defect assignment, so the terminalizer can only return `Exact`. -/
theorem e0_tree_exact (cites : Nat → List Nat) (defect : Nat → Option Int) (n : Nat)
    (hc : ∀ k, k < n → ∀ c rest, cites k = c :: rest → c < k) : Exact (e0Tree cites defect n) :=
  forest_exact _ (e0_tree_inv cites defect n hc n (Nat.le_refl n)).1

def mutualCites (k : Nat) : List Nat := if k = 0 then [1] else [0]

theorem e0_tree_needs_earlier_citations :
    e0Tree mutualCites (fun _ => some 1) 2 = [⟨0, 1, 1⟩, ⟨1, 0, 1⟩] ∧
      ¬ Exact (e0Tree mutualCites (fun _ => some 1) 2) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, hp⟩
  have h1 := hp ⟨0, 1, 1⟩ (by decide)
  have h2 := hp ⟨1, 0, 1⟩ (by decide)
  simp only at h1 h2
  omega

/-! ## In-star at a sink -/

def inStar (es : List (Nat × Nat)) (v : Nat) (d : Int) : List WEdge :=
  es.map (fun e => ⟨e.1, e.2, if e.2 = v then d else 0⟩)

def delta (v : Nat) (d : Int) (x : Nat) : Int := if x = v then d else 0

/-- If no edge leaves `v`, the in-star cochain is the coboundary of `d · δ_v`. -/
theorem in_star_sink_exact (es : List (Nat × Nat)) (v : Nat) (d : Int)
    (hsink : ∀ e ∈ es, e.1 ≠ v) :
    ∀ e ∈ inStar es v d, e.w = delta v d e.tgt - delta v d e.src := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  show (if a.2 = v then d else 0) = delta v d a.2 - delta v d a.1
  unfold delta
  rw [if_neg (hsink a ha), Int.sub_zero]

def tri : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]

theorem in_star_needs_sink :
    inStar tri 1 1 = [⟨0, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩] ∧ (1, 2) ∈ tri ∧
      ¬ Exact (inStar tri 1 1) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨p, hp⟩
  have h1 := hp ⟨0, 1, 1⟩ (by decide)
  have h2 := hp ⟨1, 2, 0⟩ (by decide)
  have h3 := hp ⟨2, 0, 0⟩ (by decide)
  simp only at h1 h2 h3
  omega

/-! ## Triangles -/

def cyc (a b c : Int) : List WEdge := [⟨0, 1, a⟩, ⟨1, 2, b⟩, ⟨2, 0, c⟩]

theorem cyc_exact_iff (a b c : Int) : Exact (cyc a b c) ↔ a + b + c = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h1 := hp ⟨0, 1, a⟩ (List.mem_cons_self ..)
    have h2 := hp ⟨1, 2, b⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hp ⟨2, 0, c⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only at h1 h2 h3
    omega
  · intro h
    refine ⟨fun x => if x = 1 then a else if x = 2 then a + b else 0, ?_⟩
    intro e he
    simp only [cyc, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show a = a - 0; omega
    · show b = (a + b) - a; omega
    · show c = 0 - (a + b); omega

/-- `(d, -d, 0)` on the cyclic triangle is the coboundary of `d · δ_1`. -/
theorem cyc_cancel_exact (d : Int) :
    ∀ e ∈ cyc d (-d) 0, e.w = delta 1 d e.tgt - delta 1 d e.src := by
  intro e he
  simp only [cyc, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · show d = d - 0; omega
  · show -d = 0 - d; omega
  · show (0 : Int) = 0 - 0; rfl

theorem cyc_single_not_exact (d : Int) (hd : d ≠ 0) : ¬ Exact (cyc d 0 0) := by
  rw [cyc_exact_iff]
  omega

/-- The triangle on the `GenesisIncidence` edge basis `(01, 02, 12)`. -/
def gtri (x y z : Int) : List WEdge := [⟨0, 1, x⟩, ⟨0, 2, y⟩, ⟨1, 2, z⟩]

theorem gtri_exact_iff (x y z : Int) : Exact (gtri x y z) ↔ x - y + z = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h1 := hp ⟨0, 1, x⟩ (List.mem_cons_self ..)
    have h2 := hp ⟨0, 2, y⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hp ⟨1, 2, z⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only at h1 h2 h3
    omega
  · intro h
    refine ⟨fun v => if v = 1 then x else if v = 2 then y else 0, ?_⟩
    intro e he
    simp only [gtri, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show x = x - 0; omega
    · show y = y - 0; omega
    · show z = y - x; omega

/-- Exactness on the triangle is vanishing on the kernel of `GenesisIncidence.d1`. -/
theorem gtri_exact_iff_kernel (x y z : Int) :
    Exact (gtri x y z) ↔ ∀ a b c : Int, GenesisIncidence.d1 a b c = GenesisIncidence.zero →
      a * x + b * y + c * z = 0 := by
  rw [gtri_exact_iff]
  constructor
  · intro h a b c hk
    obtain ⟨t, rfl, rfl, rfl⟩ := (GenesisIncidence.d1_kernel_is_cycle a b c).1 hk
    rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub, ← Int.mul_add, h, Int.mul_zero]
  · intro h
    have hk := h 1 (-1) 1 ((GenesisIncidence.d1_kernel_is_cycle 1 (-1) 1).2 ⟨1, rfl, rfl, rfl⟩)
    rw [Int.one_mul, Int.neg_mul, Int.one_mul, Int.one_mul] at hk
    omega

theorem gtri_cancel_literal_not_exact (d : Int) (hd : d ≠ 0) : ¬ Exact (gtri d (-d) 0) := by
  rw [gtri_exact_iff]
  omega

/-- The `E1` triangle of one relation: two zero edges from its source, the defect on the third. -/
theorem e1_triangle_exact_iff (d : Int) : Exact (gtri 0 0 d) ↔ d = 0 := by
  rw [gtri_exact_iff]
  exact ⟨fun h => by omega, fun h => by omega⟩

def e1Tri : List Int → Nat → List WEdge
  | [], _ => []
  | d :: ds, k => ⟨3 * k, 3 * k + 1, 0⟩ :: ⟨3 * k, 3 * k + 2, 0⟩ :: ⟨3 * k + 1, 3 * k + 2, d⟩ ::
      e1Tri ds (k + 1)

theorem e1_defects_zero (p : Nat → Int) : ∀ (ds : List Int) (k : Nat),
    (∀ e ∈ e1Tri ds k, e.w = p e.tgt - p e.src) → ∀ d ∈ ds, d = 0
  | [], _, _, d, hd => absurd hd (List.not_mem_nil)
  | d :: ds, k, hp, d', hd => by
    have h1 := hp ⟨3 * k, 3 * k + 1, 0⟩ (List.mem_cons_self ..)
    have h2 := hp ⟨3 * k, 3 * k + 2, 0⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hp ⟨3 * k + 1, 3 * k + 2, d⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only at h1 h2 h3
    rcases List.mem_cons.1 hd with rfl | hd'
    · omega
    · exact e1_defects_zero p ds (k + 1)
        (fun e he => hp e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ he)))) d' hd'

theorem e1_weights_zero : ∀ (ds : List Int) (k : Nat), (∀ d ∈ ds, d = 0) →
    ∀ e ∈ e1Tri ds k, e.w = 0
  | [], _, _, e, he => absurd he (List.not_mem_nil)
  | d :: ds, k, hz, e, he => by
    simp only [e1Tri, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he'
    · rfl
    · rfl
    · exact hz d (List.mem_cons_self ..)
    · exact e1_weights_zero ds (k + 1) (fun d' hd' => hz d' (List.mem_cons_of_mem _ hd')) e he'

/-- A list of `E1` triangles is exact iff every defect is zero: nothing cancels. -/
theorem e1_exact_iff_all_zero (ds : List Int) (k : Nat) :
    Exact (e1Tri ds k) ↔ ∀ d ∈ ds, d = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    exact e1_defects_zero p ds k hp
  · intro hz
    refine ⟨fun _ => 0, fun e he => ?_⟩
    rw [e1_weights_zero ds k hz e he]
    rfl

/-! ## Zero sum against exactness -/

def weightSum : List WEdge → Int
  | [] => 0
  | e :: t => e.w + weightSum t

theorem digon_sum_zero : weightSum digon = 0 := by decide

theorem single_edge_exact : Exact [⟨0, 1, 1⟩] ∧ weightSum [⟨0, 1, 1⟩] = 1 := by
  refine ⟨⟨fun v => if v = 1 then 1 else 0, fun e he => ?_⟩, by decide⟩
  rcases List.mem_cons.1 he with rfl | h
  · rfl
  · exact absurd h (List.not_mem_nil)

theorem zero_sum_neither_necessary_nor_sufficient :
    (weightSum digon = 0 ∧ ¬ Exact digon) ∧
      (Exact [⟨0, 1, 1⟩] ∧ weightSum [⟨0, 1, 1⟩] ≠ 0) :=
  ⟨⟨digon_sum_zero, digon_not_exact⟩,
    ⟨single_edge_exact.1, by rw [single_edge_exact.2]; decide⟩⟩

/-! ## The digon as a chain window with parallel boundary columns -/

def digonDown : LinearMap 2 2 where
  apply := fun z j => if j.val = 0 then -(z 0 + z 1) else z 0 + z 1
  map_add := by
    intro x y
    funext j
    simp only [addVec]
    split <;> omega
  map_scale := by
    intro a x
    funext j
    simp only [scaleVec]
    split
    · rw [← Int.mul_add, Int.mul_neg]
    · rw [← Int.mul_add]

def digonWindow : ChainWindow where
  upperRank := 0
  middleRank := 2
  lowerRank := 2
  up := LinearMap.zero 0 2
  down := digonDown
  consecutive_zero := fun _ => digonDown.map_zero

def digonCochain : Cochain 2 where
  apply := fun z => z 0 - z 1
  map_add := by
    intro x y
    simp only [addVec]
    omega
  map_scale := by
    intro a x
    simp only [scaleVec]
    exact (Int.mul_sub a (x 0) (x 1)).symm

def digonCycle : IVec 2 := fun j => if j.val = 0 then 1 else -1

theorem digon_cycle_is_cycle : digonWindow.IsCycle digonCycle := by
  funext j
  revert j
  decide

theorem digon_pairing : digonCochain.apply digonCycle = 2 := by decide

theorem digon_window_values_sum_zero :
    digonCochain.apply (basisVec 0) + digonCochain.apply (basisVec 1) = 0 := by decide

theorem digon_window_not_exact : ¬ digonCochain.Exact digonWindow :=
  Cochain.nonzero_pairing_not_exact digonWindow digon_cycle_is_cycle
    (by rw [digon_pairing]; decide)

/-! ## Holonomy sums over a fundamental cycle basis -/

def iabs (x : Int) : Int := if x < 0 then -x else x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_ge (x : Int) : x ≤ iabs x ∧ -x ≤ iabs x := by
  unfold iabs
  split
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem iabs_eq_zero (x : Int) : iabs x = 0 ↔ x = 0 := by
  unfold iabs
  split
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · exact ⟨id, id⟩

/-- Holonomy of a chord around its fundamental cycle in the tree `T`. -/
def hol (T : List WEdge) (c : WEdge) : Int := c.w - (pot T c.tgt - pot T c.src)

def holSum (T : List WEdge) : List WEdge → Int
  | [] => 0
  | c :: C => iabs (hol T c) + holSum T C

/-- L1 residual at the potential `q` with every weight scaled by `N` (rational potentials `q / N`). -/
def l1Scaled (N : Int) : List WEdge → (Nat → Int) → Int
  | [], _ => 0
  | e :: t, q => iabs (N * e.w - (q e.tgt - q e.src)) + l1Scaled N t q

theorem l1Scaled_append (N : Int) (q : Nat → Int) :
    ∀ a b : List WEdge, l1Scaled N (a ++ b) q = l1Scaled N a q + l1Scaled N b q
  | [], b => by simp only [List.nil_append, l1Scaled]; omega
  | e :: a, b => by
    simp only [List.cons_append, l1Scaled]
    rw [l1Scaled_append N q a b]
    omega

theorem l1_zero_of_exact (q : Nat → Int) :
    ∀ ws : List WEdge, (∀ e ∈ ws, e.w = q e.tgt - q e.src) → l1Scaled 1 ws q = 0
  | [], _ => rfl
  | e :: t, h => by
    simp only [l1Scaled]
    rw [l1_zero_of_exact q t (fun f hf => h f (List.mem_cons_of_mem _ hf)), Int.one_mul,
      h e (List.mem_cons_self ..), Int.sub_self]
    rfl

theorem l1_chords (T : List WEdge) :
    ∀ C : List WEdge, l1Scaled 1 C (pot T) = holSum T C
  | [] => rfl
  | c :: C => by
    simp only [l1Scaled, holSum, Int.one_mul]
    rw [l1_chords T C]
    rfl

/-- The holonomy sum of a basis is the L1 residual at that basis's tree potential. -/
theorem tree_potential_l1 (T C : List WEdge) (hT : Peel (shape T)) :
    l1Scaled 1 (T ++ C) (pot T) = holSum T C := by
  rw [l1Scaled_append, l1_zero_of_exact (pot T) T (peel_exact T hT), l1_chords, Int.zero_add]

theorem holSum_zero_iff_each (T : List WEdge) :
    ∀ C : List WEdge, holSum T C = 0 ↔ ∀ c ∈ C, hol T c = 0
  | [] => ⟨fun _ c hc => absurd hc (List.not_mem_nil), fun _ => rfl⟩
  | c :: C => by
    simp only [holSum]
    have h1 := iabs_nonneg (hol T c)
    have h2 : 0 ≤ holSum T C := by
      have := l1_chords T C
      rw [← this]
      exact l1_nonneg C
    constructor
    · intro h c' hc'
      have hc0 : iabs (hol T c) = 0 := by omega
      have hC0 : holSum T C = 0 := by omega
      rcases List.mem_cons.1 hc' with rfl | hc''
      · exact (iabs_eq_zero _).1 hc0
      · exact ((holSum_zero_iff_each T C).1 hC0) c' hc''
    · intro h
      rw [(iabs_eq_zero _).2 (h c (List.mem_cons_self ..)),
        (holSum_zero_iff_each T C).2 (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
      rfl
where
  l1_nonneg : ∀ C : List WEdge, 0 ≤ l1Scaled 1 C (pot T)
    | [] => Int.le_refl 0
    | e :: C => by
      simp only [l1Scaled]
      have := iabs_nonneg (1 * e.w - (pot T e.tgt - pot T e.src))
      have := l1_nonneg C
      omega

/-- Connected peeling order: after the last edge, every edge has exactly one end already seen. -/
def ConnPeel : List (Nat × Nat) → Prop
  | [] => True
  | e :: t => e.1 ≠ e.2 ∧
      (t = [] ∨ (Occurs e.1 t ∧ ¬ Occurs e.2 t) ∨ (Occurs e.2 t ∧ ¬ Occurs e.1 t)) ∧ ConnPeel t

theorem not_occurs_nil (v : Nat) : ¬ Occurs v [] := fun h => h

theorem connPeel_peel : ∀ s, ConnPeel s → Peel s
  | [], _ => trivial
  | e :: t, ⟨hne, hc, hr⟩ => by
    refine ⟨hne, ?_, connPeel_peel t hr⟩
    rcases hc with rfl | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (not_occurs_nil _)
    · exact Or.inl h
    · exact Or.inr h

/-- On a connected peeling order, any potential fitting the tree differs from `pot` by a constant. -/
theorem gauge_constant (p : Nat → Int) : ∀ T : List WEdge, ConnPeel (shape T) →
    (∀ e ∈ T, e.w = p e.tgt - p e.src) →
    ∃ k : Int, ∀ x, Occurs x (shape T) → p x - pot T x = k
  | [], _, _ => ⟨0, fun _ h => h.elim⟩
  | e :: t, h, hp => by
    have hstep : ¬ Occurs e.tgt (shape t) ∨ ¬ Occurs e.src (shape t) :=
      (connPeel_peel (shape (e :: t)) h).2.1
    obtain ⟨hne, hc, hr⟩ := h
    have he1 := hp e (List.mem_cons_self ..)
    have he2 := pot_head e t hne
    have hedge : p e.src - pot (e :: t) e.src = p e.tgt - pot (e :: t) e.tgt := by omega
    rcases hc with hnil | ⟨hs, _⟩ | ⟨ht, _⟩
    · refine ⟨p e.src - pot (e :: t) e.src, fun x hx => ?_⟩
      have hx' : x = e.src ∨ x = e.tgt ∨ Occurs x (shape t) := hx
      rw [hnil] at hx'
      rcases hx' with rfl | rfl | hx
      · rfl
      · exact hedge.symm
      · exact hx.elim
    · obtain ⟨k, hk⟩ := gauge_constant p t hr
        (fun f hf => hp f (List.mem_cons_of_mem _ hf))
      have hold : ∀ x, Occurs x (shape t) → p x - pot (e :: t) x = k := fun x hx => by
        rw [pot_old e t hstep hx]; exact hk x hx
      refine ⟨k, fun x hx => ?_⟩
      have hx' : x = e.src ∨ x = e.tgt ∨ Occurs x (shape t) := hx
      rcases hx' with rfl | rfl | hx
      · exact hold _ hs
      · rw [← hedge]; exact hold _ hs
      · exact hold x hx
    · obtain ⟨k, hk⟩ := gauge_constant p t hr
        (fun f hf => hp f (List.mem_cons_of_mem _ hf))
      have hold : ∀ x, Occurs x (shape t) → p x - pot (e :: t) x = k := fun x hx => by
        rw [pot_old e t hstep hx]; exact hk x hx
      refine ⟨k, fun x hx => ?_⟩
      have hx' : x = e.src ∨ x = e.tgt ∨ Occurs x (shape t) := hx
      rcases hx' with rfl | rfl | hx
      · rw [hedge]; exact hold _ ht
      · exact hold _ ht
      · exact hold x hx

/-- Zero holonomy sum over a fundamental cycle basis coincides with exactness. -/
theorem holSum_zero_iff (T C : List WEdge) (hT : ConnPeel (shape T))
    (hC : ∀ c ∈ C, Occurs c.src (shape T) ∧ Occurs c.tgt (shape T)) :
    holSum T C = 0 ↔ Exact (T ++ C) := by
  rw [holSum_zero_iff_each]
  constructor
  · intro h
    refine ⟨pot T, fun e he => ?_⟩
    rcases List.mem_append.1 he with he' | he'
    · exact peel_exact T (connPeel_peel _ hT) e he'
    · have := h e he'
      unfold hol at this
      omega
  · rintro ⟨p, hp⟩ c hc
    obtain ⟨k, hk⟩ := gauge_constant p T hT
      (fun e he => hp e (List.mem_append_left _ he))
    have h1 := hk c.src (hC c hc).1
    have h2 := hk c.tgt (hC c hc).2
    have h3 := hp c (List.mem_append_right _ hc)
    unfold hol
    omega

theorem holSum_iff_needs_connected :
    Peel (shape [⟨0, 1, 0⟩, ⟨2, 3, 0⟩]) ∧ ¬ ConnPeel (shape [⟨0, 1, 0⟩, ⟨2, 3, 0⟩]) ∧
      Exact ([⟨0, 1, 0⟩, ⟨2, 3, 0⟩] ++ [⟨1, 2, 1⟩]) ∧
      holSum [⟨0, 1, 0⟩, ⟨2, 3, 0⟩] [⟨1, 2, 1⟩] = 1 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · simp only [shape, Peel, Occurs]; decide
  · simp only [shape, ConnPeel, Occurs]; decide
  · exact forest_exact _ (by simp only [shape, Peel, Occurs, List.cons_append, List.nil_append]; decide)

theorem holSum_iff_needs_chord_on_tree :
    ConnPeel (shape [⟨0, 1, 0⟩]) ∧ ¬ Occurs 2 (shape [⟨0, 1, 0⟩]) ∧
      Exact ([⟨0, 1, 0⟩] ++ [⟨1, 2, 1⟩]) ∧ holSum [⟨0, 1, 0⟩] [⟨1, 2, 1⟩] = 1 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · simp only [shape, ConnPeel, Occurs]; decide
  · simp only [shape, Occurs]; decide
  · exact forest_exact _ (by simp only [shape, Peel, Occurs, List.cons_append, List.nil_append]; decide)

/-! ## K4: the holonomy sum depends on the basis, the L1 distance does not -/

/-- The unit cochain on edge 12 of K4 (vertices 1 to 4, edges oriented low to high). -/
def k4Unit : List WEdge :=
  [⟨1, 2, 1⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨2, 3, 0⟩, ⟨2, 4, 0⟩, ⟨3, 4, 0⟩]

def star3T : List WEdge := [⟨1, 3, 0⟩, ⟨2, 3, 0⟩, ⟨3, 4, 0⟩]
def star3C : List WEdge := [⟨1, 2, 1⟩, ⟨1, 4, 0⟩, ⟨2, 4, 0⟩]
def path3124T : List WEdge := [⟨2, 4, 0⟩, ⟨1, 2, 1⟩, ⟨1, 3, 0⟩]
def path3124C : List WEdge := [⟨1, 4, 0⟩, ⟨2, 3, 0⟩, ⟨3, 4, 0⟩]
def star1T : List WEdge := [⟨1, 2, 1⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩]
def star1C : List WEdge := [⟨2, 3, 0⟩, ⟨2, 4, 0⟩, ⟨3, 4, 0⟩]
def path1234T : List WEdge := [⟨3, 4, 0⟩, ⟨2, 3, 0⟩, ⟨1, 2, 1⟩]
def path1234C : List WEdge := [⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨2, 4, 0⟩]

theorem k4_bases_connected :
    ConnPeel (shape star3T) ∧ ConnPeel (shape path3124T) ∧
      ConnPeel (shape star1T) ∧ ConnPeel (shape path1234T) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [star3T, path3124T, star1T, path1234T, shape, ConnPeel, Occurs] <;> decide

theorem k4_holonomy_sums :
    holSum star3T star3C = 1 ∧ holSum path3124T path3124C = 3 ∧
      holSum star1T star1C = 2 ∧ holSum path1234T path1234C = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem k4_star3_not_exact : ¬ Exact (star3T ++ star3C) := by
  rw [← holSum_zero_iff star3T star3C k4_bases_connected.1 (by
    intro c hc
    simp only [star3C, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      exact ⟨by simp only [star3T, shape, Occurs]; decide,
        by simp only [star3T, shape, Occurs]; decide⟩), k4_holonomy_sums.1]
  decide

/-- The unit cochain on edge 12 of K4 is not exact (stated on `k4Unit` itself). -/
theorem k4_unit_not_exact : ¬ Exact k4Unit := by
  rintro ⟨p, hp⟩
  exact k4_star3_not_exact ⟨p, fun e he => hp e (by revert e he; decide)⟩

theorem k4_phi1_lower (N : Int) (q : Nat → Int) : N ≤ l1Scaled N k4Unit q := by
  simp only [k4Unit, l1Scaled, Int.mul_one, Int.mul_zero]
  have h12 := iabs_ge (N - (q 2 - q 1))
  have h13 := iabs_ge (0 - (q 3 - q 1))
  have h23 := iabs_ge (0 - (q 3 - q 2))
  have h14 := iabs_nonneg (0 - (q 4 - q 1))
  have h24 := iabs_nonneg (0 - (q 4 - q 2))
  have h34 := iabs_nonneg (0 - (q 4 - q 3))
  omega

theorem k4_phi1_attained : l1Scaled 1 k4Unit (fun _ => 0) = 1 := by decide

theorem k4_reorder (N : Int) (q : Nat → Int) :
    l1Scaled N (star3T ++ star3C) q = l1Scaled N k4Unit q ∧
      l1Scaled N (path3124T ++ path3124C) q = l1Scaled N k4Unit q ∧
      l1Scaled N (star1T ++ star1C) q = l1Scaled N k4Unit q ∧
      l1Scaled N (path1234T ++ path1234C) q = l1Scaled N k4Unit q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [star3T, star3C, path3124T, path3124C, star1T, star1C, path1234T, path1234C,
      k4Unit, List.cons_append, List.nil_append, l1Scaled] <;> omega

/-- For every one of the four bases the minimum L1 residual over rational potentials is `1`,
while the holonomy sums are `1`, `3`, `2`, `2`; each holonomy sum is the residual at its tree
potential. -/
theorem k4_phi1_basis_free :
    (∀ N q,
      N ≤ l1Scaled N (star3T ++ star3C) q ∧ N ≤ l1Scaled N (path3124T ++ path3124C) q ∧
      N ≤ l1Scaled N (star1T ++ star1C) q ∧ N ≤ l1Scaled N (path1234T ++ path1234C) q) ∧
    l1Scaled 1 (path3124T ++ path3124C) (fun _ => 0) = 1 ∧
    l1Scaled 1 (path3124T ++ path3124C) (pot path3124T) = holSum path3124T path3124C ∧
    holSum path3124T path3124C = 3 := by
  refine ⟨fun N q => ?_, ?_, ?_, k4_holonomy_sums.2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := k4_reorder N q
    have h := k4_phi1_lower N q
    rw [h1, h2, h3, h4]
    exact ⟨h, h, h, h⟩
  · rw [(k4_reorder 1 (fun _ => 0)).2.1]; exact k4_phi1_attained
  · exact tree_potential_l1 _ _ (connPeel_peel _ k4_bases_connected.2.1)

end WitnessedDifference.DetectorCarrierCollapse
