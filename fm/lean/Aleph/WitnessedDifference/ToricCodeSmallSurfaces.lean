import WitnessedDifference.ToricSyndromeCorrespondence
import WitnessedDifference.WdpBatch2
import WitnessedDifference.TseitinParity
import WitnessedDifference.TorsionPairingCertificate

/-!
# Z2 toric code on small cell surfaces, and Gauss-law sectors on small graphs

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, folder
`workflows/tasks/certified_challenges/c039_lattice_z2_gauge_theory_gauss_law/`. Read in full:
`CHALLENGE.md` (section 3: the multiplicity rule for `A_v` and `B_p`, the degeneracy query,
the Gauss-law sector query, the reference values and the edge cases at line 31);
`reference_solver/cell_complex.py` (`parse_and_validate_cell_complex`,
`solve_degeneracy_query`); `reference_solver/gauss_sector.py` (`solve_gauss_law_sector`);
`participant_packet/TASK.md` (sections 2.1 to 2.3; line 38 states `rank A = V - 1` and
`rank B = F - 1` on closed connected surfaces); `tests/test_reference_solver.py` (`test_degeneracy_tetrahedron_sphere`,
`test_degeneracy_torus_1v_cw`, `test_degeneracy_klein_bottle`,
`test_sector_solver_k4_even_and_odd`); the cases `participant_packet/examples/ex02_torus_one_vertex.json`,
`ex04_projective_plane_rp2.json`, `ex05_klein_bottle.json`, `ex07_sector_even_charges.json`,
`ex08_sector_odd_charges.json` and `judge_packet/cases/base/base_05_surface_torus_1v_cw.json`,
`base_17_surface_rp2_1v_cw.json`, `base_21_surface_klein_3x3_square.json`. This module is a
Lean 4.33 core-only reconstruction; definitions and proofs are written here, not copied.

Omega modules used: `ToricSyndromeCorrespondence` (`matrixRank`, `mulVec`, `dot`; its own
fixtures are the `L = 3` periodic lattice only), `WdpBatch2` (`rp2Delta0Table`,
`rp2Delta1Table`), `TseitinParity` (`incAux`, `VertexOK`, `Sat`, `WF`, `chargeSum`,
`count_even`, `tseitin_odd_unsat`, the graphs `c3`, `c4`, `k4`), `ContextParityCertificates`
(`ctxSum`, `AllEven`, `total_even`, through `TseitinParity`) and `TorsionPairingCertificate`
(`rp2_indicator_not_int_coboundary`).

Layer: structural obstruction (the parity emptiness statements) together with formal
distinction on decided finite fixtures (ranks and counts that separate the surfaces). It is
not an operational specification of a solver and not a performed witnessing; no physical
reading.

Content. A `CellComplex` has vertices below `vertices`, edges as endpoint pairs (loops
allowed) and faces as edge walks (lists of edge indices). `starRows` gives `A_v` with entry
`e` the number of ends of `e` at `v` mod 2 (read off `TseitinParity.incAux`, so a loop
contributes twice and vanishes); `plaqRows` gives `B_p` with entry `e` the number of
traversals of `e` by the walk mod 2. `logicalCount s = E - rank(A) - rank(B)` with the
ranks computed by `matrixRank`.
General statements: `star_column_xor_false` (for every edge list with endpoints below `n`,
every column of the star rows has even weight, i.e. the product of all `A_v` is the
identity); `plaq_column_xor_false` (the same for the plaquette rows when the edge is
traversed an even number of times); `flux_sector_empty_of_odd` (on every face list in which
every edge is traversed an even number of times, an odd flux pattern is not the walk-parity
syndrome of any X-configuration; `fluxOK` is the walk sum mod 2 and is not linked to
`plaqRows` by a theorem); `sat_of_sectorCount_ne_zero` and
`gauss_sector_empty_of_odd_charge` (for every edge list with endpoints below `n`, an odd total
charge gives sector count `0`; derived from `tseitin_odd_unsat`).
Decided fixtures: the tetrahedron (ranks 3, 3, `k = 0`), the one-vertex torus (every row
zero, `k = 2`), the one-vertex projective plane (`k = 1`), the six-vertex projective plane
(ranks 5 and 9, `k = 1`; its rows are the `WdpBatch2` tables mod 2,
`rp2_rows_are_wdp_tables_mod_two`), a 3 x 3 square Klein bottle (ranks 8 and 8, `k = 2`);
`k + V + F = E + 2` on all five (`logical_count_euler`); explicit logical certificates
(`logicalCertificate`: Z-logicals with even star overlap, X-logicals with even plaquette
overlap, pairing matrix the identity, independence modulo the stabilizer spans) for every
fixture; `rp2_count_not_orientable_formula` (the projective plane count is not `2g` for any
`g`); `rp2_single_flux_obstruction` (a single odd triangle is not an F2 plaquette syndrome
and not an integer coboundary). The identity pairing together with the `mulVec` conditions
of each certificate already gives independence of the logicals modulo the stabilizer spans
without relying on `matrixRank`. Gauss-law sectors: `sectorCount n es ch` counts the
length-`E` Bool vectors whose star syndrome is `ch` at every vertex. `SectorDimensionFormula`
(count `0` for odd total charge and `2^(E - V + 1)` for even) is decided, for every charge
pattern, on the path `P3`, the cycles `C3`, `C4`, the complete graph `K4` and a two-vertex
multigraph with a doubled edge and a loop, each with a decided connectivity check
(`connected`); `graph_star_rank_fixtures` gives star rank `V - 1` on the connected ones.

Admissions: `S0_lean_core_host`; the chosen carrier (cells are `Nat` indices, edges pairs of
`Nat`, face walks lists of edge indices with orientations dropped, stabilizer rows and
configurations `List Bool`); supplied data (the five cell complexes, the five graphs, the
logical vectors, all decided by `decide`); `matrixRank` of `ToricSyndromeCorrespondence` read
as the F2 rank (the decided independence checks use the same function; its correctness as a
rank is not a theorem here or on main); `edgesUsedTwice` is the only part of the
closed-surface test that is carried (vertex links and connectivity of the surface are not);
that the five complexes are the named surfaces is by construction of the data, not a theorem;
`DecidableEq` on `Nat`, `Bool` and `Int`; F2 coefficients as `Bool`.

No minimum or lower bound is claimed. The logical certificates give, for each fixture, `k`
independent logical pairs relative to the computed ranks; they are not a bound over a
comparison class.

Negative fixtures: `star_column_needs_wellformed` and `gauss_sector_needs_wellformed` (an edge
with an endpoint outside the vertex range breaks the star product and makes an odd-charge
sector nonempty); `plaq_column_needs_even_use` and `flux_needs_even_use` (a disk face that
traverses its edge once breaks the plaquette product and makes an odd flux reachable);
`sector_formula_needs_connected` (two disjoint edges: even total charge, empty sector, so the
formula needs connectivity). `gauss_sector_needs_wellformed` and
`sector_formula_needs_connected` are the sector-count forms of
`TseitinParity.out_of_range_edge_sat` and `TseitinParity.disconnected_even_unsat`.

Differences from the legacy. (1) The legacy states `k = E - rank A - rank B = dim H¹(S; Z2)`
for every closed connected surface and checks it in Python; here only the decided values on
five complexes are carried, and the general identity with `dim H¹` stays a Python claim. (2)
The legacy one-vertex Klein bottle (`ex05`, walk `a b a b⁻¹`) has the same mod-2 rows as the
one-vertex torus once orientations are dropped (the count cannot tell them apart: both give
`k = 2`), so it is not a separate fixture; the 3 x 3
square Klein bottle of `base_21` is used instead. (3) The legacy sector dimension
`2^(E - V + 1)` is a formula in the solver; here it is decided by enumeration on five small
connected graphs only, and its general statement on connected graphs is not derived. (4) The
charge-parity emptiness is on main as `TseitinParity.tseitin_odd_unsat`; here it is imported
and read as sector count `0`, not rebuilt. `WdpBatch6.toric_star_syndrome_sum_zero` (the
same product relation on a 4-edge lattice) is cited, not imported. (5) The plaquette product
relation is implicit in `TASK.md:38` (`rank B = F - 1`); the odd-flux emptiness is not stated
in the legacy; on the six-vertex
projective plane it sits next to the integer statement of `TorsionPairingCertificate`.
Not carried: vertex-link and surface-connectivity validation, the `OUT_OF_SCOPE` and
`UNKNOWN` paths, the edge bound 300, logical construction by null spaces, the dual
cellulation and refinement controls, and anything about physical phases.
-/

namespace WitnessedDifference.ToricCodeSmallSurfaces

open WitnessedDifference.ToricSyndromeCorrespondence (matrixRank mulVec dot)
open WitnessedDifference.WdpBatch2 (rp2Delta0Table rp2Delta1Table)
open WitnessedDifference.TseitinParity
  (incAux WF VertexOK Sat chargeSum chargeOf count_even xor_eq_sum_mod xor_step
   tseitin_odd_unsat val c3 c4 k4)
open WitnessedDifference.ContextParityCertificates (ctxSum total AllEven total_even allEven_of_mem)
open WitnessedDifference.TorsionPairingCertificate
  (IsIntCoboundary rp2D indicator rp2_indicator_not_int_coboundary)

/-! ## Part A: stabilizer rows of a cell complex, mod 2 -/

/-- A finite 2-dimensional cell complex: vertices `0..vertices-1`, edges as endpoint pairs
(loops allowed), faces as closed edge walks listed by edge index (orientations dropped). -/
structure CellComplex where
  vertices : Nat
  edges : List (Nat × Nat)
  faces : List (List Nat)

/-- Star row `A_v`: entry `e` is the number of ends of edge `e` at `v`, mod 2 (a loop at `v`
has two ends there, so it gives `false`). -/
def starRows (s : CellComplex) : List (List Bool) :=
  (List.range s.vertices).map (fun v =>
    (List.range s.edges.length).map (fun e => (incAux v 0 s.edges).count e % 2 == 1))

/-- Plaquette row `B_p`: entry `e` is the number of times the walk of `p` traverses `e`,
mod 2. -/
def plaqRows (s : CellComplex) : List (List Bool) :=
  s.faces.map (fun w => (List.range s.edges.length).map (fun e => w.count e % 2 == 1))

def rankStar (s : CellComplex) : Nat := matrixRank (starRows s)

def rankPlaq (s : CellComplex) : Nat := matrixRank (plaqRows s)

/-- `E` minus the two `matrixRank` values (read as F2 ranks, see Admissions); the legacy
calls this the number of logical qubits `k`. -/
def logicalCount (s : CellComplex) : Nat := s.edges.length - rankStar s - rankPlaq s

/-- Closed-surface edge check: every face entry is an edge index and every edge is traversed
exactly twice over all face walks. Only this part of the manifold test is carried. -/
def edgesUsedTwice (s : CellComplex) : Bool :=
  s.faces.all (fun w => w.all (fun e => decide (e < s.edges.length))) &&
  (List.range s.edges.length).all (fun e => s.faces.flatten.count e == 2)

/-- Logical-operator certificate in the output contract of the source: `zs` are Z-type
logicals (even overlap with every star), `xs` are X-type logicals (even overlap with every
plaquette), there are `logicalCount s` of each, the pairing matrix `dot z_i x_j` is the
identity, and the `zs` are independent modulo the plaquette span, the `xs` modulo the star
span. -/
def logicalCertificate (s : CellComplex) (zs xs : List (List Bool)) : Bool :=
  zs.length == logicalCount s && xs.length == logicalCount s &&
  zs.all (fun z => z.length == s.edges.length &&
    mulVec (starRows s) z == List.replicate s.vertices false) &&
  xs.all (fun x => x.length == s.edges.length &&
    mulVec (plaqRows s) x == List.replicate s.faces.length false) &&
  (List.range zs.length).all (fun i => (List.range xs.length).all (fun j =>
    dot (zs.getD i []) (xs.getD j []) == (i == j))) &&
  matrixRank (zs ++ plaqRows s) == rankPlaq s + zs.length &&
  matrixRank (xs ++ starRows s) == rankStar s + xs.length

/-! ## Part B: product relations (`∏ A_v = I`, `∏ B_p = I`) -/

/-- Every column of the star rows has even weight: for every edge list with endpoints below
`n` and every edge index `e`, the xor over the vertices of the star entries at `e` is `false`.
This is the per-edge form of the handshake count `TseitinParity.count_even`. -/
theorem star_column_xor_false (n : Nat) (es : List (Nat × Nat)) (hw : WF n es) (e : Nat) :
    (List.range n).foldl (fun acc v => xor acc ((incAux v 0 es).count e % 2 == 1)) false
      = false := by
  have h := xor_eq_sum_mod (List.range n) (fun v => (incAux v 0 es).count e)
  rw [h, count_even n e es hw 0]
  rfl

theorem plaq_fold_xor (faces : List (List Nat)) (e : Nat) (b : Bool) :
    faces.foldl (fun acc w => xor acc (w.count e % 2 == 1)) b
      = xor b ((faces.map (fun w => w.count e)).sum % 2 == 1) := by
  induction faces generalizing b with
  | nil => cases b <;> rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    exact xor_step b (w.count e) _

/-- Every column of the plaquette rows has even weight when the edge is traversed an even
number of times over all face walks: the xor over the faces of the plaquette entries at `e`
is `false`. -/
theorem plaq_column_xor_false (faces : List (List Nat)) (e : Nat)
    (heven : faces.flatten.count e % 2 = 0) :
    faces.foldl (fun acc w => xor acc (w.count e % 2 == 1)) false = false := by
  rw [plaq_fold_xor, ← List.count_flatten, heven]
  rfl

/-! ### Flux parity: the plaquette analogue of the Gauss-law obstruction -/

/-- Flux of the X-configuration `x` through a face walk `w`: the parity of the sum of the
0/1 edge values along the walk (an edge traversed twice counts twice). -/
def fluxOK (x : Nat → Bool) (p : List Nat × Bool) : Prop :=
  ctxSum (val x) p.1 % 2 = (if p.2 then 1 else 0)

instance (x : Nat → Bool) (p : List Nat × Bool) : Decidable (fluxOK x p) := by
  unfold fluxOK; infer_instance

theorem sum_map_mod_congr {β : Type} (L : List β) (f g : β → Nat)
    (h : ∀ b ∈ L, f b % 2 = g b % 2) : (L.map f).sum % 2 = (L.map g).sum % 2 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    show (f a + (as.map f).sum) % 2 = (g a + (as.map g).sum) % 2
    omega

/-- Flux-parity emptiness (walk-parity syndrome): if every edge is traversed an even number of times over the face
walks (a closed surface), a flux pattern (one Bool per face) with an odd number of `true`
entries is not the walk-parity syndrome of any X-configuration. The legacy states only the
rank consequence of the plaquette product relation (`participant_packet/TASK.md:38`,
`rank B = F - 1` on closed connected surfaces); the odd-flux emptiness is not stated there.
Built on `ContextParityCertificates.total_even`; it generalises
`parity_certificate_sound` (every target `1`) to arbitrary parity targets. -/
theorem flux_sector_empty_of_odd (flux : List (List Nat × Bool))
    (he : AllEven (flux.map Prod.fst))
    (ho : (flux.map (fun p => if p.2 then 1 else 0)).sum % 2 = 1) :
    ¬ ∃ x : Nat → Bool, ∀ p ∈ flux, fluxOK x p := by
  rintro ⟨x, hx⟩
  have h1 := total_even (val x) (flux.map Prod.fst) he
  unfold total at h1
  rw [List.map_map] at h1
  have h2 := sum_map_mod_congr flux (ctxSum (val x) ∘ Prod.fst)
    (fun p => if p.2 then 1 else 0) (fun p hp => by
      have h := hx p hp
      unfold fluxOK at h
      simp only [Function.comp]
      rw [h]; cases p.2 <;> rfl)
  omega

/-- The even-use hypothesis is needed: a disk (one face traversing its edge once) has odd
flux pattern `[true]` met by `x = true`. -/
theorem flux_needs_even_use :
    ¬ AllEven [[0]] ∧ ∃ x : Nat → Bool, ∀ p ∈ [([0], true)], fluxOK x p :=
  ⟨fun h => absurd (h 0) (by decide), ⟨fun _ => true, by decide⟩⟩

/-! ## Part C: the small surfaces -/

/-- Tetrahedron, a sphere: `V = 4`, `E = 6`, `F = 4`. -/
def tetrahedron : CellComplex :=
  { vertices := 4, edges := [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)],
    faces := [[0, 1, 2], [0, 3, 4], [1, 4, 5], [2, 5, 3]] }

/-- One-vertex torus: two loops `a, b`, one face with walk `a b a⁻¹ b⁻¹`. -/
def torusOneVertex : CellComplex :=
  { vertices := 1, edges := [(0, 0), (0, 0)], faces := [[0, 1, 0, 1]] }

/-- One-vertex projective plane: one loop `a`, one face with walk `a a`. -/
def rp2OneVertex : CellComplex :=
  { vertices := 1, edges := [(0, 0)], faces := [[0, 0]] }

/-- Six-vertex projective plane, edges and triangles in the order of `WdpBatch2`
(`rp2Delta0Table` rows, `rp2Delta1Table` rows). -/
def rp2SixVertex : CellComplex :=
  { vertices := 6,
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
      (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
    faces := [[0, 1, 5], [0, 4, 8], [1, 2, 9], [2, 3, 12], [3, 4, 14], [5, 7, 10],
      [6, 7, 12], [6, 8, 13], [9, 11, 13], [10, 11, 14]] }

/-- A 3 x 3 square Klein bottle: 9 vertices, 18 edges, 9 square faces. -/
def klein3x3 : CellComplex :=
  { vertices := 9,
    edges := [(0, 1), (1, 4), (3, 4), (0, 3), (1, 2), (2, 5), (4, 5), (0, 2), (3, 5),
      (4, 7), (6, 7), (3, 6), (5, 8), (7, 8), (6, 8), (2, 7), (0, 6), (1, 8)],
    faces := [[0, 1, 2, 3], [4, 5, 6, 1], [7, 3, 8, 5], [2, 9, 10, 11], [6, 12, 13, 9],
      [8, 11, 14, 12], [10, 15, 7, 16], [13, 17, 4, 15], [14, 16, 0, 17]] }

/-- Reduction of an integer table mod 2. -/
def modTwo (t : List (List Int)) : List (List Bool) :=
  t.map (fun r => r.map (fun a => a % 2 != 0))

/-- Transpose of a Bool table with `cols` columns. -/
def transposeBool (cols : Nat) (t : List (List Bool)) : List (List Bool) :=
  (List.range cols).map (fun j => t.map (fun r => r.getD j false))

/-- The cell data `rp2SixVertex` is the `WdpBatch2` triangulation: its star rows are the
mod-2 transpose of `rp2Delta0Table` and its plaquette rows are `rp2Delta1Table` mod 2. -/
theorem rp2_rows_are_wdp_tables_mod_two :
    starRows rp2SixVertex = transposeBool 6 (modTwo rp2Delta0Table) ∧
    plaqRows rp2SixVertex = modTwo rp2Delta1Table := by
  decide

theorem surfaces_edges_used_twice :
    edgesUsedTwice tetrahedron = true ∧ edgesUsedTwice torusOneVertex = true ∧
    edgesUsedTwice rp2OneVertex = true ∧ edgesUsedTwice rp2SixVertex = true ∧
    edgesUsedTwice klein3x3 = true := by
  decide

theorem tetrahedron_ranks :
    rankStar tetrahedron = 3 ∧ rankPlaq tetrahedron = 3 ∧ logicalCount tetrahedron = 0 := by
  decide

/-- One-vertex torus: every star and plaquette row is zero mod 2, so `k = 2` on 2 qubits. -/
theorem torus_one_vertex_rows_zero :
    starRows torusOneVertex = [[false, false]] ∧ plaqRows torusOneVertex = [[false, false]] := by
  decide

theorem torus_one_vertex_ranks :
    rankStar torusOneVertex = 0 ∧ rankPlaq torusOneVertex = 0 ∧
    logicalCount torusOneVertex = 2 := by
  decide

theorem rp2_one_vertex_ranks :
    rankStar rp2OneVertex = 0 ∧ rankPlaq rp2OneVertex = 0 ∧ logicalCount rp2OneVertex = 1 := by
  decide

/-- Six-vertex `RP²`: star rank 5, plaquette rank 9 (one less than the rational rank 10 of
`rp2Delta1Table`), `k = 1`. -/
theorem rp2_six_vertex_ranks :
    rankStar rp2SixVertex = 5 ∧ rankPlaq rp2SixVertex = 9 ∧ logicalCount rp2SixVertex = 1 := by
  decide

theorem klein_ranks :
    rankStar klein3x3 = 8 ∧ rankPlaq klein3x3 = 8 ∧ logicalCount klein3x3 = 2 := by
  decide

/-- `k = 2 - χ` on each of the five complexes (`k + V + F = E + 2`). -/
theorem logical_count_euler :
    logicalCount tetrahedron + 4 + 4 = 6 + 2 ∧
    logicalCount torusOneVertex + 1 + 1 = 2 + 2 ∧
    logicalCount rp2OneVertex + 1 + 1 = 1 + 2 ∧
    logicalCount rp2SixVertex + 6 + 10 = 15 + 2 ∧
    logicalCount klein3x3 + 9 + 9 = 18 + 2 := by
  decide

/-- The projective plane count is odd, so it is not of the orientable form `2g`. -/
theorem rp2_count_not_orientable_formula (g : Nat) :
    2 * g ≠ logicalCount rp2SixVertex ∧ 2 * g ≠ logicalCount rp2OneVertex := by
  have h1 : logicalCount rp2SixVertex = 1 := rp2_six_vertex_ranks.2.2
  have h2 : logicalCount rp2OneVertex = 1 := rp2_one_vertex_ranks.2.2
  rw [h1, h2]
  exact ⟨by omega, by omega⟩

/-- On the six-vertex `RP²` a single odd plaquette (triangle `t0`, for every `t0 < 10`) is
not the walk-parity (plaquette) syndrome of any X-configuration, and the same single-triangle indicator
is not an integer coboundary of `rp2Delta1Table` (`TorsionPairingCertificate`). -/
theorem rp2_single_flux_obstruction :
    ∀ t0, t0 < 10 →
      (¬ ∃ x : Nat → Bool, ∀ p ∈ rp2SixVertex.faces.zipIdx.map (fun q => (q.1, q.2 == t0)),
        fluxOK x p) ∧
      ¬ IsIntCoboundary 10 15 rp2D (indicator t0) := by
  intro t0 ht0
  refine ⟨flux_sector_empty_of_odd _ ?_ ?_, rp2_indicator_not_int_coboundary t0 ht0⟩
  · have hm : List.map Prod.fst
        (rp2SixVertex.faces.zipIdx.map (fun q => (q.1, q.2 == t0))) =
        List.map Prod.fst rp2SixVertex.faces.zipIdx := by
      rw [List.map_map]; rfl
    rw [hm]
    apply allEven_of_mem
    decide
  · revert t0
    decide

/-- Indicator vector of a list of edge indices, of length `n`. -/
def support (n : Nat) (l : List Nat) : List Bool :=
  (List.range n).map (fun e => l.contains e)

theorem torus_one_vertex_logicals :
    logicalCertificate torusOneVertex [support 2 [0], support 2 [1]]
      [support 2 [0], support 2 [1]] = true := by
  decide

theorem rp2_one_vertex_logicals :
    logicalCertificate rp2OneVertex [support 1 [0]] [support 1 [0]] = true := by
  decide

/-- `Z` on the non-face triangle `345` and `X` on a 5-edge cocycle. -/
theorem rp2_six_vertex_logicals :
    logicalCertificate rp2SixVertex [support 15 [12, 13, 14]] [support 15 [6, 7, 10, 11, 13]]
      = true := by
  decide

theorem klein_logicals :
    logicalCertificate klein3x3 [support 18 [10, 13, 14], support 18 [3, 11, 16]]
      [support 18 [4, 6, 13], support 18 [15, 16, 17]] = true := by
  decide

theorem tetrahedron_no_logicals : logicalCertificate tetrahedron [] [] = true := by
  decide

/-- A face walk that traverses its edge once (a disk): the plaquette column has odd weight,
so the even-use hypothesis of `plaq_column_xor_false` is needed. -/
theorem plaq_column_needs_even_use :
    [[0]].flatten.count 0 % 2 = 1 ∧
    [[0]].foldl (fun acc (w : List Nat) => xor acc (w.count 0 % 2 == 1)) false = true := by
  decide

/-- An edge with an endpoint outside the vertex range: the star column has odd weight, so
the well-formedness hypothesis of `star_column_xor_false` is needed. -/
theorem star_column_needs_wellformed :
    ¬ WF 2 [(0, 5)] ∧
    (List.range 2).foldl (fun acc v => xor acc ((incAux v 0 [(0, 5)]).count 0 % 2 == 1)) false
      = true := by
  decide

/-! ## Part D: Gauss-law sectors on graphs -/

/-- All Bool vectors of length `n`. -/
def allVectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVectors n).map (fun v => false :: v) ++ (allVectors n).map (fun v => true :: v)

/-- A Bool vector read as an edge assignment (or a charge pattern); out of range is `false`. -/
def bitsOf (xs : List Bool) (k : Nat) : Bool := xs.getD k false

/-- Number of X-basis configurations on the edges of `es` (vectors of length `E`) whose star
syndrome is the charge pattern `ch` at every vertex below `n`: the dimension of the sector
`A_v = (-1)^{ch v}`. -/
def sectorCount (n : Nat) (es : List (Nat × Nat)) (ch : Nat → Bool) : Nat :=
  ((allVectors es.length).filter (fun xs =>
    (List.range n).all (fun v => decide (VertexOK es ch (bitsOf xs) v)))).length

theorem exists_of_filter_length_ne_zero {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length ≠ 0 → ∃ a, p a = true := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro h
    cases hp : p a with
    | true => exact ⟨a, hp⟩
    | false =>
      apply ih
      rw [List.filter_cons, hp] at h
      exact h

/-- A nonzero sector count gives a satisfying edge assignment of the Tseitin system. -/
theorem sat_of_sectorCount_ne_zero (n : Nat) (es : List (Nat × Nat)) (ch : Nat → Bool)
    (h : sectorCount n es ch ≠ 0) : Sat n es ch := by
  obtain ⟨xs, hxs⟩ := exists_of_filter_length_ne_zero _ _ h
  refine ⟨bitsOf xs, fun v hv => ?_⟩
  have hall := List.all_eq_true.mp hxs v (List.mem_range.mpr hv)
  exact of_decide_eq_true hall

/-- Charge-parity emptiness: on every edge list with endpoints below `n`, an odd total charge
gives the empty sector. -/
theorem gauss_sector_empty_of_odd_charge (n : Nat) (es : List (Nat × Nat)) (ch : Nat → Bool)
    (hw : WF n es) (ho : chargeSum n ch % 2 = 1) : sectorCount n es ch = 0 := by
  match hc : sectorCount n es ch with
  | 0 => rfl
  | k + 1 =>
    exact absurd (sat_of_sectorCount_ne_zero n es ch (by rw [hc]; exact Nat.succ_ne_zero k))
      (tseitin_odd_unsat n es ch hw ho)

/-- The emptiness needs well-formedness: with the edge `(0, 5)` on vertices `0, 1` and odd
total charge the sector is not empty (the sector-count form of
`TseitinParity.out_of_range_edge_sat`). -/
theorem gauss_sector_needs_wellformed :
    ¬ WF 2 [(0, 5)] ∧ chargeSum 2 (chargeOf [1, 0]) % 2 = 1 ∧
    sectorCount 2 [(0, 5)] (chargeOf [1, 0]) = 1 := by
  decide

/-- One step of breadth-first reachability from vertex `0`. -/
def reachStep (n : Nat) (es : List (Nat × Nat)) (r : List Bool) : List Bool :=
  (List.range n).map (fun v => r.getD v false || es.any (fun p =>
    (p.1 == v && r.getD p.2 false) || (p.2 == v && r.getD p.1 false)))

def reachIter (n : Nat) (es : List (Nat × Nat)) : Nat → List Bool
  | 0 => (List.range n).map (fun v => v == 0)
  | k + 1 => reachStep n es (reachIter n es k)

/-- Connectivity check: after `n` steps every vertex below `n` is reached from `0`. -/
def connected (n : Nat) (es : List (Nat × Nat)) : Bool :=
  (reachIter n es n).all id

/-- Sector dimension formula on `(n, es)`: for every charge pattern on the `n` vertices, the
sector count is `0` for odd total charge and `2^(E - V + 1)` for even total charge. -/
def SectorDimensionFormula (n : Nat) (es : List (Nat × Nat)) : Prop :=
  ∀ c ∈ allVectors n, sectorCount n es (bitsOf c) =
    if chargeSum n (bitsOf c) % 2 = 1 then 0 else 2 ^ (es.length + 1 - n)

instance (n : Nat) (es : List (Nat × Nat)) : Decidable (SectorDimensionFormula n es) := by
  unfold SectorDimensionFormula; infer_instance

/-- Path on three vertices (a tree): every even sector has dimension `2^0 = 1`. -/
def path3 : List (Nat × Nat) := [(0, 1), (1, 2)]

/-- Two vertices, a doubled edge and a loop. -/
def loopMulti : List (Nat × Nat) := [(0, 1), (0, 1), (1, 1)]

/-- Two disjoint edges on four vertices. -/
def twoEdges : List (Nat × Nat) := [(0, 1), (2, 3)]

theorem sector_formula_path3 : connected 3 path3 = true ∧ SectorDimensionFormula 3 path3 := by
  decide

theorem sector_formula_c3 : connected 3 c3 = true ∧ SectorDimensionFormula 3 c3 := by
  decide

theorem sector_formula_c4 : connected 4 c4 = true ∧ SectorDimensionFormula 4 c4 := by
  decide

theorem sector_formula_k4 : connected 4 k4 = true ∧ SectorDimensionFormula 4 k4 := by
  decide

theorem sector_formula_loop_multi :
    connected 2 loopMulti = true ∧ SectorDimensionFormula 2 loopMulti := by
  decide

/-- The formula needs connectivity: on two disjoint edges the charge pattern `1, 0, 1, 0`
has even total but an empty sector, while `2^(2 - 4 + 1)` read in `Nat` is `1` (the
sector-count analogue of `TseitinParity.disconnected_even_unsat`). -/
theorem sector_formula_needs_connected :
    connected 4 twoEdges = false ∧ ¬ SectorDimensionFormula 4 twoEdges ∧
    chargeSum 4 (chargeOf [1, 0, 1, 0]) % 2 = 0 ∧
    sectorCount 4 twoEdges (chargeOf [1, 0, 1, 0]) = 0 := by
  decide

/-- Star rows of a graph, read as a cell complex without faces. -/
def graphComplex (n : Nat) (es : List (Nat × Nat)) : CellComplex :=
  { vertices := n, edges := es, faces := [] }

/-- On the connected fixtures `rankStar` is `V - 1` (and `2` on the two-component graph). The
sector counts of the `sector_formula_*` fixtures equal `2^(E - rankStar)` there; both are
decided, and no theorem links `sectorCount` to `rankStar`. -/
theorem graph_star_rank_fixtures :
    rankStar (graphComplex 3 path3) = 2 ∧ rankStar (graphComplex 3 c3) = 2 ∧
    rankStar (graphComplex 4 c4) = 3 ∧ rankStar (graphComplex 4 k4) = 3 ∧
    rankStar (graphComplex 2 loopMulti) = 1 ∧ rankStar (graphComplex 4 twoEdges) = 2 := by
  decide

end WitnessedDifference.ToricCodeSmallSurfaces
