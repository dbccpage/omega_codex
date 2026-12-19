import Aleph.«0.4.1.13.0.CoveringDescent»
import Aleph.«0.4.1.13.1.HigherCellOnset»
import Aleph.«0.4.1.13.2.CertifiedHolonomy»
import Aleph.«0.4.1.13.3.Gluing»
import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.4.1.13.5.ResidualDistance»
import Aleph.«0.4.1.13.6.FiniteSupportGluing»
import Aleph.«0.4.1.13.7.CapBoundedElimination»
import Aleph.«0.4.1.13.8.ContextGraphBoundary»
import Aleph.«0.4.1.13.9.PairwiseGlobalObstruction»

/-!
# Wave 3 synthesis: covering descent and higher cells (papers 060/070)

AuthorityEffect: None. Genesis: none. This module imports only the
canonical `0.4.1.13.*` owners; it does not import Discovery.

The mathematical content is the separation of three notions that are
all casually called "pairwise/local compatibility", plus the exact
finite obstructions that survive each separation:

1. Selected local sections agreeing on overlaps glue, uniquely on the
   covered variables. Pairwise agreement of *selected values* is
   sufficient; no triple condition is needed (`pairwise_agree_glues`).
2. Relations that are pairwise *satisfiable* need not be jointly
   satisfiable (`pairwise_satisfiable_not_joint`, and the Bell/PR
   form `bell_local_green_global_red`). Local green, global red.
3. Restriction maps always exist as data; the extra condition is
   triple flatness, and curvature is its exact obstruction
   (`flatness_is_the_triple_condition`). Agreement of the two
   composite paths alone is not flatness against a declared long edge.

Cohomology fences: the operator cocycle identity `δ₂K = 0` holds
unconditionally, while `δ₂δ₁ ≠ 0` on a non-flat chain, so no generic
non-flat `H²` quotient is obtained (`cech_cocycle_without_generic_h2`);
under flatness `δ₂δ₁ = 0` is recovered. Triangle holonomy is exact
iff its circulation vanishes, and is gauge-invariant
(`holonomy_exactness`). Exactness is coefficient-dependent: `[2]`
has an order-two integer cokernel class and a unique rational
solution (`coefficient_dependence_of_exactness`).

Projection/retraction dynamics: idempotence of a complementary
projector and `P∘Q = 0` need no commutativity, but the product of
two idempotents need not be idempotent when they do not commute, and
alternating composition need not stabilize
(`noncommuting_idempotents`). Zero residual for a chosen projection
is fixedness under that projection, not fidelity to an independent
demand (`zero_residual_is_not_demand_fidelity`).

Terms priced, not formalized here: Banach stalks and contractivity,
general finite-poset saturated-chain completion, the categorical
presheaf interface, all-degree curved algebra beyond the finite
identities in the owners, LP duality at matrix scale, cyclotomic /
metric geometry, operator-norm and Lindblad dynamics, the
Lieb–Robinson envelope, and any authority reading of a glued object.
-/

namespace Aleph.CoveringHigher

open Aleph.Discovery

/-- (1) Pairwise agreement of selected sections is exactly joint
gluability, and the glue is unique on covered variables. This is the
Čech sheaf condition for a finite list of patches with values in one
common carrier; failure here is disagreement, not a higher
obstruction. -/
theorem pairwise_agree_glues {V A : Type} [Inhabited A]
    (fam : List (Pfp.Patch V A)) :
    (Pfp.PairwiseAgree fam ↔ ∃ g, Pfp.Glues fam g) ∧
      ∀ g h : V → A, Pfp.Glues fam g → Pfp.Glues fam h →
        ∀ v, Pfp.Covered fam v → g v = h v :=
  ⟨Pfp.pairwise_iff_exists_glue fam,
    fun _ _ hg hh _ hv => Pfp.glue_unique_on_covered hg hh hv⟩

/-- Finite-support form of (1): the overlap defect vanishes iff the
selected sections pairwise agree, pairwise agreement assembles to a
common extension, and a positive solver minimum is exactly the
absence of a globally supported assignment. The last clause is what
separates "this algorithm failed" from "no global solution exists":
the solver attains its minimum over the declared candidate family,
so positivity is a nonexistence certificate *for that family*. -/
theorem finite_support_defect_criterion {M O : Type}
    [DecidableEq M] [DecidableEq O] (default : O)
    (contexts : List (FiniteSupportGluing.Context M O))
    (selected : List (FiniteSupportGluing.Section M O))
    (found : FiniteSupportGluing.solve contexts = some selected) :
    (FiniteSupportGluing.defect selected = 0 ↔
        selected.Pairwise FiniteSupportGluing.Agrees) ∧
      (selected.Pairwise FiniteSupportGluing.Agrees →
        FiniteSupportGluing.Extends
          (FiniteSupportGluing.assemble default selected) selected) ∧
      (0 < FiniteSupportGluing.defect selected ↔
        ¬ ∃ global, FiniteSupportGluing.Supported global contexts) :=
  ⟨FiniteSupportGluing.defect_zero_iff_pairwise selected,
    FiniteSupportGluing.pairwise_assembles default selected,
    FiniteSupportGluing.positive_minimum_iff_no_global
      default contexts selected found⟩

/-- (2) Pairwise satisfiability does not imply joint satisfiability:
each pair of relations `x = y`, `y = z`, `z ≠ x` is satisfiable
(with full singleton projections), the triple is not. This refutes
the inference from pairwise/local success to global success for
relational constraints, in contrast to `pairwise_agree_glues`. -/
theorem pairwise_satisfiable_not_joint :
    ((∃ x, PairwiseGlobalObstruction.ab x ∧
        PairwiseGlobalObstruction.bc x) ∧
      (∃ x, PairwiseGlobalObstruction.bc x ∧
        PairwiseGlobalObstruction.ca x) ∧
      (∃ x, PairwiseGlobalObstruction.ca x ∧
        PairwiseGlobalObstruction.ab x)) ∧
      (∀ v : Bool,
        (∃ x, PairwiseGlobalObstruction.ab x ∧ x.a = v ∧ x.b = v) ∧
        (∃ x, PairwiseGlobalObstruction.bc x ∧ x.b = v ∧ x.c = v) ∧
        (∃ x, PairwiseGlobalObstruction.ca x ∧ x.a = v) ∧
        (∃ x, PairwiseGlobalObstruction.ca x ∧ x.c = v)) ∧
      ¬ ∃ x, PairwiseGlobalObstruction.ab x ∧
        PairwiseGlobalObstruction.bc x ∧
        PairwiseGlobalObstruction.ca x :=
  ⟨PairwiseGlobalObstruction.pairs_satisfiable,
    PairwiseGlobalObstruction.singleton_projections_full,
    PairwiseGlobalObstruction.no_global_assignment⟩

/-- The same separation in section form: the equality/inequality
cycle family has locally satisfiable relations and no glue, while
its disagreement count is positive. A specified gluing algorithm
failing is not the claim; nonexistence of any glue is. -/
theorem cycle_family_local_green_global_red :
    ((∃ t, Pfp.relXY t) ∧ (∃ t, Pfp.relYZ t) ∧ (∃ t, Pfp.relZXne t) ∧
      (∃ t, Pfp.relXY t ∧ Pfp.relYZ t) ∧
      (∃ t, Pfp.relYZ t ∧ Pfp.relZXne t) ∧
      (∃ t, Pfp.relXY t ∧ Pfp.relZXne t)) ∧
      (¬ ∃ t, Pfp.relXY t ∧ Pfp.relYZ t ∧ Pfp.relZXne t) ∧
      ¬ ∃ g, Pfp.Glues Pfp.cycleFamily g :=
  ⟨Pfp.cycle_locally_satisfiable, Pfp.cycle_globally_unsatisfiable,
    Pfp.cycle_family_no_glue⟩

/-- Bell/PR form: pairwise context tables exist with the declared
marginals, and no nonnegative global table extends them. Flat
marginal restriction does not imply a global probability extension;
the finite support obstruction is proved, the LP `Γ = 0` criterion
at matrix scale is not asserted here. -/
theorem bell_local_green_global_red :
    (∃ wxy wyz wzx : Bool → Bool → Int,
      (∀ x y, wxy x y = if x = y then 1 else 0) ∧
      (∀ y z, wyz y z = if y = z then 1 else 0) ∧
      (∀ z x, wzx z x = if z ≠ x then 1 else 0)) ∧
      ∀ w : Bool → Bool → Bool → Int,
        (∀ x y z, 0 ≤ w x y z) →
        (∀ x y, w x y false + w x y true = if x = y then 1 else 0) →
        (∀ y z, w false y z + w true y z = if y = z then 1 else 0) →
        (∀ z x, w x false z + w x true z = if z ≠ x then 1 else 0) →
        False :=
  ⟨Pfp.bell_local_contexts_exist, Pfp.bell_no_global_extension⟩

/-- Payload green, curvature red: the payload observation factors
through the payload, curvature does not factor through the payload
when payload-identical packets carry different curvature. A report
can be adequate for one demand and obstructed for another. -/
theorem payload_green_curvature_red {P : Type} (x : P) :
    (∃ F : P → P, ∀ p : Pfp.PacketPC P, F p.payload = p.payload) ∧
      ¬ ∃ F : P → Int, ∀ p : Pfp.PacketPC P, F p.payload = p.curvature :=
  ⟨Pfp.payload_factors, Pfp.curvature_not_factor_through_payload x⟩

/-- (3) Flatness is the triple condition: curvature vanishes iff the
composite restriction equals the declared long edge; agreeing
composite paths with a mismatched long edge are not flat; and a
non-flat diamond admits no common flat completion. -/
theorem flatness_is_the_triple_condition :
    (∀ rba rcb rca : Int,
        CoveringDescent.Flat rba rcb rca ↔ rba * rcb = rca) ∧
      (∃ p1 p2 rca : Int, p1 = p2 ∧
        CoveringDescent.curvature p1 1 rca ≠ 0) ∧
      ¬ ∃ rca, Pfp.curvature 2 1 rca = 0 ∧ Pfp.curvature 3 1 rca = 0 :=
  ⟨CoveringDescent.flat_iff, CoveringDescent.diamond_agreement_not_flat,
    Pfp.nonflat_diamond_no_completion⟩

/-- Čech/cohomology fence. The operator cocycle identity `δ₂K = 0`
holds for arbitrary integer restrictions (no flatness, no section
compatibility), yet `δ₂δ₁ = 6 ≠ 0` on the declared non-flat chain,
so `im δ₁ ⊄ ker δ₂` in general and no generic non-flat `H²`
quotient is established. Under flatness of the two lower triples,
`δ₂δ₁ = 0` is recovered: exactness of the complex is conditional,
not definitional. -/
theorem cech_cocycle_without_generic_h2 :
    (∀ rba rcb rca rdc rdb rda : Int,
        CoveringDescent.delta2 rba rdc
          (CoveringDescent.curvature rcb rdc rdb)
          (CoveringDescent.curvature rca rdc rda)
          (CoveringDescent.curvature rba rdb rda)
          (CoveringDescent.curvature rba rcb rca) = 0) ∧
      CoveringDescent.delta2 2 0
          (CoveringDescent.delta1 3 0 1 0 0)
          (CoveringDescent.delta1 2 0 0 0 0)
          (CoveringDescent.delta1 2 0 0 0 0)
          (CoveringDescent.delta1 2 3 0 0 0) = 6 ∧
      ∀ rba rcb rca rdc rdb rda tdc tdb tda tcb tca tba : Int,
        CoveringDescent.Flat rba rcb rca →
        CoveringDescent.Flat rcb rdc rdb →
        CoveringDescent.delta2 rba rdc
          (CoveringDescent.delta1 rcb rdc tdc tdb tcb)
          (CoveringDescent.delta1 rca rdc tdc tda tca)
          (CoveringDescent.delta1 rba rdb tdb tda tba)
          (CoveringDescent.delta1 rba rcb tcb tca tba) = 0 :=
  ⟨CoveringDescent.delta2_curvature_zero,
    CoveringDescent.delta2_delta1_residual_six,
    CoveringDescent.delta2_delta1_zero_of_flat⟩

/-- Triangle holonomy: circulation vanishes iff the edge cochain is
a coboundary (exactness criterion), circulation is invariant under
coboundary (gauge) shifts, and the unit edge is a positive
detection: nonzero circulation and not a coboundary. The quotient
by coboundaries is not thereby identified with a generic `H¹`
beyond this triangle. -/
theorem holonomy_exactness :
    (∀ e : Int × Int × Int, CertifiedHolonomy.circ e = 0 ↔
        ∃ x y z : Int, CertifiedHolonomy.d0 x y z = e) ∧
      (∀ (e : Int × Int × Int) (x y z : Int),
        CertifiedHolonomy.circ
            (e.1 + (CertifiedHolonomy.d0 x y z).1,
             e.2.1 + (CertifiedHolonomy.d0 x y z).2.1,
             e.2.2 + (CertifiedHolonomy.d0 x y z).2.2) =
          CertifiedHolonomy.circ e) ∧
      CertifiedHolonomy.circ (1, 0, 0) ≠ 0 ∧
      ¬ ∃ x y z : Int, CertifiedHolonomy.d0 x y z = (1, 0, 0) :=
  ⟨CertifiedHolonomy.circ_zero_iff_coboundary,
    CertifiedHolonomy.circ_gauge_invariant,
    CertifiedHolonomy.quotient_is_not_h1⟩

/-- Higher-cell onset on the triangle: the hollow cycle is harmonic
and not exact, with `d₁` detecting it; filling the triangle makes
the Laplacian `3 • id`, hence injective. The obstruction is a
property of the cell structure, not of the edge data alone. -/
theorem hollow_vs_filled_triangle :
    HigherCellOnset.lapHollow HigherCellOnset.cycleTri = (0, 0, 0) ∧
      HigherCellOnset.d1tri HigherCellOnset.cycleTri = 3 ∧
      (¬ ∃ v : Int × Int × Int,
        HigherCellOnset.d0tri v = HigherCellOnset.cycleTri) ∧
      ∀ e : Int × Int × Int, HigherCellOnset.lapFilled e = (0, 0, 0) →
        e = (0, 0, 0) :=
  ⟨HigherCellOnset.lapHollow_cycleTri, HigherCellOnset.d1_cycleTri,
    HigherCellOnset.cycleTri_not_exact, HigherCellOnset.lapFilled_ker⟩

/-- Exactness is coefficient-dependent: `2x = 1` has no integer
solution (the class is order two in the integer cokernel) and a
unique rational solution. An obstruction certificate must name its
coefficients; rational solvability does not discharge the integer
claim. -/
theorem coefficient_dependence_of_exactness :
    (¬ ∃ x : Int, 2 * x = 1) ∧
      (∃ x : Int, 2 * x = 2 * 1) ∧
      ∃ x : Rat, 2 * x = 1 ∧ ∀ y : Rat, 2 * y = 1 → y = x :=
  ⟨CoveringDescent.cokernel_two_int_obstruction,
    CoveringDescent.cokernel_two_class_order_two.1,
    CoveringDescent.cokernel_two_rat_solvable⟩

/-- Context-graph boundary exactness: on the archived graph a target
is a boundary iff its parity is even; the all-ones target is not a
boundary and every supported chain misses it in at least one
vertex, with distance one attained. Syndrome zero is the exactness
criterion; a near miss is not a boundary. -/
theorem context_graph_boundary_exactness :
    (∀ target : Fin 9 → Bool,
        (∃ chain, ContextGraphBoundary.Supported
            ContextGraphBoundary.archivedGraph chain ∧
          ContextGraphBoundary.boundary chain = target) ↔
          ContextGraphBoundary.parity target (List.ofFn id) = false) ∧
      (¬ ∃ chain, ContextGraphBoundary.Supported
          ContextGraphBoundary.archivedGraph chain ∧
        ContextGraphBoundary.boundary chain = (fun _ => true)) ∧
      (∀ chain, ContextGraphBoundary.Supported
            ContextGraphBoundary.archivedGraph chain →
          1 ≤ (List.ofFn id).countP
            (fun v => !(ContextGraphBoundary.boundary chain v))) :=
  ⟨ContextGraphBoundary.archived_boundary_iff_even,
    ContextGraphBoundary.archived_ones_not_a_boundary,
    ContextGraphBoundary.archived_ones_minimum_distance.1⟩

/-- Cap-bounded search fence: exhaustive search over all orders
returns `none` iff no permutation fits. That is exactness over the
declared permutation family only; it is not impossibility outside
the family, and budget exhaustion in a truncated search would not
even give this. -/
theorem cap_search_none_is_family_exact {α : Type}
    (fits : List α → Bool) (vertices : List α) :
    CapBoundedElimination.capSearch fits vertices = none ↔
      ¬ ∃ candidate, candidate.Perm vertices ∧ fits candidate = true :=
  CapBoundedElimination.capSearch_none_iff fits vertices

/-- Projection dynamics, commuting case: for any idempotent `p`,
the complementary projector `q = I - p` is idempotent and
`p ∘ q = 0`; the product projector of two commuting idempotents
`I - e`, `I - f` is idempotent. Commutativity is a hypothesis of
the last clause, and the next theorem shows it cannot be dropped. -/
theorem complementary_projection_dynamics
    (p e f : HigherCellOnset.Mat2)
    (hp : HigherCellOnset.matMul p p = p)
    (he : HigherCellOnset.matMul e e = e)
    (hf : HigherCellOnset.matMul f f = f)
    (hcomm : HigherCellOnset.matMul e f = HigherCellOnset.matMul f e) :
    HigherCellOnset.matMul (HigherCellOnset.matSub HigherCellOnset.matId p)
        (HigherCellOnset.matSub HigherCellOnset.matId p) =
      HigherCellOnset.matSub HigherCellOnset.matId p ∧
      HigherCellOnset.matMul p
          (HigherCellOnset.matSub HigherCellOnset.matId p) =
        HigherCellOnset.matZero ∧
      HigherCellOnset.matMul
          (HigherCellOnset.matMul
            (HigherCellOnset.matSub HigherCellOnset.matId e)
            (HigherCellOnset.matSub HigherCellOnset.matId f))
          (HigherCellOnset.matMul
            (HigherCellOnset.matSub HigherCellOnset.matId e)
            (HigherCellOnset.matSub HigherCellOnset.matId f)) =
        HigherCellOnset.matMul
          (HigherCellOnset.matSub HigherCellOnset.matId e)
          (HigherCellOnset.matSub HigherCellOnset.matId f) :=
  ⟨HigherCellOnset.q_idempotent p hp, HigherCellOnset.p_q_zero p hp,
    HigherCellOnset.r_idempotent e f he hf hcomm⟩

/-- Noncommuting idempotents, exact integer countermodel:
`P = [[1,1],[0,0]]` and `Q = [[1,0],[1,0]]` are idempotent, do not
commute, their product `PQ = [[2,0],[0,0]]` is not idempotent, and
one more alternating round doubles it to `[[4,0],[0,0]]`.
Alternating projection iteration need not stabilize, and a fixed
point of one projector need not be fixed by the other. -/
theorem noncommuting_idempotents :
    HigherCellOnset.matMul (1, 1, 0, 0) (1, 1, 0, 0) = (1, 1, 0, 0) ∧
      HigherCellOnset.matMul (1, 0, 1, 0) (1, 0, 1, 0) = (1, 0, 1, 0) ∧
      HigherCellOnset.matMul (1, 1, 0, 0) (1, 0, 1, 0) = (2, 0, 0, 0) ∧
      HigherCellOnset.matMul (1, 0, 1, 0) (1, 1, 0, 0) = (1, 1, 1, 1) ∧
      HigherCellOnset.matMul (2, 0, 0, 0) (2, 0, 0, 0) = (4, 0, 0, 0) ∧
      ((2, 0, 0, 0) : HigherCellOnset.Mat2) ≠ (4, 0, 0, 0) := by
  decide

/-- Retraction defect separation: with zero discarded differential
every retraction candidate has defect exactly `2`; with identity
differential defect `0` is attained. A retraction existing as data
does not make the discarded direction recoverable. -/
theorem retraction_defect_separation :
    (∀ a b : Int, HigherCellOnset.retDefect 0 a b = 2) ∧
      ∃ a b : Int, HigherCellOnset.retDefect 1 a b = 0 :=
  HigherCellOnset.retDefect_separation

/-- Product projector dynamics on the diagonal carrier: `proj` is
idempotent, preserves both marginals, and its kernel is exactly the
vanishing-marginal subspace. Idempotence plus marginal preservation
does not assert that the residual is small or that a demand outside
the marginals is preserved. -/
theorem product_projector_dynamics (u w : Rat)
    (z : CertifiedHolonomy.D4) :
    CertifiedHolonomy.proj u w (CertifiedHolonomy.proj u w z) =
        CertifiedHolonomy.proj u w z ∧
      (CertifiedHolonomy.proj u w z).a + (CertifiedHolonomy.proj u w z).b =
        z.a + z.b ∧
      (CertifiedHolonomy.proj u w z).c + (CertifiedHolonomy.proj u w z).d =
        z.c + z.d ∧
      (CertifiedHolonomy.proj u w z = ⟨0, 0, 0, 0⟩ ↔
        z.a + z.b = 0 ∧ z.c + z.d = 0 ∧ z.a + z.c = 0 ∧
          z.b + z.d = 0) :=
  ⟨CertifiedHolonomy.proj_idempotent u w z,
    (CertifiedHolonomy.proj_marginal_a u w z).1,
    (CertifiedHolonomy.proj_marginal_a u w z).2,
    CertifiedHolonomy.proj_kernel_iff u w z⟩

/-- Zero residual is fixedness, not demand fidelity: residual zero
for a chosen projection `C` is exactly `C x = x`, and there is a
case with zero repair distance to the demand set, odd `C`, and
`x` in the demand set, yet `C x ≠ x` with projection residual `1`.
A fixed point of the iteration and satisfaction of the protected
demand are separate checks. -/
theorem zero_residual_is_not_demand_fidelity :
    (∀ (C : List Int → List Int) (x : List Int),
        (C x).length = x.length →
        (Aleph.ResidualDistance.l1
            (Aleph.ResidualDistance.projResidual C x) = 0 ↔ C x = x)) ∧
      (let C : List Int → List Int := fun _ => [0]
       let M : List Int → Prop := fun v => v.length = 1
       let x : List Int := [1]
       Aleph.ResidualDistance.IsResidualDistance x M 0 ∧
         Aleph.ResidualDistance.l1
           (Aleph.ResidualDistance.projResidual C x) = 1 ∧
         C (Aleph.ResidualDistance.negList x) =
           Aleph.ResidualDistance.negList (C x) ∧ M x ∧ C x ≠ x) :=
  ⟨fun C x h => Aleph.ResidualDistance.proj_residual_zero_iff_fixed C x h,
    Aleph.ResidualDistance.unrelated_projection_not_repair_zero⟩

/-- Graded-square fence: under the declared sign, nilpotent pure
squares, and vanishing mixed commutator, the total square vanishes;
the mixed term is priced separately and is not identified with the
semigroup/retraction defect. -/
theorem graded_square_fence
    (dh0 dh1 dv0 dv1 : HigherCellOnset.Mat2) (s : Int)
    (hs : s = 1 ∨ s = -1)
    (hh : HigherCellOnset.matMul dh1 dh0 = HigherCellOnset.matZero)
    (hv : HigherCellOnset.matMul dv1 dv0 = HigherCellOnset.matZero)
    (hc : HigherCellOnset.matSub (HigherCellOnset.matMul dh1 dv0)
        (HigherCellOnset.matMul dv1 dh0) = HigherCellOnset.matZero) :
    HigherCellOnset.matAdd
        (HigherCellOnset.matMul dh1 (HigherCellOnset.matSmul s dv0))
        (HigherCellOnset.matMul (HigherCellOnset.matSmul (-s) dv1) dh0) =
      HigherCellOnset.matZero :=
  (HigherCellOnset.graded_square_commuting dh0 dh1 dv0 dv1 s hs hh hv hc).1


/-! ## Restricted search: coverage is the price of a negative result

Slice B generalization of `cap_search_none_is_family_exact`. A
negative search over a restricted candidate family yields a
universal nonexistence statement exactly under representative
coverage of the declared candidate class. Without coverage, the
negative result is about the searched family only. -/

/-- Representative-coverage form: if every candidate in the
declared class `P` has a listed representative with the same
`fits` value, and no listed candidate fits, then no candidate in
the class fits. Literal containment of the class in the list is
sufficient but stronger than needed. -/
theorem restricted_search_none_of_representatives {α : Type}
    {fits : α → Bool} {P : α → Prop} {l : List α}
    (hrep : ∀ c, P c → ∃ c' ∈ l, fits c' = fits c)
    (hnone : ∀ c ∈ l, fits c = false) :
    ¬ ∃ c, P c ∧ fits c = true := by
  rintro ⟨c, hc, hfit⟩
  obtain ⟨c', hc', hfits⟩ := hrep c hc
  rw [hnone c' hc', hfit] at hfits
  exact Bool.noConfusion hfits

/-- Coverage cannot be dropped: searching `[false]` with
`fits = id` is negative, a fitting candidate exists in the class
`True`, and representative coverage fails. -/
theorem restricted_search_not_covering_countermodel :
    (∀ c ∈ [false], id c = false) ∧
      (∃ c : Bool, True ∧ id c = true) ∧
      ¬ ∀ c : Bool, True → ∃ c' ∈ [false], id c' = id c := by
  refine ⟨by decide, ⟨true, trivial, rfl⟩, fun hrep => ?_⟩
  obtain ⟨c', hc', hfit⟩ := hrep true trivial
  simp at hc'
  rw [hc'] at hfit
  exact Bool.noConfusion hfit

/-- Representative coverage is strictly weaker than containing
the class: `[false]` represents all of `Bool` for a constant
`fits`, although `true ∉ [false]`. -/
theorem restricted_representatives_strictly_weaker :
    (∀ c : Bool, True →
        ∃ c' ∈ [false], (fun _ : Bool => false) c' =
          (fun _ : Bool => false) c) ∧
      ¬ ∀ c : Bool, c ∈ [false] :=
  ⟨fun _ _ => ⟨false, by simp, rfl⟩,
    fun h => by have h' := h true; simp at h'⟩

/-- Cap-search form: a negative cap search does not exclude
fitting candidates outside the permutation family of the searched
vertices. Length-two candidates fit, the searched family is the
permutations of `[false]` only. -/
theorem cap_search_none_not_universal_outside_family :
    CapBoundedElimination.capSearch
        (fun l : List Bool => decide (l.length = 2)) [false] = none ∧
      ∃ candidate : List Bool,
        decide (candidate.length = 2) = true ∧
          ¬ candidate.Perm [false] := by
  refine ⟨by decide, [false, true], by decide, fun hperm => ?_⟩
  have hlen := hperm.length_eq
  simp at hlen

/-- The searched family depends only on the permutation class of
the vertices: negative cap search is invariant under permuting
the vertex list. Coverage of a candidate class by permutations
of one vertex list is coverage by permutations of any permuted
list; it is still not coverage of other lengths/classes. -/
theorem cap_search_none_perm_invariant {α : Type}
    (fits : List α → Bool) {vertices vertices' : List α}
    (hperm : vertices'.Perm vertices) :
    CapBoundedElimination.capSearch fits vertices' = none ↔
      CapBoundedElimination.capSearch fits vertices = none := by
  rw [CapBoundedElimination.capSearch_none_iff,
    CapBoundedElimination.capSearch_none_iff]
  constructor
  · intro h ⟨candidate, hcand, hfit⟩
    exact h ⟨candidate, hcand.trans hperm.symm, hfit⟩
  · intro h ⟨candidate, hcand, hfit⟩
    exact h ⟨candidate, hcand.trans hperm, hfit⟩

#print axioms restricted_search_none_of_representatives
#print axioms restricted_search_not_covering_countermodel
#print axioms restricted_representatives_strictly_weaker
#print axioms cap_search_none_not_universal_outside_family
#print axioms cap_search_none_perm_invariant


end Aleph.CoveringHigher
