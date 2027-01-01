/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 32431dcdba7dcf883f2cb851d49ccbd7f11d7d6dc3ba411f38d9b4e4ad1fd419 (bytes as found)
   Imported on    : 2027-01-01
   Source         : fm/lean/Math/ProjectionObstruction/Curvature/CurvatureCochain.lean
   Module         : Reasoning.CurvatureCochain (namespace ProjectionObstruction.Curvature retained)
   Changes        : the two local import lines rewritten to the Reasoning modules copied beside it; no declaration, proof or comment edited.
   AuthorityEffect: None. -/
import Reasoning.CurvedDerivation
import Reasoning.ReggeBianchi

/-!
  # Curvature.CurvatureCochain
  The identities d1 d0 = K, delta2 K = 0 and delta2 delta1 = [K, t], derived from additivity.

  Source: PFP (proposal_fidelity_protocol_pfp), revision
  8050c66900899771766f33e8f5fdd200b7dd9120, folder
  papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects:
  lean4/CurvatureCochain.lean (`TripleRestriction.d1_d0_eq_curvature`,
  `QuadRestriction.d2_curvature_eq_lower_curvature_difference` and its two corollaries),
  lean4/CurvedDerivation.lean (`delta2_delta1_eq_commutator`), covering_edge_descent_claim_ledger.md
  row PO001-C12, code/tests/test_cohomology_quotient.py
  (`test_nonflat_delta2_delta1_has_curvature_residual`). This file is a Lean 4.33 core-only
  reconstruction from the statements, not a copy. The legacy files use Mathlib and `abel`.

  Layer: formal distinction (an algebraic identity on a declared Int-valued restriction system).
  It is NOT a geometric, physical or quantum reading, and not a statement about any metric.

  Content. Fibre `Int`; restriction maps are functions `Int -> Int`.
  * `triple_d1_d0_eq_curvature` states d1 (d0 s) = K s for a triple when rBA respects subtraction;
    `triple_d1_d0_vanishes_iff_flat` states the converse (d1 d0 vanishes everywhere iff K vanishes everywhere).
  * `quad_delta2_curvature_eq_zero` states delta2 K = 0 on a `QuadRestrictionOpCore Int`, obtained
    from `regge_bianchi_identity_unconditional` of ReggeBianchi (the operator form already given there);
    `quad_delta2_curvature_general` carries the legacy form with an arbitrary lower point sc, whose value
    is curvatureCBA (rDC sd) - curvatureCBA sc.
  * `delta2_delta1_eq_commutator_of_additive` states delta2_delta1 t sd = commutatorKT t sd from the two
    additivity hypotheses (rBA and tBA), with no cancellation hypothesis. `cancel_hypothesis_of_additive`
    derives the `h_cancel` of the existing theorem, and `delta2_delta1_eq_commutator_core_of_additive`
    applies `QuadRestrictionOpCore.delta2_delta1_eq_commutator_core` to it.
  * `delta2_delta1_flat` states that delta2_delta1 vanishes when the two curvatures entering the
    commutator vanish.
  * PO001-C12: on the scalar non-flat fixture delta2_delta1 t sd = 6 (`legacy_fixture_delta2_delta1_value`),
    so the image of delta1 is not contained in the kernel of delta2 without flatness. No degree-2
    quotient is carried.

  Background. The existing `QuadRestrictionOpCore.delta2_delta1_eq_commutator_core` takes a hypothesis
  `h_cancel` which is its own unfolded goal (the proof is `exact h_cancel` after unfolding), so it
  assumes its conclusion. This module supplies the derivation from additivity. Node TFQ-0608 states the
  identity in a form that conflates the Regge metric deficit with this additive cochain identity
  (PLAN.md section 4); this module carries only the additive cochain identity.

  Admissions, by name:
  * S0_lean_core_host: Lean core only; there is no additive commutative group class and no `abel`.
  * Fibre fixed to `Int`: an admission made because of the previous point; no general abelian group.
  * Additivity of a map f : Int -> Int is `RespectsSub f`, f (x - y) = f x - f y for all x y.
    It is a hypothesis of each theorem that uses it. Countermodels are given for the triple identity
    and for each of the two hypotheses of the commutator identity, not for the other theorems.

  Restated. The legacy theorems are over an abelian group; here the group is `Int`. The legacy
  `delta2_delta1_eq_commutator` is Mathlib-bound and, in the Omega port, vacuous (its cancellation
  hypothesis equals its goal); the new theorem has no such hypothesis. Legacy defect: the existing Omega
  core statement assumes its conclusion. The legacy test value 6 is reproduced (same data).

  Left out: a quotient H2 (not generic, see PO001-C12), general abelian groups, non-triple/quad
  posets, the Mathlib forms.

  Negative fixtures. `non_additive_triple_countermodel` (rBA = x+1 breaks d1 d0 = K),
  `non_additive_rBA_countermodel` (rBA = x*x breaks the commutator identity),
  `non_additive_tBA_countermodel` (tBA = x+1 breaks it), `quad_general_nonzero_fixture`
  (sc differs from rDC sd gives a nonzero value), `legacy_fixture_not_flat_not_zero`.

  No minimum is claimed.
-/

namespace ProjectionObstruction.Curvature

/-- Subtraction-respecting maps on `Int`: the additivity admission. -/
def RespectsSub (f : Int -> Int) : Prop := forall x y, f (x - y) = f x - f y

theorem respectsSub_zero {f : Int -> Int} (h : RespectsSub f) : f 0 = 0 := by
  have h00 := h 0 0
  rw [Int.sub_self] at h00
  omega

theorem respectsSub_sub_add {f : Int -> Int} (h : RespectsSub f) (x y z : Int) :
    f (x - y + z) = f x - f y + f z := by
  have h0 := respectsSub_zero h
  have h1 : x - y + z = x - (y - z) := by omega
  have h2 := h x (y - z)
  have h3 := h y z
  rw [h1, h2, h3]
  omega

/-- Cochain d0 on one edge of a triple: (d0 s)_{upper lower} = r s_upper - s_lower. -/
def tripleD0 (r : Int -> Int) (sUpper sLower : Int) : Int := r sUpper - sLower

/-- Cochain d1 on a triple with edges CB, CA, BA, using the restriction rBA. -/
def tripleD1 (rBA : Int -> Int) (hCB hCA hBA : Int) : Int := rBA hCB - hCA + hBA

theorem triple_d1_d0_eq_curvature (rBA rCB rCA : Int -> Int) (hadd : RespectsSub rBA)
    (sc sb sa : Int) :
    tripleD1 rBA (tripleD0 rCB sc sb) (tripleD0 rCA sc sa) (tripleD0 rBA sb sa)
      = curvature rBA rCB rCA sc := by
  have h := hadd (rCB sc) sb
  dsimp [tripleD1, tripleD0, curvature]
  omega

theorem triple_d1_d0_vanishes_iff_flat (rBA rCB rCA : Int -> Int) (hadd : RespectsSub rBA) :
    (forall sc sb sa, tripleD1 rBA (tripleD0 rCB sc sb) (tripleD0 rCA sc sa) (tripleD0 rBA sb sa) = 0)
      <-> (forall sc, curvature rBA rCB rCA sc = 0) := by
  constructor
  · intro h sc
    rw [<- triple_d1_d0_eq_curvature rBA rCB rCA hadd sc 0 0]
    exact h sc 0 0
  · intro h sc sb sa
    rw [triple_d1_d0_eq_curvature rBA rCB rCA hadd sc sb sa]
    exact h sc

theorem non_additive_rBA_not_respectsSub : Not (RespectsSub (fun x : Int => x + 1)) := by
  intro h
  have := h 0 0
  simp at this

theorem non_additive_triple_countermodel :
    tripleD1 (fun x : Int => x + 1) (tripleD0 (fun x => x) 0 0) (tripleD0 (fun x => x) 0 0)
        (tripleD0 (fun x : Int => x + 1) 0 0)
      = 2
    /\ curvature (fun x : Int => x + 1) (fun x => x) (fun x => x) 0 = 1 := by
  decide

theorem quad_delta2_curvature_eq_zero (T : QuadRestrictionOpCore Int) (hadd : RespectsSub T.rBA)
    (sd : Int) :
    T.delta2 (T.curvatureDCB sd) (T.curvatureDCA sd) (T.curvatureDBA sd)
      (T.curvatureCBA (T.rDC sd)) = 0 :=
  regge_bianchi_identity_unconditional T.rBA T.rCB T.rDC T.rDB T.rCA T.rDA hadd sd

theorem quad_delta2_curvature_general (T : QuadRestrictionOpCore Int) (hadd : RespectsSub T.rBA)
    (sc sd : Int) :
    T.delta2 (T.curvatureDCB sd) (T.curvatureDCA sd) (T.curvatureDBA sd) (T.curvatureCBA sc)
      = T.curvatureCBA (T.rDC sd) - T.curvatureCBA sc := by
  have h := quad_delta2_curvature_eq_zero T hadd sd
  dsimp [QuadRestrictionOpCore.delta2] at h ⊢
  omega

/-- Scalar fixture of the legacy test: rBA = 2x, rCB = 3x, rDC = x, the other maps zero. -/
def legacyT : QuadRestrictionOpCore Int where
  rDC := fun x => x
  rDB := fun _ => 0
  rDA := fun _ => 0
  rCB := fun x => 3 * x
  rCA := fun _ => 0
  rBA := fun x => 2 * x

/-- Legacy operator 1-cochain: only tDC is nonzero (the identity). -/
def legacyt : Operator1CochainCore Int where
  tBA := fun _ => 0
  tCB := fun _ => 0
  tDC := fun x => x
  tCA := fun _ => 0
  tDB := fun _ => 0
  tDA := fun _ => 0

theorem legacy_rBA_respectsSub : RespectsSub legacyT.rBA := by
  intro x y
  show 2 * (x - y) = 2 * x - 2 * y
  omega

theorem quad_general_nonzero_fixture :
    legacyT.delta2 (legacyT.curvatureDCB 1) (legacyT.curvatureDCA 1) (legacyT.curvatureDBA 1)
        (legacyT.curvatureCBA 0) = 6 := by
  decide

namespace QuadRestrictionOpCore

variable (T : QuadRestrictionOpCore Int)

theorem delta2_delta1_eq_commutator_of_additive (t : Operator1CochainCore Int)
    (hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int) :
    T.delta2_delta1 t sd = T.commutatorKT t sd := by
  have h1 := respectsSub_sub_add hr (T.rCB (t.tDC sd)) (t.tDB sd) (t.tCB (T.rDC sd))
  have h2 := ht (T.rCB (T.rDC sd)) (T.rDB sd)
  dsimp [delta2_delta1, delta2, delta1_DCB, delta1_DCA, delta1_DBA, delta1_CBA,
         commutatorKT, curvatureCBA, curvatureDCB]
  omega

theorem cancel_hypothesis_of_additive (t : Operator1CochainCore Int)
    (hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int) :
    T.rBA (T.rCB (t.tDC sd) - t.tDB sd + t.tCB (T.rDC sd)) -
      (T.rCA (t.tDC sd) - t.tDA sd + t.tCA (T.rDC sd)) +
      (T.rBA (t.tDB sd) - t.tDA sd + t.tBA (T.rDB sd)) -
      (T.rBA (t.tCB (T.rDC sd)) - t.tCA (T.rDC sd) + t.tBA (T.rCB (T.rDC sd))) =
      (T.rBA (T.rCB (t.tDC sd)) - T.rCA (t.tDC sd)) -
      t.tBA (T.rCB (T.rDC sd) - T.rDB sd) := by
  have h := delta2_delta1_eq_commutator_of_additive T t hr ht sd
  dsimp [delta2_delta1, delta2, delta1_DCB, delta1_DCA, delta1_DBA, delta1_CBA,
         commutatorKT, curvatureCBA, curvatureDCB] at h
  exact h

theorem delta2_delta1_eq_commutator_core_of_additive (t : Operator1CochainCore Int)
    (hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int) :
    T.delta2_delta1 t sd = T.commutatorKT t sd :=
  T.delta2_delta1_eq_commutator_core t sd (cancel_hypothesis_of_additive T t hr ht sd)

theorem delta2_delta1_flat (t : Operator1CochainCore Int)
    (hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int)
    (hK : T.curvatureCBA (t.tDC sd) = 0) (hD : T.curvatureDCB sd = 0) :
    T.delta2_delta1 t sd = 0 := by
  have h := delta2_delta1_eq_commutator_of_additive T t hr ht sd
  have h0 := respectsSub_zero ht
  dsimp [commutatorKT] at h
  rw [hK, hD, h0] at h
  omega

end QuadRestrictionOpCore

/-- Countermodel: all restrictions identity except rBA = x*x; t sends tDC to 3x and tDB to x. -/
def cmT : QuadRestrictionOpCore Int where
  rDC := fun x => x
  rDB := fun _ => 0
  rDA := fun _ => 0
  rCB := fun x => x
  rCA := fun _ => 0
  rBA := fun x => x * x

def cmt : Operator1CochainCore Int where
  tBA := fun _ => 0
  tCB := fun _ => 0
  tDC := fun x => 3 * x
  tCA := fun _ => 0
  tDB := fun x => x
  tDA := fun _ => 0

theorem non_additive_rBA_countermodel :
    cmT.delta2_delta1 cmt 1 = 5 /\ cmT.commutatorKT cmt 1 = 9 /\
      RespectsSub cmt.tBA := by
  refine ⟨by decide, by decide, ?_⟩
  intro x y
  show (0 : Int) = 0 - 0
  omega

/-- Countermodel: all restrictions identity; tBA = x+1, the other t maps identity. -/
def cmT2 : QuadRestrictionOpCore Int where
  rDC := fun x => x
  rDB := fun x => x
  rDA := fun x => x
  rCB := fun x => x
  rCA := fun x => x
  rBA := fun x => x

def cmt2 : Operator1CochainCore Int where
  tBA := fun x => x + 1
  tCB := fun x => x
  tDC := fun x => x
  tCA := fun x => x
  tDB := fun x => x
  tDA := fun x => x

theorem non_additive_tBA_countermodel :
    cmT2.delta2_delta1 cmt2 1 = 0 /\ cmT2.commutatorKT cmt2 1 = -1 /\
      RespectsSub cmT2.rBA := by
  refine ⟨by decide, by decide, ?_⟩
  intro x y
  show x - y = x - y
  omega

theorem legacy_fixture_delta2_delta1_value :
    legacyT.delta2_delta1 legacyt 1 = 6 /\ legacyT.commutatorKT legacyt 1 = 6 := by
  decide

theorem legacy_fixture_not_flat_not_zero :
    legacyT.curvatureCBA (legacyt.tDC 1) = 6 /\ legacyT.delta2_delta1 legacyt 1 ≠ 0 := by
  decide

end ProjectionObstruction.Curvature
