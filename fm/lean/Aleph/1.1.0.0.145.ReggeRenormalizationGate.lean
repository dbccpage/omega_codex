import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.1.0.0.27.FiniteCorrespondenceGate»
import WitnessedDifference.CurvatureRefinement
import Aleph.Sciences.Relativity.BoxSubdivision
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»
import Aleph.«1.1.0.0.7.ChalmersCoreBridge»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ReggeRenormalizationGate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# ReggeRenormalizationGate: Mainline `M6` Graduation & Renormalization-Step Correspondence Gate (`OWE-10706`)

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Narrows `OWE-10706` (`SD-08C`) and consolidates Milestone `M6` graduation across
`WitnessedDifference.FiniteCorrespondenceGate` (`DER-15009`), `WitnessedDifference.CurvatureRefinement`
(`DER-15012`), `WitnessedDifference.BoxSubdivision`, and `WitnessedDifference.ChalmersCoreBridge`,
while keeping continuum `SD-08C` and `OWE-46` explicitly open:
1. **`16 < 18` sub-triangulation obstruction & UV `RegulatorTerms` (`m6_renorm_uv_regulator`):**
   `refinementRA` (`[8,8,8,8]`, defects `(2,2,2,2)`, `E_bare = 16`) vs `refinementRB`
   (`[4,8,12,8]`, defects `(3,1,2,2)`, `E_bare = 18`) share `coarseProject` (`loopDefect = 8`,
   `turnClass32 = 8`, identical `W_6` cut skeleton, `linearAreaSum = 32`) and `RefinementBianchi`.
   Bare energy `E_bare` fails `FactorsThrough` and `ReportDescent.Descends`; `E_reg terms` matches
   iff `terms R_A = 2 + terms R_B` (`regulatorWitness`), while every coarse function `f ∘ coarseProject`
   collides (`AB-SD-08`), alongside the `ChalmersCoreBridge` Gate 0 obstruction witness.
2. **Shape-regularity refinement dichotomy (`hostile_drop_shape_regularity_refinement_dichotomy`):**
   Invokes `CurvatureRefinement` directly to contrast torus-cap curvature blowup `(4 N^4 / 3)` at
   zero global deficit, extrinsic Schwarz-lantern area divergence (`>= N / 4`) at zero interior
   deficit (`N >= 64`), and shape-regular hemisphere boundary convergence (`[1/(4N), 6/N]` for `N >= 12`).
3. **`TriSqLinks`, `BoxSubdivision`, and `F-02` shadow gating (`hostile_drop_triSqLinks_and_f02_shadow_gate`):**
   Invokes `FiniteCorrespondenceGate` (`regge_to_cut_hex_star_collision_refutes_descent`,
   `sq_area_subdivision_defect_pos`), `BoxSubdivision.volume_conservation`, and
   `ChalmersCoreBridge.core_bare_shadow_terms_zero_leak`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ReggeRenormalizationGate

open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant)
open WitnessedDifference.FiniteCorrespondenceGate
  (TranslationMap FactorsThrough TranslationCollision
   GraphCutPresentation ReggeSqLinkPres
   reggeToCutTranslation flatHexStarRegge curvedRightHexStarRegge
   sqAreaSubdivisionDefect sq_area_subdivision_defect_pos
   regge_to_cut_hex_star_collision_refutes_descent
   collision_refutes_factorsThrough finite_translation_factors_iff_descends
   translationCompleteSystem)
open WitnessedDifference.CayleyMengerSchlafli (natToQ)
open WitnessedDifference.CurvatureRefinement
  (FullTurn torusFaceAreaSq schwarzLanternTriangleCount
   torus_cap_global_deficit_zero torus_cap_apex_curvature_blowup
   schwarzLantern_area_ge_quarter_N regular_schwarzLantern_interior_deficit_zero
   hemisphere_two_sided_discrepancy)
open WitnessedDifference.BoxSubdivision
  (volumeDenominator volume_conservation)
open WitnessedDifference.FiniteHermitianization (Q)
open WitnessedDifference.ChalmersCoreBridge
  (PhaseMu4 PlaquetteConnection VertexGauge piStarFlat bareShadowTerms
   projectQM projectSR projectGR projectMind
   coreObstructionFin2 coreTraceFin2 coreReadoutFin2
   core_bare_shadow_terms_zero_leak chalmers_core_bridge_obstruction_witness)

-- ============================================================================
-- 1. Sub-Triangulation Refinement States, Coarse Projection, & Regulator Terms
-- ============================================================================

structure GridPoint2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure QuadDefects4 where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq, Repr

def QuadDefects4.total (q : QuadDefects4) : Int :=
  q.q0 + q.q1 + q.q2 + q.q3

def sqV0 : GridPoint2 := ⟨0, 0⟩
def sqV1 : GridPoint2 := ⟨4, 0⟩
def sqV2 : GridPoint2 := ⟨4, 4⟩
def sqV3 : GridPoint2 := ⟨0, 4⟩

structure PlaquetteRefinement where
  center : GridPoint2
  inside : 0 < center.x ∧ center.x < 4 ∧ 0 < center.y ∧ center.y < 4
  spoke : QuadDefects4
  deriving DecidableEq

def refinementRA : PlaquetteRefinement := ⟨⟨2, 2⟩, by decide, ⟨0, 0, 0, 0⟩⟩
def refinementRB : PlaquetteRefinement := ⟨⟨2, 1⟩, by decide, ⟨1, 0, 1, 1⟩⟩

def hingeTriangles (r : PlaquetteRefinement) : List (GridPoint2 × GridPoint2 × GridPoint2) :=
  [(r.center, sqV0, sqV1), (r.center, sqV1, sqV2),
   (r.center, sqV2, sqV3), (r.center, sqV3, sqV0)]

def twiceTriangleArea (t : GridPoint2 × GridPoint2 × GridPoint2) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

def coarseRim : QuadDefects4 := ⟨2, 2, 2, 2⟩

def faceDefects (r : PlaquetteRefinement) : QuadDefects4 :=
  let s := r.spoke
  ⟨s.q0 + coarseRim.q0 - s.q1, s.q1 + coarseRim.q1 - s.q2,
   s.q2 + coarseRim.q2 - s.q3, s.q3 + coarseRim.q3 - s.q0⟩

def turnClass32 (ticks : Int) : Int := ticks % 32

def linearTwiceAreaSum (r : PlaquetteRefinement) : Int :=
  ((hingeTriangles r).map twiceTriangleArea).sum

structure ReggeRefinementState where
  refine : PlaquetteRefinement
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  sqLinks : ReggeSqLinkPres
  deriving DecidableEq

def stateRA : ReggeRefinementState where
  refine := refinementRA
  conn := piStarFlat.conn
  recombPhase := piStarFlat.recombPhase
  sqLinks := flatHexStarRegge

def stateRB : ReggeRefinementState where
  refine := refinementRB
  conn := piStarFlat.conn
  recombPhase := piStarFlat.recombPhase
  sqLinks := flatHexStarRegge

structure CoarseState where
  loopHolonomy : Int
  loopDefect : Int
  linearArea2 : Int
  cutSkeleton : GraphCutPresentation
  deriving DecidableEq

def coarseProject (R : ReggeRefinementState) : CoarseState :=
  let d := (faceDefects R.refine).total
  ⟨turnClass32 d, d, linearTwiceAreaSum R.refine, reggeToCutTranslation.map R.sqLinks⟩

def capDefect : Int := -coarseRim.total

def bianchiResidual (R : ReggeRefinementState) : Int :=
  (coarseProject R).loopDefect + capDefect

def RefinementBianchi (R : ReggeRefinementState) : Prop :=
  bianchiResidual R = 0 ∧ turnClass32 (bianchiResidual R) = 0

def E_bare (R : ReggeRefinementState) : Int :=
  let q := faceDefects R.refine
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

abbrev RegulatorTerms := ReggeRefinementState → Int

def E_reg (terms : RegulatorTerms) (R : ReggeRefinementState) : Int :=
  E_bare R + terms R

def regulatorWitness : RegulatorTerms :=
  fun R => if R.refine.center.y = 1 then -2 else 0

def renormFin2Map : TranslationMap (Fin 2) CoarseState where
  map
    | ⟨0, _⟩ => coarseProject stateRA
    | ⟨1, _⟩ => coarseProject stateRB

def renormFin2Bare : Fin 2 → Int
  | ⟨0, _⟩ => E_bare stateRA
  | ⟨1, _⟩ => E_bare stateRB

-- ============================================================================
-- 2. Headline `M6` Renormalization Gate Theorem (`16 < 18`)
-- ============================================================================

theorem m6_renorm_uv_regulator :
    (hingeTriangles stateRA.refine).map twiceTriangleArea = [8, 8, 8, 8] ∧
    (hingeTriangles stateRB.refine).map twiceTriangleArea = [4, 8, 12, 8] ∧
    coarseProject stateRA = coarseProject stateRB ∧
    RefinementBianchi stateRA ∧
    RefinementBianchi stateRB ∧
    E_bare stateRA = 16 ∧
    E_bare stateRB = 18 ∧
    ¬ FactorsThrough ⟨coarseProject⟩ E_bare ∧
    ¬ Descends renormFin2Map.map renormFin2Bare ∧
    (∀ terms : RegulatorTerms, E_reg terms stateRA = E_reg terms stateRB ↔ terms stateRA = 2 + terms stateRB) ∧
    E_reg regulatorWitness stateRA = E_reg regulatorWitness stateRB ∧
    (∀ f : CoarseState → Int,
      E_reg (fun r => f (coarseProject r)) stateRA ≠
        E_reg (fun r => f (coarseProject r)) stateRB) ∧
    Nonempty (translationCompleteSystem (TranslationMap.mk coreTraceFin2) coreReadoutFin2).ObstructionWitness := by
  have ha : E_bare stateRA = 16 := by decide
  have hb : E_bare stateRB = 18 := by decide
  have hc : coarseProject stateRA = coarseProject stateRB := by decide
  have hCol : TranslationCollision ⟨coarseProject⟩ E_bare := ⟨stateRA, stateRB, hc, by decide⟩
  have hColFin2 : TranslationCollision renormFin2Map renormFin2Bare :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, by decide⟩
  have peel : ∀ z : Int, (-16 : Int) + (16 + z) = z := fun z => by omega
  refine ⟨by decide, by decide, hc, ?_, ?_, ha, hb,
    collision_refutes_factorsThrough _ _ hCol, ?_, ?_, by decide, ?_,
    chalmers_core_bridge_obstruction_witness.2.2.1⟩
  · unfold RefinementBianchi; decide
  · unfold RefinementBianchi; decide
  · intro hd
    exact (collision_refutes_factorsThrough _ _ hColFin2)
      ((finite_translation_factors_iff_descends renormFin2Map renormFin2Bare).mpr hd)
  · intro terms
    dsimp [E_reg]
    rw [ha, hb]
    constructor
    · intro h
      have hs : 16 + terms stateRA = 16 + (2 + terms stateRB) := by omega
      omega
    · intro h
      omega
  · intro f hEq
    dsimp [E_reg] at hEq
    rw [ha, hb, hc] at hEq
    omega

-- ============================================================================
-- 3. Shape Regularity Dichotomy, `TriSqLinks`, & `F-02` Shadow Gate
-- ============================================================================

theorem hostile_drop_shape_regularity_refinement_dichotomy
    (N_tc N_sl N_hem : Nat)
    (hTc : 3 ≤ N_tc) (hSl : 64 ≤ N_sl) (hHem : 12 ≤ N_hem)
    (A_lat D_pos D_neg D_eq : Q)
    (hSum : natToQ (schwarzLanternTriangleCount N_sl) * (1 / (16 * (natToQ N_sl * natToQ N_sl * natToQ N_sl))) ≤ A_lat)
    (hsym : D_pos = D_neg) (hgb : D_pos + D_neg + D_eq = 2)
    (hzLo : 1 / (4 * natToQ N_hem) ≤ D_eq / 2)
    (hzHi : D_eq / 2 ≤ 6 / natToQ N_hem) :
    ((1 / 2 : Q) * (1 / 2)) / ((3 * (1 / 3)) * (3 * (1 / 3)) * torusFaceAreaSq N_tc) =
      4 * (natToQ N_tc * natToQ N_tc * natToQ N_tc * natToQ N_tc) / 3 ∧
    ((1 : FullTurn) - 3 * (1 / 6)) + 3 * (1 - 7 * (1 / 6)) = 0 ∧
    natToQ N_sl / 4 ≤ A_lat ∧
    1 / (4 * natToQ N_hem) ≤ (D_pos + D_eq) - 1 ∧
    (D_pos + D_eq) - 1 ≤ 6 / natToQ N_hem := by
  refine ⟨torus_cap_apex_curvature_blowup N_tc hTc,
    torus_cap_global_deficit_zero.2.2.2,
    (schwarzLantern_area_ge_quarter_N N_sl (by omega) A_lat hSum).2,
    (hemisphere_two_sided_discrepancy N_hem hHem D_pos D_neg D_eq hsym hgb hzLo hzHi).1,
    (hemisphere_two_sided_discrepancy N_hem hHem D_pos D_neg D_eq hsym hgb hzLo hzHi).2⟩

theorem hostile_drop_triSqLinks_and_f02_shadow_gate (nBox : Nat) :
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧
    0 < sqAreaSubdivisionDefect (1 / 2) 4 ∧
    8 * volumeDenominator nBox = volumeDenominator (nBox + 1) ∧
    (projectSR bareShadowTerms piStarFlat).properTimeDiff = none ∧
    (projectGR bareShadowTerms piStarFlat).erasedLoop = none ∧
    (projectGR bareShadowTerms piStarFlat).assignedHolonomy = none ∧
    (projectGR bareShadowTerms piStarFlat).detectorPPlusNum4 = none :=
  ⟨regge_to_cut_hex_star_collision_refutes_descent.2.1,
   regge_to_cut_hex_star_collision_refutes_descent.2.2.2.2.2,
   (sq_area_subdivision_defect_pos (1 / 2) 4 (by decide) (by decide)).1,
   volume_conservation nBox,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.2.1,
   (core_bare_shadow_terms_zero_leak piStarFlat).2.2.2.2.2.1⟩

#print axioms m6_renorm_uv_regulator
#print axioms hostile_drop_shape_regularity_refinement_dichotomy
#print axioms hostile_drop_triSqLinks_and_f02_shadow_gate

end WitnessedDifference.ReggeRenormalizationGate
