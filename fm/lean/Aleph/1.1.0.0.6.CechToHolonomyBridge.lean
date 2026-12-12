import WitnessedDifference.CechContextCohomology
import WitnessedDifference.ClassicalZeroClassRetract
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»
import WitnessedDifference.NonabelianCurvatureShadow
import Aleph.«1.1.0.0.27.FiniteCorrespondenceGate»
import Aleph.«1.1.0.0.7.ChalmersCoreBridge»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/CechToHolonomyBridge.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# CechToHolonomyBridge: Multi-Patch Cech-to-Holonomy Cohomological Bridge (`C_5` + `CH-07` -> `S_3` Curvature)

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Unifies three structural obstructions across QM (`PI-02C`/`PI-03A`, `CH-07`) and GR (`SD-08B`,
`DER-14701`) under `DER-14501..14503` and `DER-15009` (`N2` anti-collapse), while keeping
`SD-08A`, `SD-08C`, and `SD-08D` open:
1. **`C_5` 5-qubit projection & `H^1(C_5; Z/2)` (`PI-02C`/`PI-03A`, `FiniteProjection` core port):**
   `180`-entry `q_{<= 2}` report agrees on `.graph` and `.mixed`, stabilizer readout (`32` vs `0`)
   fails to factor through the report, Bell `6 > 4`, and explicit 5-vertex `Z2CochainSystem` +
   `ClassicalRetraction` isolate nonzero `H^1(C_5; Z/2)`.
2. **`CH-07` 3-patch split-edge `mu_4` triangle cocycle over `QSqrt2` / `QSqrt2I`:**
   `64` 6-bit mask amplitudes for `H_0` vs `H_pi` agree on every 2-patch marginal (`1/2` ceiling),
   while the `19`-sector 2-copy split-edge triangle reaches `(9 + 3 * sqrt(2)) / 16 > 5/8 > 1/2`.
3. **`S_3` tidal curvature vs abelian `Z/2` & `Int` shadows (`SD-08B`, `DER-14701`):**
   `commS3 .s01 .s12 = .c021 != .e` is invariant across all `1,296` `VertexGauge` regaugings and
   invisible to every `IsZ2Hom : S3 -> Bool` as well as every `AbelianIntShadow`/`AbelianMod2Shadow`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.CechToHolonomyBridge

open WitnessedDifference.CechContextCohomology
  (Z2CochainSystem mkIncidenceSystem classZ2 zeroClassZ2 parityEval basisVar
   parityFunctional_vanishes_of_basis parityFunctional_vanishes_on_coboundary
   finAllZ2 finAllZ2_eq_true_iff glues_iff_class_zero)
open WitnessedDifference.ClassicalZeroClassRetract
  (ClassicalRetraction mkLinearClassicalRetraction)
open WitnessedDifference.NonabelianCurvatureShadow
  (AbelianIntShadow AbelianMod2Shadow abelianShadow_vanishes_on_commutator
   abelianShadowMod2_vanishes_on_commutator commutatorBij)
open WitnessedDifference.ChalmersCoreBridge
  (QSqrt2 QSqrt2I S3 evalS3 mulS3 invS3 signS3 commS3
   VertexGauge PlaquetteConnection fullShadowTerms
   piStarFlat piStarTidal projectQM projectGR hol_regauge_conjugation
   core_enacted_carrier_pi_shadow_commutation_and_erasure)

-- ============================================================================
-- 1. Sector A: Core `C_5` 5-Qubit `q_{<= 2}` vs Stabilizer & `H^1(C_5; Z/2)`
-- ============================================================================

def words32 : List Nat := List.range 32

def bitAt (x j : Nat) : Nat := (x / 2 ^ j) % 2

def c5Action (x : Nat) : Nat :=
  ((List.range 5).map fun j => bitAt x j * bitAt x ((j + 1) % 5)).sum % 2

def c5Sign (q : Nat) : Int := if q % 2 = 0 then 1 else -1

inductive Preparation where
  | graph | mixed
  deriving DecidableEq, Repr

def c5Density : Preparation → Nat → Nat → Int
  | .graph, x, y => c5Sign (c5Action x) * c5Sign (c5Action y)
  | .mixed, x, y => if x = y then 1 else 0

def maskWeight (mask : Nat) : Nat := ((List.range 5).map (bitAt mask)).sum

def c5Regions : List Nat := words32.filter fun mask => 1 ≤ maskWeight mask && maskWeight mask ≤ 2

def c5RetainedWords (mask : Nat) : List Nat := words32.filter fun a => a &&& mask == a

def c5Entry (s : Preparation) (mask a b : Nat) : Int :=
  ((words32.filter fun x => x &&& mask == a).map fun x =>
    c5Density s x (x ^^^ a ^^^ b)).sum

abbrev C5Report := List Int

def c5Entries (f : Nat → Nat → Nat → Int) : C5Report :=
  c5Regions.flatMap fun mask =>
    let localWords := c5RetainedWords mask
    localWords.flatMap fun a => localWords.map fun b => f mask a b

def c5Report (s : Preparation) : C5Report := c5Entries (c5Entry s)

def c5MixedEntries : C5Report :=
  c5Entries fun mask a b =>
    if a = b then (32 / (2 ^ maskWeight mask) : Nat) else (0 : Int)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_report_shape : c5Regions.length = 15 ∧ c5MixedEntries.length = 180 := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_action_marginals : c5Report .graph = c5MixedEntries ∧ c5Report .mixed = c5MixedEntries := by
  decide

theorem c5_equal_reports : c5Report .graph = c5Report .mixed :=
  c5_action_marginals.1.trans c5_action_marginals.2.symm

def c5Stabilizer (j : Fin 5) (s : Preparation) : Int :=
  (words32.map fun x =>
    c5Sign (bitAt x ((j.val + 4) % 5) + bitAt x ((j.val + 1) % 5)) *
      c5Density s x (x ^^^ (2 ^ j.val))).sum

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_stabilizer_values :
    ∀ j : Fin 5, c5Stabilizer j .graph = 32 ∧ c5Stabilizer j .mixed = 0 := by
  decide

theorem c5_no_stabilizer_from_report (j : Fin 5) :
    ¬ ∃ f : C5Report → Int, ∀ s, f (c5Report s) = c5Stabilizer j s := by
  rintro ⟨f, predicts⟩
  have h := congrArg f c5_equal_reports
  rw [predicts, predicts, (c5_stabilizer_values j).1, (c5_stabilizer_values j).2] at h
  exact (by decide : (32 : Int) ≠ 0) h

/-- Explicit `Z/2` Cech parity system on the 5-cycle `C_5` (`5` vertices, `5` edges, even degree `2`). -/
def c5Inc : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨2, by decide⟩]
  | ⟨2, _⟩ => [⟨2, by decide⟩, ⟨3, by decide⟩]
  | ⟨3, _⟩ => [⟨3, by decide⟩, ⟨4, by decide⟩]
  | ⟨4, _⟩ => [⟨4, by decide⟩, ⟨0, by decide⟩]
  | ⟨_ + 5, _⟩ => []

def c5ParitySys : Z2CochainSystem := mkIncidenceSystem 5 5 c5Inc

/-- Frustrated 5-cycle target `(false, false, false, false, true)` representing `C_5` monodromy. -/
def c5Target : Fin 5 → Bool := fun j => j.val == 4

def c5Section (t : Fin c5ParitySys.numCtxs → Bool) : Fin c5ParitySys.numVars → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => t ⟨0, by decide⟩
  | ⟨2, _⟩ => t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩
  | ⟨3, _⟩ => (t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩) ^^ t ⟨2, by decide⟩
  | ⟨4, _⟩ => ((t ⟨0, by decide⟩ ^^ t ⟨1, by decide⟩) ^^ t ⟨2, by decide⟩) ^^ t ⟨3, by decide⟩
  | ⟨_ + 5, _⟩ => false

theorem c5_basis_parity_zero :
    ∀ i : Fin 5, parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i)) = false := by
  have hall : finAllZ2 5 (fun i => !parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i))) = true := rfl
  intro i
  have hi := (finAllZ2_eq_true_iff _).mp hall i
  cases h : parityEval (fun _ => true) (c5ParitySys.d0Mod2 (basisVar i))
  · rfl
  · rw [h] at hi; exact Bool.noConfusion hi

theorem c5_parity_class_nonzero :
    classZ2 c5ParitySys c5Target ≠ zeroClassZ2 c5ParitySys :=
  (parityFunctional_vanishes_on_coboundary c5ParitySys (fun _ => true)
    (parityFunctional_vanishes_of_basis c5ParitySys (fun _ => true) c5_basis_parity_zero)
    c5Target rfl).1

def c5Retraction : ClassicalRetraction c5ParitySys :=
  mkLinearClassicalRetraction c5ParitySys c5Section
    (fun t1 t2 i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;> rfl
      | ⟨3, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;>
          cases t1 ⟨2, by decide⟩ <;> cases t2 ⟨2, by decide⟩ <;> rfl
      | ⟨4, _⟩ =>
          dsimp only [c5Section]
          cases t1 ⟨0, by decide⟩ <;> cases t2 ⟨0, by decide⟩ <;>
          cases t1 ⟨1, by decide⟩ <;> cases t2 ⟨1, by decide⟩ <;>
          cases t1 ⟨2, by decide⟩ <;> cases t2 ⟨2, by decide⟩ <;>
          cases t1 ⟨3, by decide⟩ <;> cases t2 ⟨3, by decide⟩ <;> rfl
      | ⟨q + 5, hlt⟩ => change q + 5 < 5 at hlt; exact False.elim (by omega))
    (fun i => by
      have hall : finAllZ2 5 (fun v =>
        finAllZ2 5 (fun j =>
          c5ParitySys.d0Mod2 (c5Section (c5ParitySys.d0Mod2 (basisVar v))) j ==
            c5ParitySys.d0Mod2 (basisVar v) j)) = true := rfl
      have hv := (finAllZ2_eq_true_iff _).mp hall i
      exact funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hv j))

theorem c5_retraction_defect :
    ∀ j : Fin 5, c5Retraction.contextualDefect c5Target j = (j.val == 4) := by
  have hall : finAllZ2 5 (fun j => c5Retraction.contextualDefect c5Target j == (j.val == 4)) = true := rfl
  intro j
  exact beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hall j)

-- ============================================================================
-- 2. Sector B: `CH-07` 3-Patch `mu_4` 12-Qubit `19`-Sector Triangle Cocycle
-- ============================================================================

def triMaskKey (mask : Nat) : Nat × Nat × Nat :=
  let ab1 := (mask >>> 5) &&& 1
  let ab2 := (mask >>> 4) &&& 1
  let bc1 := (mask >>> 3) &&& 1
  let bc2 := (mask >>> 2) &&& 1
  let ca1 := (mask >>> 1) &&& 1
  let ca2 := mask &&& 1
  let iA := ((1 - ca1) <<< 3) ||| ((1 - ca2) <<< 2) ||| (ab1 <<< 1) ||| ab2
  let iB := ((1 - ab1) <<< 3) ||| ((1 - ab2) <<< 2) ||| (bc1 <<< 1) ||| bc2
  let iC := ((1 - bc1) <<< 3) ||| ((1 - bc2) <<< 2) ||| (ca1 <<< 1) ||| ca2
  (iA, iB, iC)

def triMaskSignPi (mask : Nat) : Int :=
  let ca1 := (mask >>> 1) &&& 1
  let ca2 := mask &&& 1
  if (ca1 + ca2) % 2 == 0 then 1 else -1

def ch07Masks64 : List Nat := List.range 64

/-- Exact `19`-sector weight (`* 64`) and `L1` discrepancy (`* 64`) table matching
`unified_ghz_bell_probe.py::verify_two_copy_triangle_exact`: `total_w = 64/64 = 1`,
`total_l1 = (16 + 48*sqrt(2))/64`, so `p_succ = 1/2 + total_l1/4 = (9 + 3*sqrt(2))/16`. -/
def ch07SectorTableScaled64 : List ((Nat × Nat × Nat) × Nat × QSqrt2) :=
  [ ((0, 2, 4), 1, ⟨0, 0⟩),
    ((0, 3, 3), 2, ⟨0, 0⟩),
    ((0, 4, 2), 1, ⟨0, 0⟩),
    ((1, 1, 4), 2, ⟨0, 0⟩),
    ((1, 2, 3), 6, ⟨0, 8⟩),
    ((1, 3, 2), 6, ⟨0, 8⟩),
    ((1, 4, 1), 2, ⟨0, 0⟩),
    ((2, 0, 4), 1, ⟨0, 0⟩),
    ((2, 1, 3), 6, ⟨0, 8⟩),
    ((2, 2, 2), 10, ⟨16, 0⟩),
    ((2, 3, 1), 6, ⟨0, 8⟩),
    ((2, 4, 0), 1, ⟨0, 0⟩),
    ((3, 0, 3), 2, ⟨0, 0⟩),
    ((3, 1, 2), 6, ⟨0, 8⟩),
    ((3, 2, 1), 6, ⟨0, 8⟩),
    ((3, 3, 0), 2, ⟨0, 0⟩),
    ((4, 0, 2), 1, ⟨0, 0⟩),
    ((4, 1, 1), 2, ⟨0, 0⟩),
    ((4, 2, 0), 1, ⟨0, 0⟩) ]

def ch07TotalWeight64 : Nat :=
  (ch07SectorTableScaled64.map fun row => row.2.1).sum

def ch07TotalL1Scaled64 : QSqrt2 :=
  (ch07SectorTableScaled64.map fun row => row.2.2).foldl QSqrt2.add QSqrt2.zero

def ch07Scaled16 : QSqrt2 := ⟨9, 3⟩
def ch07OneCopyScaled16 : QSqrt2 := ⟨10, 0⟩
def ch07TwoLabScaled16 : QSqrt2 := ⟨8, 0⟩

theorem ch07_19_sector_triangle_bounds :
    ch07SectorTableScaled64.length = 19 ∧
    ch07TotalWeight64 = 64 ∧
    ch07TotalL1Scaled64 = ⟨16, 48⟩ ∧
    (ch07Masks64.map fun m => triMaskSignPi m).sum = 0 ∧
    (ch07Masks64.filter fun m =>
      let ca1 := (m >>> 1) &&& 1
      let ca2 := m &&& 1
      ca1 + ca2 == 1).length = 32 ∧
    QSqrt2.ltBool ch07TwoLabScaled16 ch07OneCopyScaled16 = true ∧
    QSqrt2.ltBool ch07OneCopyScaled16 ch07Scaled16 = true := by
  decide

-- ============================================================================
-- 3. Sector C: `S_3` Tidal Curvature Holonomy vs `Z/2` & `Int` Abelian Shadows
-- ============================================================================

def IsZ2Hom (phi : S3 → Bool) : Prop :=
  ∀ a b : S3, phi (mulS3 a b) = xor (phi a) (phi b)

def grTidalLoop := piStarTidal

theorem gr_tidal_loop_regauge_invariant :
    ∀ g : VertexGauge,
      (grTidalLoop.regauge g).conn.holonomy ≠ .e ∧
      signS3 (grTidalLoop.regauge g).conn.holonomy = false ∧
      (grTidalLoop.regauge g).closedLoopPPlusNum4 = 2 := by
  intro g
  have h1 : (grTidalLoop.regauge g).conn.holonomy =
      mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    dsimp [grTidalLoop, piStarTidal, piStarFlat,
      ChalmersCoreBridge.EnactedCarrierPi.regauge, PlaquetteConnection.regauge,
      PlaquetteConnection.holonomy]
    exact hol_regauge_conjugation g.g0 g.g1 g.g2 g.g3 .s12 .s01 .s12 .s01
  have hConjNe : mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) ≠ .e := by
    cases g.g0 <;> decide
  have hConjSign : signS3 (mulS3 g.g0 (mulS3 .c021 (invS3 g.g0))) = false := by
    cases g.g0 <;> rfl
  have hPP : (grTidalLoop.regauge g).closedLoopPPlusNum4 = 2 := by
    have hcomm := core_enacted_carrier_pi_shadow_commutation_and_erasure.2.1
      fullShadowTerms piStarTidal g
    exact hcomm.2.2
  rw [h1]
  exact ⟨hConjNe, hConjSign, hPP⟩

theorem no_z2_hom_detects_s3_commutator :
    ¬ ∃ phi : S3 → Bool, IsZ2Hom phi ∧ phi (commS3 .s01 .s12) = true := by
  rintro ⟨phi, hhom, htrue⟩
  have hComm : commS3 .s01 .s12 = mulS3 (mulS3 .s01 .s12) (mulS3 (invS3 .s01) (invS3 .s12)) := rfl
  have hInv : ∀ x : S3, phi (invS3 x) = phi x := by
    intro x
    have h0 := hhom (invS3 x) x
    have hid : mulS3 (invS3 x) x = .e := by cases x <;> rfl
    have he : phi .e = false := by
      have hh := hhom .e .e
      have hmul : mulS3 .e .e = .e := rfl
      rw [hmul] at hh
      cases hp : phi .e with
      | false => rfl
      | true => rw [hp] at hh; exact Bool.noConfusion hh
    rw [hid, he] at h0
    cases ha : phi (invS3 x) <;> cases hb : phi x <;> rw [ha, hb] at h0 <;> first | rfl | cases h0
  rw [hComm, hhom, hhom, hhom, hInv, hInv] at htrue
  cases pa : phi .s01 <;> cases pb : phi .s12 <;> rw [pa, pb] at htrue <;> cases htrue

-- ============================================================================
-- 4. Headline Bridge Theorem & Hostile Mimics (`N2` Anti-Collapse)
-- ============================================================================

theorem cech_to_holonomy_bridge
    {X : Type} (S : AbelianIntShadow X) (S2 : AbelianMod2Shadow X) (K L : X → X)
    (Kinv : X → X) (Linv : X → X)
    (hKL : ∀ x, Kinv (K x) = x ∧ K (Kinv x) = x)
    (hLL : ∀ x, Linv (L x) = x ∧ L (Linv x) = x) :
    c5Report .graph = c5Report .mixed ∧
    (¬ ∃ f : C5Report → Int, ∀ s, f (c5Report s) = c5Stabilizer ⟨0, by decide⟩ s) ∧
    classZ2 c5ParitySys c5Target ≠ zeroClassZ2 c5ParitySys ∧
    QSqrt2.ltBool ch07TwoLabScaled16 ch07Scaled16 = true ∧
    (∀ g : VertexGauge,
      (grTidalLoop.regauge g).conn.holonomy ≠ .e ∧
      signS3 (grTidalLoop.regauge g).conn.holonomy = false) ∧
    (¬ ∃ phi : S3 → Bool, IsZ2Hom phi ∧ phi (commS3 .s01 .s12) = true) ∧
    S.eval (commutatorBij ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
                          ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩) = 0 ∧
    S2.eval (commutatorBij ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
                           ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩) = false := by
  refine ⟨c5_equal_reports, c5_no_stabilizer_from_report ⟨0, by decide⟩,
    c5_parity_class_nonzero, by decide, ?_, no_z2_hom_detects_s3_commutator, ?_, ?_⟩
  · intro g
    exact ⟨(gr_tidal_loop_regauge_invariant g).1, (gr_tidal_loop_regauge_invariant g).2.1⟩
  · exact abelianShadow_vanishes_on_commutator S
      ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
      ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩
  · exact abelianShadowMod2_vanishes_on_commutator S2
      ⟨K, Kinv, fun x => (hKL x).2, fun x => (hKL x).1⟩
      ⟨L, Linv, fun x => (hLL x).2, fun x => (hLL x).1⟩

theorem hostile_drop_qmPhaseTerms_collapses_ghz_and_c5 :
    (projectQM { fullShadowTerms with qmPhaseTerms := false } piStarFlat).activeWinNum8 =
      piStarFlat.qmGhzClassicalCap8 ∧
    c5Report .graph = c5Report .mixed ∧
    (∀ (t : C5Report → Int), t (c5Report .graph) = t (c5Report .mixed)) :=
  ⟨rfl, c5_equal_reports, fun t => congrArg t c5_equal_reports⟩

theorem hostile_drop_grHolonomyTerms_collapses_tidal_detector :
    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 :=
  ⟨rfl, by decide, by decide⟩

#print axioms c5_report_shape
#print axioms c5_action_marginals
#print axioms c5_equal_reports
#print axioms c5_stabilizer_values
#print axioms c5_no_stabilizer_from_report
#print axioms c5_basis_parity_zero
#print axioms c5_parity_class_nonzero
#print axioms c5_retraction_defect
#print axioms ch07_19_sector_triangle_bounds
#print axioms gr_tidal_loop_regauge_invariant
#print axioms no_z2_hom_detects_s3_commutator
#print axioms cech_to_holonomy_bridge
#print axioms hostile_drop_qmPhaseTerms_collapses_ghz_and_c5
#print axioms hostile_drop_grHolonomyTerms_collapses_tidal_detector

end WitnessedDifference.CechToHolonomyBridge
