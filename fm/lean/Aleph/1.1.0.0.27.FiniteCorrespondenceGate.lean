import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»
import WitnessedDifference.NonabelianCurvatureShadow
import Aleph.«1.1.0.0.28.FiniteHermitianization»
import Aleph.Sciences.Relativity.HappyMincut

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FiniteCorrespondenceGate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# FiniteCorrespondenceGate: Gate 0 (`H_correspondence`, `DER-15009`) — finite translation maps, witness transport, and exact collision obstructions

Layer: formal finite distinction, translation-descent criteria, and explicit algebraic collision
countermodels over Lean 4.33.0 core (`S0_lean_core_host`, dependencies strictly within
`{propext, Quot.sound}`). Nothing here claims continuum differential geometry, dynamical Regge or
Einstein equations, or an AdS/CFT duality.

Context (Hypothesis H campaign `v4`, Gate 0 / `H_correspondence`, `DER-15009`):
Before scaling refinement, Lorentz, bridge, or engine-transfer tests, Gate 0 applies
`Reasoning.ReportDescent` (`DER-13002`), `Reasoning.ReportClosure` (`DER-13004`), and
`WitnessedDifference.LocalGlobalObstructionSchema` (`DER-14502`) directly to candidate finite
translations across quantum mechanics (`DER-14600..14603`), Regge / frame geometry
(`DER-14700..14703`, `DER-12703`), and reasoning (`DER-13002..13004`):

1. **Finite translation maps, witness transport, and collision obstructions:**
   - `TranslationMap A B`, `PreservesDistinction`, `FactorsThrough`, and `TranslationCollision`
     turn the unification question into an exact fibre-constancy / report-descent check.
   - On finite carriers `Fin n`, `finite_translation_factors_iff_no_collision` and
     `translationCompleteSystem` instantiate `CompleteLocalGlobalSystem` constructively with
     `ReportDescent.findVal` (zero `Classical.choice`).
   - `SystemTranslation S1 S2` packages bidirectional global-section and obstruction-witness
     transport between `LocalGlobalSystem` instances; `no_systemTranslation_obstructed_to_gluing`
     refutes any obstruction-preserving translation from an obstructed system to a gluing one.

2. **Positive shared-schema layer (`LocalGlobalObstructionSchema`, `DER-14502`):**
   - On the coarse local-vs-global obstruction layer, explicit `SystemTranslation` maps link the
     obstructed reasoning system (`r12 0`, `DER-13004`), obstructed Mermin-Peres `Z/2`
     contextuality (`DER-116` / `DER-14603`), and obstructed 4-site square gauge holonomy
     (`DER-361`), and link their unobstructed positive controls (`r12` and `mpEvenTarget`).
   - Simultaneously, `binary_status_translation_collides_on_domain_tag` exhibits an explicit
     collision witness showing that the binary obstruction status forgets which carrier and
     operation generated the obstruction.

3. **Collision Family 1 — nonabelian frame curvature vs abelian `Int` / `Z/2` shadows (`DER-14701`):**
   - Anchored directly on `WitnessedDifference.NonabelianCurvatureShadow` (`17dab78b`, Stage 7),
     for EVERY `S : AbelianIntShadow` and `S2 : AbelianMod2Shadow`, the joint abelian shadow
     translation `(S.eval loop, S2.eval loop, classOf shadowCochain)` collides on:
     - `flatSquareFrame (Fin 5)` vs `squareCommutatorFrame swap01Bij z5WitnessBij` (`0 ≠ 1`),
     - `flatSquareFrame (Fin 5)` vs `squareCommutatorFrame affineFlip01Bij z5WitnessBij` (`0 ≠ 4`),
     - `flatSquareFrame V4` vs `squareCommutatorFrame fold01Bij fold02Bij` (`0 ≠ -1`),
     - and on `twoGenBouquetGraph` (`b_1 = 2`), where every `Cochain1 2` tallies `0` around
       `bouquetCommutatorWalk`.
   - `no_systemTranslation_nonabelian_to_abelian_shadow` refutes any `SystemTranslation` from
     either curved commutator frame system to its abelian `H1Class` shadow system.

4. **Collision Family 2 — finite Regge-to-cut correspondence `F` (`TFQM@8938928218` port):**
   - Ports the core-compatible algebraic non-equivalence fences of
     `theory_of_finite_quantum_mechanics@8938928218:lean4/AdsReggeAreaRtGap.lean` to Lean 4.33.0
     core over `FiniteHermitianization.Q` and `BlackHoles.HappyMincut` (zero Mathlib):
     - `simplicial_regge_vs_happy_network_carrier_counts`,
     - `happy_mincut_value_distribution_380` (`(50, 90, 110, 100, 30)` across all `380` intervals),
     - `no_uniform_hinge_to_bond_unit_dictionary` (`1/4` vs `3/4`),
     - squared-area subdivision collapse vs linear invariance,
     - `regge_action_linear_in_holonomy_defect`, `regge_curvature_variation_vs_happy_subregion_variation`,
       and `no_fixed_background_regge_function_matches_all_subregion_cuts`.
   - Defines `reggeToCutTranslation : TranslationMap ReggeSqLinkPres GraphCutPresentation` and
     constructs explicit admissible squared-link collision pairs (`flatHexStarRegge` vs
     `curvedRightHexStarRegge` on the `W_6` wheel; `orthogonalPentatopeRegge` vs
     `regularPentatopeRegge` on `Delta^4`; and `kappa = 0` vs `kappa = 1` holonomy defect) with
     identical combinatorial graph-cut presentations and distinct area, apex-angle dot, deficit,
     and Regge-action readouts.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.FiniteCorrespondenceGate

open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant findVal findVal_spec descends_of_fibre_constant
   fibre_constant_of_descends descends_iff_fibre_constant)
open OmegaCodex.Reasoning.ReportClosure
  (r12 a3 combined_reports)
open OmegaCodex.Reasoning.WalkHolonomy (Graph Walk)
open WitnessedDifference.LocalGlobalObstructionSchema
  (LocalGlobalSystem CompleteLocalGlobalSystem global_iff_obstruction_empty
   reasoningClosureInstance reasoningClosure_r12_separation
   contextualityInstance contextuality_benchmarks_in_schema
   gaugeHolonomyInstance gaugeHolonomy_xor_and_square_obstructions)
open WitnessedDifference.CechContextCohomology
  (mpSys mpTarget mpEvenTarget merminPeres_class_nonzero
   merminPeres_evenControl_glues_and_class_zero)
open WitnessedDifference.FamilyClosureNaturality (Bij boolEqObs negIso)
open WitnessedDifference.NaturalSectionHolonomy (flipFamily squareAdj)
open WitnessedDifference.GraphTallyCohomology
  (Cochain0 Cochain1 zeroCochain1 coboundary0 H1Class classOf zeroClass tallyWith)
open WitnessedDifference.NonabelianCurvatureShadow
  (bij_ext commutatorBij FrameGraph FrameGauge walkBij FlatFrameGraph
   flat_walkBij_potential AbelianIntShadow AbelianMod2Shadow
   abelianShadow_rfl abelianShadow_vanishes_on_commutator
   abelianShadowMod2_rfl abelianShadowMod2_vanishes_on_commutator
   shadowCochain squarePlaquetteGraph squareCommutatorFrame squareLoopWalk
   walkBij_squareCommutatorFrame shadowCochain_squareCommutatorFrame_h1_zero
   twoGenBouquetGraph twoGenBouquetFrame bouquetCommutatorWalk
   bouquet_commutator_walkBij_and_tally_zero
   swap01Bij affineFlip01Bij z5WitnessBij z5_commutator_nontrivial_invisible
   fold01Bij fold02Bij fold4_commutator_nontrivial_invisible)
open WitnessedDifference.FiniteGravityObstructions (V4 e4_0 e4_1 v4Neg)
open WitnessedDifference.FiniteHermitianization (Q RawRat)
open BlackHoles.HappyMincut (allIntervals380 intervalMincut)

/-! ## 1. Finite translation maps, witness transport, and collision obstructions -/

/-- A translation map from a source presentation carrier `A` to a target carrier `B`. -/
structure TranslationMap (A B : Type) where
  map : A → B

/-- A translation preserves every distinction made by `readout` when equal images force equal readouts. -/
def PreservesDistinction {A B V : Type} (T : TranslationMap A B) (readout : A → V) : Prop :=
  ∀ x y : A, T.map x = T.map y → readout x = readout y

/-- A readout factors through `T` when some target decoder recovers `readout` from `T.map`. -/
def FactorsThrough {A B V : Type} (T : TranslationMap A B) (readout : A → V) : Prop :=
  ∃ decode : B → V, ∀ x : A, decode (T.map x) = readout x

/-- Explicit finite collision witness: two inputs identified by `T` yet separated by `readout`. -/
structure TranslationCollision {A B V : Type} (T : TranslationMap A B) (readout : A → V) where
  left : A
  right : A
  same_image : T.map left = T.map right
  diff_readout : readout left ≠ readout right

/-- Any collision witness refutes distinction preservation. -/
theorem collision_refutes_preservesDistinction {A B V : Type}
    (T : TranslationMap A B) (readout : A → V)
    (c : TranslationCollision T readout) :
    ¬ PreservesDistinction T readout := by
  intro hpres
  exact c.diff_readout (hpres c.left c.right c.same_image)

/-- Factorization implies distinction preservation. -/
theorem factorsThrough_implies_preservesDistinction {A B V : Type}
    (T : TranslationMap A B) (readout : A → V)
    (hfac : FactorsThrough T readout) :
    PreservesDistinction T readout := by
  obtain ⟨decode, hdec⟩ := hfac
  intro x y hxy
  rw [← hdec x, ← hdec y, hxy]

/-- Any collision witness refutes factorization through the translation. -/
theorem collision_refutes_factorsThrough {A B V : Type}
    (T : TranslationMap A B) (readout : A → V)
    (c : TranslationCollision T readout) :
    ¬ FactorsThrough T readout := by
  intro hfac
  exact collision_refutes_preservesDistinction T readout c
    (factorsThrough_implies_preservesDistinction T readout hfac)

/-- On finite `Fin n` carriers, `FactorsThrough` coincides with `ReportDescent.Descends`. -/
theorem finite_translation_factors_iff_descends {n : Nat} {K : Type} [DecidableEq K]
    (T : TranslationMap (Fin n) K) (readout : Fin n → Int) :
    FactorsThrough T readout ↔ Descends T.map readout := by
  constructor
  · rintro ⟨decode, hdec⟩
    exact ⟨decode, fun x => (hdec x).symm⟩
  · rintro ⟨abar, habar⟩
    exact ⟨abar, fun x => (habar x).symm⟩

/-- On finite `Fin n` carriers, `PreservesDistinction` coincides with `ReportDescent.FibreConstant`. -/
theorem finite_translation_preserves_iff_fibre_constant {n : Nat} {K : Type} [DecidableEq K]
    (T : TranslationMap (Fin n) K) (readout : Fin n → Int) :
    PreservesDistinction T readout ↔ FibreConstant T.map readout :=
  Iff.rfl

/-- Constructive Gate 0 descent criterion on `Fin n`: a readout factors through `T` if and only
if no `TranslationCollision` witness exists (zero `Classical.choice`). -/
theorem finite_translation_factors_iff_no_collision {n : Nat} {K : Type} [DecidableEq K]
    (T : TranslationMap (Fin n) K) (readout : Fin n → Int) :
    FactorsThrough T readout ↔ ¬ Nonempty (TranslationCollision T readout) := by
  constructor
  · rintro hfac ⟨c⟩
    exact collision_refutes_factorsThrough T readout c hfac
  · intro hno
    rw [finite_translation_factors_iff_descends, descends_iff_fibre_constant]
    intro x y hxy
    by_cases hval : readout x = readout y
    · exact hval
    · exact False.elim (hno ⟨⟨x, y, hxy, hval⟩⟩)

/-- `CompleteLocalGlobalSystem` instance for Gate 0 finite translation descent on `Fin n`:
global sections are target decoders, and obstruction witnesses are `TranslationCollision` records. -/
def translationCompleteSystem {n : Nat} {K : Type} [DecidableEq K]
    (T : TranslationMap (Fin n) K) (readout : Fin n → Int) : CompleteLocalGlobalSystem where
  Idx := Fin n
  LocalSec x := { v : Int // v = readout x }
  GlobalSec := { decode : K → Int // ∀ x : Fin n, decode (T.map x) = readout x }
  restrict x g := ⟨g.val (T.map x), g.property x⟩
  ObstructionWitness := TranslationCollision T readout
  sound_obstruction := by
    rintro c ⟨⟨decode, hdec⟩⟩
    exact collision_refutes_factorsThrough T readout c ⟨decode, hdec⟩
  complete_gluing := by
    intro noCol
    have hc : FibreConstant T.map readout := by
      intro x y hxy
      by_cases hval : readout x = readout y
      · exact hval
      · exact (noCol ⟨x, y, hxy, hval⟩).elim
    exact ⟨⟨fun ρ => findVal T.map readout ρ n, fun x => findVal_spec T.map readout hc x n x.isLt⟩⟩

theorem translationCompleteSystem_global_iff_no_collision {n : Nat} {K : Type} [DecidableEq K]
    (T : TranslationMap (Fin n) K) (readout : Fin n → Int) :
    (translationCompleteSystem T readout).toLocalGlobalSystem.GlobalExists ↔
      ¬ Nonempty (TranslationCollision T readout) :=
  global_iff_obstruction_empty (translationCompleteSystem T readout)

/-- Witness-transport morphism between two `LocalGlobalSystem` presentations preserving both global
sections and obstruction witnesses. -/
structure SystemTranslation (S1 S2 : LocalGlobalSystem) where
  mapGlobal : S1.GlobalSec → S2.GlobalSec
  mapObstruction : S1.ObstructionWitness → S2.ObstructionWitness

theorem systemTranslation_preserves_global {S1 S2 : LocalGlobalSystem}
    (tr : SystemTranslation S1 S2) (hg : S1.GlobalExists) : S2.GlobalExists := by
  obtain ⟨g⟩ := hg
  exact ⟨tr.mapGlobal g⟩

theorem systemTranslation_preserves_obstructed {S1 S2 : LocalGlobalSystem}
    (tr : SystemTranslation S1 S2) (w : S1.ObstructionWitness) :
    Nonempty S2.ObstructionWitness ∧ ¬ S2.GlobalExists :=
  ⟨⟨tr.mapObstruction w⟩, S2.sound_obstruction (tr.mapObstruction w)⟩

/-- No obstruction-preserving `SystemTranslation` can map an obstructed system into a gluing one. -/
theorem no_systemTranslation_obstructed_to_gluing {S1 S2 : LocalGlobalSystem}
    (hobs : Nonempty S1.ObstructionWitness) (hgl : S2.GlobalExists) :
    ¬ Nonempty (SystemTranslation S1 S2) := by
  rintro ⟨tr⟩
  obtain ⟨w⟩ := hobs
  exact S2.sound_obstruction (tr.mapObstruction w) hgl

/-! ## 2. Positive shared-schema layer across reasoning, QM `Z/2` contextuality, and gauge holonomy -/

/-- Obstructed reasoning system `r12 0` (`DER-13004`). -/
abbrev reasoningObstructedSys : LocalGlobalSystem :=
  reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3

/-- Unobstructed combined reasoning system `r12` (`DER-13004`). -/
abbrev reasoningGluingSys : LocalGlobalSystem :=
  reasoningClosureInstance r12 a3

/-- Obstructed Mermin-Peres `Z/2` contextuality system (`DER-116`, `DER-14603`). -/
abbrev mpObstructedSys : LocalGlobalSystem :=
  contextualityInstance mpSys mpTarget

/-- Unobstructed even Mermin-Peres control (`DER-14501`, `DER-14603`). -/
abbrev mpGluingSys : LocalGlobalSystem :=
  contextualityInstance mpSys mpEvenTarget

/-- Obstructed 4-site square gauge holonomy system (`DER-361`, `DER-14502`). -/
abbrev squareGaugeObstructedSys : LocalGlobalSystem :=
  gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)

/-- Explicit obstruction witness on `reasoningObstructedSys`: residue pair `(0, 1)`. -/
def r12ResidueWitness : reasoningObstructedSys.ObstructionWitness :=
  ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), fun _ => rfl, by decide⟩

/-- Positive `SystemTranslation` from obstructed reasoning (`r12 0`) to obstructed Mermin-Peres. -/
def reasoningToMpObstructed : SystemTranslation reasoningObstructedSys mpObstructedSys where
  mapGlobal g := False.elim (reasoningObstructedSys.sound_obstruction r12ResidueWitness ⟨g⟩)
  mapObstruction _ := ⟨merminPeres_class_nonzero⟩

/-- Reverse `SystemTranslation` from obstructed Mermin-Peres to obstructed reasoning (`r12 0`). -/
def mpToReasoningObstructed : SystemTranslation mpObstructedSys reasoningObstructedSys where
  mapGlobal g := False.elim (mpObstructedSys.sound_obstruction ⟨merminPeres_class_nonzero⟩ ⟨g⟩)
  mapObstruction _ := r12ResidueWitness

/-- Positive `SystemTranslation` between gluing controls (`r12` -> `mpEvenTarget`). -/
def reasoningToMpGluing : SystemTranslation reasoningGluingSys mpGluingSys where
  mapGlobal _ := ⟨_, merminPeres_evenControl_glues_and_class_zero.1⟩
  mapObstruction w :=
    False.elim (reasoningGluingSys.sound_obstruction w reasoningClosure_r12_separation.2.2.2)

/-- Positive `SystemTranslation` from obstructed reasoning (`r12 0`) to obstructed square gauge holonomy. -/
def reasoningToSquareGaugeObstructed :
    SystemTranslation reasoningObstructedSys squareGaugeObstructedSys where
  mapGlobal g := False.elim (reasoningObstructedSys.sound_obstruction r12ResidueWitness ⟨g⟩)
  mapObstruction _ :=
    ⟨.c01, fun q => ⟨WitnessedDifference.NaturalSectionHolonomy.squareWalk boolEqObs negIso, by
      rw [WitnessedDifference.NaturalSectionHolonomy.squareWalk_transport boolEqObs negIso q]
      exact WitnessedDifference.FamilyClosureNaturality.negIso_moves q⟩⟩

/-- Shared-schema positive transport and obstructed-to-gluing separation across `DER-13004`,
`DER-116`/`DER-14603`, and `DER-361`. -/
theorem shared_schema_positive_and_boundary :
    Nonempty (SystemTranslation reasoningObstructedSys mpObstructedSys) ∧
    Nonempty (SystemTranslation mpObstructedSys reasoningObstructedSys) ∧
    Nonempty (SystemTranslation reasoningGluingSys mpGluingSys) ∧
    Nonempty (SystemTranslation reasoningObstructedSys squareGaugeObstructedSys) ∧
    ¬ Nonempty (SystemTranslation reasoningObstructedSys mpGluingSys) := by
  refine ⟨⟨reasoningToMpObstructed⟩, ⟨mpToReasoningObstructed⟩, ⟨reasoningToMpGluing⟩,
    ⟨reasoningToSquareGaugeObstructed⟩, ?_⟩
  exact no_systemTranslation_obstructed_to_gluing ⟨r12ResidueWitness⟩
    contextuality_benchmarks_in_schema.2.2.1

/-- Four benchmark systems indexed by `Fin 4`:
`0 = reasoning obstructed`, `1 = reasoning gluing`, `2 = QM Mermin-Peres obstructed`,
`3 = QM Mermin-Peres gluing`. -/
def fourSystemStatusMap : TranslationMap (Fin 4) Bool where
  map
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => false

def fourSystemStatusReadout : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

/-- Domain tag readout (`0` = reasoning report closure, `1` = QM `Z/2` contextuality). -/
def fourSystemDomainTag : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Coarse binary obstruction status factors through `fourSystemStatusMap`, whereas the domain-tag
readout collides on `(0, 2)` (`reasoningObstructedSys` vs `mpObstructedSys`). -/
theorem binary_status_translation_collides_on_domain_tag :
    FactorsThrough fourSystemStatusMap fourSystemStatusReadout ∧
    Nonempty (TranslationCollision fourSystemStatusMap fourSystemDomainTag) ∧
    ¬ FactorsThrough fourSystemStatusMap fourSystemDomainTag := by
  have hcol : TranslationCollision fourSystemStatusMap fourSystemDomainTag :=
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, by decide⟩
  refine ⟨⟨fun b => if b then 1 else 0, ?_⟩, ⟨hcol⟩,
    collision_refutes_factorsThrough _ _ hcol⟩
  intro x
  revert x
  decide

/-! ## 3. Collision Family 1: Nonabelian frame curvature vs abelian `Int` and `Z/2` shadows (`DER-14701`) -/

/-- Link-bijection connection on the fixed 4-link square plaquette `squarePlaquetteGraph`. -/
abbrev SquarePlaquetteConn (X : Type) : Type := Fin 4 → Bij X X

/-- Build the `FrameGraph 4 4 X` on `squarePlaquetteGraph` from link bijections `c`. -/
def mkSquareFrame {X : Type} (c : SquarePlaquetteConn X) : FrameGraph 4 4 X where
  graph := squarePlaquetteGraph
  stepBij := c

/-- Commutator connection `K, L, K⁻¹, L⁻¹` on `squarePlaquetteGraph`. -/
def squareCommutatorConn {X : Type} (K L : Bij X X) : SquarePlaquetteConn X
  | ⟨0, _⟩ => K
  | ⟨1, _⟩ => L
  | ⟨2, _⟩ => K.symm
  | ⟨3, _⟩ => L.symm

/-- Flat identity connection on `squarePlaquetteGraph`. -/
def flatSquareConn (X : Type) : SquarePlaquetteConn X :=
  squareCommutatorConn (Bij.rfl' X) (Bij.rfl' X)

/-- Flat identity frame connection on `squarePlaquetteGraph`. -/
def flatSquareFrame (X : Type) : FrameGraph 4 4 X :=
  squareCommutatorFrame (Bij.rfl' X) (Bij.rfl' X)

theorem flatSquareFrame_is_flat (X : Type) : FlatFrameGraph (flatSquareFrame X) := by
  refine ⟨fun _ => Bij.rfl' X, fun e => ?_⟩
  match e with
  | ⟨0, _⟩ => exact bij_ext fun _ => rfl
  | ⟨1, _⟩ => exact bij_ext fun _ => rfl
  | ⟨2, _⟩ => exact bij_ext fun _ => rfl
  | ⟨3, _⟩ => exact bij_ext fun _ => rfl
  | ⟨q + 4, hlt⟩ => exact False.elim (by omega)

theorem commutator_frame_not_flat {X : Type} (K L : Bij X X)
    (hne : commutatorBij K L ≠ Bij.rfl' X) :
    ¬ FlatFrameGraph (squareCommutatorFrame K L) := by
  rintro ⟨g, hg⟩
  have hloop := flat_walkBij_potential (squareCommutatorFrame K L) g hg squareLoopWalk
  rw [walkBij_squareCommutatorFrame] at hloop
  have hid : (g 0).symm.trans (g 0) = Bij.rfl' X := bij_ext fun x => (g 0).fwd_bwd x
  exact hne (hloop.trans hid)

/-- Joint abelian shadow translation mapping a square-plaquette connection `c : SquarePlaquetteConn X`
to its integer loop shadow, its `Z/2` parity loop shadow, and its Stage 5 `H1Class` shadow cochain. -/
def jointAbelianShadowMap {X : Type}
    (S : AbelianIntShadow X) (S2 : AbelianMod2Shadow X) :
    TranslationMap (SquarePlaquetteConn X) (Int × Bool × H1Class squarePlaquetteGraph) where
  map c :=
    (S.eval (walkBij (mkSquareFrame c) squareLoopWalk),
     S2.eval (walkBij (mkSquareFrame c) squareLoopWalk),
     classOf squarePlaquetteGraph (shadowCochain (mkSquareFrame c) S))

/-- Loop holonomy integer probe on `Fin 5`: image of element `0` around `squareLoopWalk`. -/
def z5LoopZeroProbe (c : SquarePlaquetteConn (Fin 5)) : Int :=
  ((walkBij (mkSquareFrame c) squareLoopWalk).fwd ⟨0, by decide⟩).val

/-- Loop holonomy integer probe on `V4`: `w`-coordinate of image of `e4_1` around `squareLoopWalk`. -/
def fold4LoopWProbe (c : SquarePlaquetteConn V4) : Int :=
  ((walkBij (mkSquareFrame c) squareLoopWalk).fwd e4_1).w

theorem jointAbelianShadowMap_on_commutator {X : Type}
    (S : AbelianIntShadow X) (S2 : AbelianMod2Shadow X) (K L : Bij X X) :
    (jointAbelianShadowMap S S2).map (squareCommutatorConn K L) =
      (0, false, zeroClass squarePlaquetteGraph) := by
  change (S.eval (walkBij (squareCommutatorFrame K L) squareLoopWalk),
      S2.eval (walkBij (squareCommutatorFrame K L) squareLoopWalk),
      classOf squarePlaquetteGraph (shadowCochain (squareCommutatorFrame K L) S)) =
    (0, false, zeroClass squarePlaquetteGraph)
  rw [walkBij_squareCommutatorFrame,
    abelianShadow_vanishes_on_commutator S K L,
    abelianShadowMod2_vanishes_on_commutator S2 K L,
    shadowCochain_squareCommutatorFrame_h1_zero K L S]

/-- Explicit collision witness (1a): `flatSquareConn (Fin 5)` and
`squareCommutatorConn swap01Bij z5WitnessBij` have identical joint `(Int, Z/2, H1Class)` abelian
shadow for EVERY `(S, S2)`, while `z5LoopZeroProbe` separates `0` from `1`. -/
def z5SwapShadowCollision (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    TranslationCollision (jointAbelianShadowMap S S2) z5LoopZeroProbe where
  left := flatSquareConn (Fin 5)
  right := squareCommutatorConn swap01Bij z5WitnessBij
  same_image := by
    unfold flatSquareConn
    rw [jointAbelianShadowMap_on_commutator, jointAbelianShadowMap_on_commutator]
  diff_readout := by
    unfold z5LoopZeroProbe flatSquareConn
    decide

theorem z5_swap_abelian_shadow_collision_refutes_descent
    (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    ¬ PreservesDistinction (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧
    ¬ FactorsThrough (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧
    FlatFrameGraph (flatSquareFrame (Fin 5)) ∧
    ¬ FlatFrameGraph (squareCommutatorFrame swap01Bij z5WitnessBij) := by
  exact ⟨collision_refutes_preservesDistinction _ _ (z5SwapShadowCollision S S2),
    collision_refutes_factorsThrough _ _ (z5SwapShadowCollision S S2),
    flatSquareFrame_is_flat (Fin 5),
    commutator_frame_not_flat swap01Bij z5WitnessBij z5_commutator_nontrivial_invisible.2.2.2.1⟩

/-- Explicit collision witness (1b): replacing `swap01Bij` by genuinely affine `affineFlip01Bij`
(`4 x + 1 mod 5`) still defeats EVERY `(S, S2)` abelian shadow (`0 ≠ 4`). -/
def z5AffineShadowCollision (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    TranslationCollision (jointAbelianShadowMap S S2) z5LoopZeroProbe where
  left := flatSquareConn (Fin 5)
  right := squareCommutatorConn affineFlip01Bij z5WitnessBij
  same_image := by
    unfold flatSquareConn
    rw [jointAbelianShadowMap_on_commutator, jointAbelianShadowMap_on_commutator]
  diff_readout := by
    unfold z5LoopZeroProbe flatSquareConn
    decide

theorem z5_affine_abelian_shadow_collision_refutes_descent
    (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    ¬ PreservesDistinction (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧
    ¬ FactorsThrough (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧
    ¬ FlatFrameGraph (squareCommutatorFrame affineFlip01Bij z5WitnessBij) := by
  exact ⟨collision_refutes_preservesDistinction _ _ (z5AffineShadowCollision S S2),
    collision_refutes_factorsThrough _ _ (z5AffineShadowCollision S S2),
    commutator_frame_not_flat affineFlip01Bij z5WitnessBij
      z5_commutator_nontrivial_invisible.2.2.2.2.1⟩

/-- Explicit collision witness (1c): 4D box-frame `foldTurn4` plaquette (`fold01Bij`, `fold02Bij`)
defeats EVERY `(S, S2)` abelian shadow on `V4` (`0 ≠ -1`). -/
def fold4ShadowCollision (S : AbelianIntShadow V4) (S2 : AbelianMod2Shadow V4) :
    TranslationCollision (jointAbelianShadowMap S S2) fold4LoopWProbe where
  left := flatSquareConn V4
  right := squareCommutatorConn fold01Bij fold02Bij
  same_image := by
    unfold flatSquareConn
    rw [jointAbelianShadowMap_on_commutator, jointAbelianShadowMap_on_commutator]
  diff_readout := by
    unfold fold4LoopWProbe flatSquareConn
    decide

theorem fold4_abelian_shadow_collision_refutes_descent
    (S : AbelianIntShadow V4) (S2 : AbelianMod2Shadow V4) :
    ¬ PreservesDistinction (jointAbelianShadowMap S S2) fold4LoopWProbe ∧
    ¬ FactorsThrough (jointAbelianShadowMap S S2) fold4LoopWProbe ∧
    FlatFrameGraph (flatSquareFrame V4) ∧
    ¬ FlatFrameGraph (squareCommutatorFrame fold01Bij fold02Bij) := by
  exact ⟨collision_refutes_preservesDistinction _ _ (fold4ShadowCollision S S2),
    collision_refutes_factorsThrough _ _ (fold4ShadowCollision S S2),
    flatSquareFrame_is_flat V4,
    commutator_frame_not_flat fold01Bij fold02Bij fold4_commutator_nontrivial_invisible.2.1⟩

/-- `LocalGlobalSystem` for nonabelian frame flatness: global sections are vertex gauges
trivializing every link bijection, and obstruction witnesses are nontrivial closed-loop holonomies. -/
def frameGraphLocalGlobalSystem {n m : Nat} {X : Type} (F : FrameGraph n m X) :
    LocalGlobalSystem where
  Idx := Fin m
  LocalSec e := { b : Bij X X // b = F.stepBij e }
  GlobalSec :=
    { g : FrameGauge n X // ∀ e : Fin m,
        F.stepBij e = (g (F.graph.src e)).symm.trans (g (F.graph.tgt e)) }
  restrict e g := ⟨(g.val (F.graph.src e)).symm.trans (g.val (F.graph.tgt e)), (g.property e).symm⟩
  ObstructionWitness := Σ u : Fin n, { p : Walk F.graph u u // walkBij F p ≠ Bij.rfl' X }
  sound_obstruction := by
    rintro ⟨u, ⟨p, hne⟩⟩ ⟨⟨g, hg⟩⟩
    have hpot := flat_walkBij_potential F g hg p
    have hid : (g u).symm.trans (g u) = Bij.rfl' X := bij_ext fun x => (g u).fwd_bwd x
    exact hne (hpot.trans hid)

private theorem cochain_class_zero_iff {n m : Nat} (G : Graph n m) (w : Cochain1 m) :
    (∃ φ : Cochain0 n, coboundary0 G φ = w) ↔ classOf G w = zeroClass G := by
  constructor
  · rintro ⟨φ, hφ⟩
    apply Quotient.sound
    refine ⟨φ, fun e => ?_⟩
    have he := congrFun hφ e
    simp only [zeroCochain1]
    omega
  · intro hzero
    obtain ⟨φ, hφ⟩ := Quotient.exact hzero
    refine ⟨φ, funext fun e => ?_⟩
    have he := hφ e
    simp only [zeroCochain1] at he
    omega

/-- `LocalGlobalSystem` for exactness of an integer 1-cochain `w` on `G`: global sections are
0-cochain potentials `φ` with `coboundary0 G φ = w`, and obstruction witnesses are nonzero `H1Class`
certificates. -/
def abelianCochainLocalGlobalSystem {n m : Nat} (G : Graph n m) (w : Cochain1 m) :
    LocalGlobalSystem where
  Idx := Fin m
  LocalSec e := { v : Int // v = w e }
  GlobalSec := { φ : Cochain0 n // coboundary0 G φ = w }
  restrict e φ := ⟨coboundary0 G φ.val e, congrFun φ.property e⟩
  ObstructionWitness := PLift (classOf G w ≠ zeroClass G)
  sound_obstruction := by
    rintro ⟨hne⟩ ⟨⟨φ, hφ⟩⟩
    exact hne ((cochain_class_zero_iff G w).mp ⟨φ, hφ⟩)

/-- No obstruction-preserving `SystemTranslation` maps either curved commutator frame system
(`Fin 5` or `V4`) into its abelian `Int` shadow cochain system on `squarePlaquetteGraph`. -/
theorem no_systemTranslation_nonabelian_to_abelian_shadow
    (S5 : AbelianIntShadow (Fin 5)) (S4 : AbelianIntShadow V4) :
    ¬ Nonempty (SystemTranslation
        (frameGraphLocalGlobalSystem (squareCommutatorFrame swap01Bij z5WitnessBij))
        (abelianCochainLocalGlobalSystem squarePlaquetteGraph
          (shadowCochain (squareCommutatorFrame swap01Bij z5WitnessBij) S5))) ∧
    ¬ Nonempty (SystemTranslation
        (frameGraphLocalGlobalSystem (squareCommutatorFrame fold01Bij fold02Bij))
        (abelianCochainLocalGlobalSystem squarePlaquetteGraph
          (shadowCochain (squareCommutatorFrame fold01Bij fold02Bij) S4))) := by
  constructor
  · apply no_systemTranslation_obstructed_to_gluing
    · refine ⟨⟨0, ⟨squareLoopWalk, ?_⟩⟩⟩
      rw [walkBij_squareCommutatorFrame]
      exact z5_commutator_nontrivial_invisible.2.2.2.1
    · have hzero := shadowCochain_squareCommutatorFrame_h1_zero swap01Bij z5WitnessBij S5
      obtain ⟨φ, hφ⟩ := (cochain_class_zero_iff squarePlaquetteGraph _).mpr hzero
      exact ⟨⟨φ, hφ⟩⟩
  · apply no_systemTranslation_obstructed_to_gluing
    · refine ⟨⟨0, ⟨squareLoopWalk, ?_⟩⟩⟩
      rw [walkBij_squareCommutatorFrame]
      exact fold4_commutator_nontrivial_invisible.2.1
    · have hzero := shadowCochain_squareCommutatorFrame_h1_zero fold01Bij fold02Bij S4
      obtain ⟨φ, hφ⟩ := (cochain_class_zero_iff squarePlaquetteGraph _).mpr hzero
      exact ⟨⟨φ, hφ⟩⟩

/-- Direct `Fin 2` `ReportDescent` and `CompleteLocalGlobalSystem` instantiation of the nonabelian
shadow collision (`0 ↦ flat`, `1 ↦ commutator`). -/
def z5Fin2Carrier : Fin 2 → SquarePlaquetteConn (Fin 5)
  | ⟨0, _⟩ => flatSquareConn (Fin 5)
  | ⟨1, _⟩ => squareCommutatorConn swap01Bij z5WitnessBij

def z5Fin2ShadowReport (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    TranslationMap (Fin 2) (Int × Bool) where
  map i :=
    (S.eval (walkBij (mkSquareFrame (z5Fin2Carrier i)) squareLoopWalk),
     S2.eval (walkBij (mkSquareFrame (z5Fin2Carrier i)) squareLoopWalk))

def z5Fin2Readout : Fin 2 → Int := fun i => z5LoopZeroProbe (z5Fin2Carrier i)

theorem z5_fin2_shadow_report_descent_fails
    (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :
    ¬ Descends (z5Fin2ShadowReport S S2).map z5Fin2Readout ∧
    Nonempty (translationCompleteSystem (z5Fin2ShadowReport S S2) z5Fin2Readout).ObstructionWitness ∧
    ¬ (translationCompleteSystem (z5Fin2ShadowReport S S2) z5Fin2Readout).toLocalGlobalSystem.GlobalExists := by
  have hcol : TranslationCollision (z5Fin2ShadowReport S S2) z5Fin2Readout :=
    { left := ⟨0, by decide⟩
      right := ⟨1, by decide⟩
      same_image := by
        change (S.eval (walkBij (flatSquareFrame (Fin 5)) squareLoopWalk),
            S2.eval (walkBij (flatSquareFrame (Fin 5)) squareLoopWalk)) =
          (S.eval (walkBij (squareCommutatorFrame swap01Bij z5WitnessBij) squareLoopWalk),
            S2.eval (walkBij (squareCommutatorFrame swap01Bij z5WitnessBij) squareLoopWalk))
        unfold flatSquareFrame
        rw [walkBij_squareCommutatorFrame, walkBij_squareCommutatorFrame,
          abelianShadow_vanishes_on_commutator, abelianShadow_vanishes_on_commutator,
          abelianShadowMod2_vanishes_on_commutator, abelianShadowMod2_vanishes_on_commutator]
      diff_readout := by
        unfold z5Fin2Readout z5Fin2Carrier z5LoopZeroProbe flatSquareConn
        decide }
  have hnf := collision_refutes_factorsThrough _ _ hcol
  refine ⟨?_, ⟨hcol⟩, ?_⟩
  · intro hd
    exact hnf ((finite_translation_factors_iff_descends _ _).mpr hd)
  · exact LocalGlobalSystem.no_global_of_obstruction _ hcol

/-- Two-generator bouquet (`b_1 = 2`) collision: every integer 1-cochain `w : Cochain1 2` tallies
`0` around `bouquetCommutatorWalk`, while the flat and curved bouquet frames differ on element `0`. -/
theorem bouquet_commutator_shadow_collision (w : Cochain1 2) :
    tallyWith w bouquetCommutatorWalk = 0 ∧
    (walkBij (twoGenBouquetFrame (Bij.rfl' (Fin 5)) (Bij.rfl' (Fin 5)))
      bouquetCommutatorWalk).fwd ⟨0, by decide⟩ ≠
    (walkBij (twoGenBouquetFrame swap01Bij z5WitnessBij)
      bouquetCommutatorWalk).fwd ⟨0, by decide⟩ := by
  refine ⟨(bouquet_commutator_walkBij_and_tally_zero swap01Bij z5WitnessBij w).2, ?_⟩
  decide

/-! ## 4. Core-compatible algebraic port of `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean` -/

/-- Rational Heron `16 A^2` polynomial from the three squared link lengths `(s1, s2, s3)` of a triangle. -/
def heron16AreaSq (s1 s2 s3 : Q) : Q :=
  2 * (s1 * s2 + s2 * s3 + s3 * s1) - (s1 * s1 + s2 * s2 + s3 * s3)

/-- Rational triangle squared area `A^2 = heron16AreaSq / 16`. -/
def heronAreaSq (s1 s2 s3 : Q) : Q :=
  heron16AreaSq s1 s2 s3 / 16

/-- Combinatorial carrier counts of the 4D orthogonal pentatope (`Delta^4`), `closed_s4_cube_boundary`
(`240` pentatopes), and the 20-qubit 6-pentagon HaPPY patch (`BlackHoles.HappyMincut`). -/
def pentatopeVertexCount : Nat := 5
def pentatopeLinkCount : Nat := 10
def pentatopeHingeCount : Nat := 10
def pentatopeRightHingeCount : Nat := 6
def pentatopeEquilateralHingeCount : Nat := 4
def pentatopeFacetCount : Nat := 5
def s4CubeBoundaryPentatopeCount : Nat := 10 * 24
def happyTensorCount : Nat := 6
def happyInternalBondCount : Nat := 5
def happyBoundaryLegCount : Nat := 20
def happyProperIntervalCount : Nat := 380

set_option maxRecDepth 20000 in
/-- Ported from `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean`: exact combinatorial carrier counts
of the 4D simplicial pentatope vs the 6-pentagon HaPPY patch (`BlackHoles.HappyMincut`). -/
theorem simplicial_regge_vs_happy_network_carrier_counts :
    pentatopeRightHingeCount + pentatopeEquilateralHingeCount = pentatopeHingeCount ∧
    pentatopeVertexCount + pentatopeHingeCount = pentatopeLinkCount + pentatopeFacetCount ∧
    s4CubeBoundaryPentatopeCount = 240 ∧
    happyInternalBondCount + happyBoundaryLegCount = 25 ∧
    allIntervals380.length = happyProperIntervalCount := by
  decide

/-- Count how many of the `380` proper contiguous boundary intervals on the HaPPY patch have
`intervalMincut start len = k`. -/
def countIntervalsWithMincut (k : Nat) : Nat :=
  (allIntervals380.filter fun (s, l) => intervalMincut s l == k).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- Ported from `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean`: complete value census of
`BlackHoles.HappyMincut.intervalMincut` across all `380` contiguous intervals (`{1..5}` with
multiplicities `(50, 90, 110, 100, 30)`). -/
theorem happy_mincut_value_distribution_380 :
    countIntervalsWithMincut 1 = 50 ∧
    countIntervalsWithMincut 2 = 90 ∧
    countIntervalsWithMincut 3 = 110 ∧
    countIntervalsWithMincut 4 = 100 ∧
    countIntervalsWithMincut 5 = 30 ∧
    countIntervalsWithMincut 1 + countIntervalsWithMincut 2 +
      countIntervalsWithMincut 3 + countIntervalsWithMincut 4 +
      countIntervalsWithMincut 5 = 380 ∧
    (allIntervals380.all fun (s, l) =>
      decide (1 ≤ intervalMincut s l ∧ intervalMincut s l ≤ 5)) = true := by
  decide

/-- Squared hinge areas of the two triangle classes in the 4D orthogonal pentatope, derived
directly from Heron's squared-link formula: `(1, 1, 2) ↦ 1/4` and `(2, 2, 2) ↦ 3/4`. -/
def rightHingeAreaSq : Q := heronAreaSq 1 1 2
def equilateralHingeAreaSq : Q := heronAreaSq 2 2 2
def unitEquilateralAreaSq : Q := heronAreaSq 1 1 1
def pentatopeTotalAreaSq : Q := 6 * rightHingeAreaSq + 4 * equilateralHingeAreaSq
def regularPentatopeTotalAreaSq : Q := 10 * unitEquilateralAreaSq

theorem heron_hinge_area_values :
    rightHingeAreaSq = 1 / 4 ∧
    equilateralHingeAreaSq = 3 / 4 ∧
    unitEquilateralAreaSq = 3 / 16 ∧
    pentatopeTotalAreaSq = 9 / 2 ∧
    regularPentatopeTotalAreaSq = 15 / 8 := by
  decide

private theorem q_sub_pos_of_lt {a b : Q} (h : a < b) : 0 < b - a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den < b.num * a.den at h
      change 0 * (b.den * a.den) < (b.num * a.den - a.num * b.den) * 1
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      omega

private theorem q_lt_of_sub_pos {a b : Q} (h : 0 < b - a) : a < b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * (b.den * a.den) < (b.num * a.den - a.num * b.den) * 1 at h
      change a.num * b.den < b.num * a.den
      have h0 : 0 * (b.den * a.den) = 0 := Int.zero_mul _
      omega

private theorem q_pos_of_gt_one {m : Q} (hm : 1 < m) : 0 < m := by
  induction m using Quotient.ind with
  | _ m =>
    change 1 * m.den < m.num * 1 at hm
    change 0 * m.den < m.num * 1
    have hd := m.den_pos
    have h0 : 0 * m.den = 0 := Int.zero_mul _
    omega

private theorem q_sq_pos_of_ne_zero {a : Q} (ha : a ≠ 0) : 0 < a * a := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := fun h0 => ha ((Q.mk_eq_zero_iff a).mpr h0)
    change 0 * (a.den * a.den) < (a.num * a.num) * 1
    have hsq := WitnessedDifference.FiniteHermitianization.int_sq_pos hnum
    have h0 : 0 * (a.den * a.den) = 0 := Int.zero_mul _
    omega

private theorem q_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Q.div_def]
  exact Q.mul_pos ha (Q.inv_pos.mpr hb)

/-- Ported from `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean` (over `Q`, zero Mathlib): no single
rational scale factor `alpha : Q` maps both orthogonal-pentatope hinge squared areas (`1/4` and
`3/4`) to the unit HaPPY bond weight `1`. -/
theorem no_uniform_hinge_to_bond_unit_dictionary :
    (∀ alpha : Q, ¬ (alpha * rightHingeAreaSq = 1 ∧ alpha * equilateralHingeAreaSq = 1)) ∧
    (4 : Q) * rightHingeAreaSq = 1 ∧
    (4 : Q) * equilateralHingeAreaSq = 3 ∧
    (4 : Q) * pentatopeTotalAreaSq = 18 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro alpha ⟨h1, h2⟩
  have hr : rightHingeAreaSq = 1 / 4 := by decide
  have he : equilateralHingeAreaSq = 3 / 4 := by decide
  rw [hr] at h1
  rw [he] at h2
  have h1' : alpha = 4 := by
    have h4 : (4 : Q) ≠ 0 := by decide
    have hm := congrArg (fun x => x * 4) h1
    have hL : alpha * (1 / 4) * 4 = alpha := by
      rw [Q.mul_assoc, Q.div_mul_cancel h4, Q.mul_one]
    have hR : (1 : Q) * 4 = 4 := by decide
    rw [hL, hR] at hm
    exact hm
  rw [h1'] at h2
  exact absurd h2 (by decide)

/-- Sum of linear areas under uniform `m`-fold subdivision of a surface of area `A`. -/
def linearAreaSubdivisionSum (A m : Q) : Q := m * (A / m)

/-- Sum of squared areas under uniform `m`-fold subdivision of a surface of area `A`. -/
def sqAreaSubdivisionSum (A m : Q) : Q := m * ((A / m) * (A / m))

/-- Subdivision defect `A^2 - m (A / m)^2` of squared-area summation under `m`-fold subdivision. -/
def sqAreaSubdivisionDefect (A m : Q) : Q := A * A - sqAreaSubdivisionSum A m

theorem linear_area_subdivision_invariant (A m : Q) (hm : m ≠ 0) :
    linearAreaSubdivisionSum A m = A :=
  Q.mul_div_cancel hm

theorem sq_area_subdivision_scales_inv_m (A m : Q) (hm : m ≠ 0) :
    sqAreaSubdivisionSum A m = (A * A) / m := by
  unfold sqAreaSubdivisionSum
  rw [← Q.mul_assoc, Q.mul_div_cancel hm, Q.div_def, Q.div_def, Q.mul_assoc]

theorem sq_area_subdivision_defect_formula (A m : Q) (hm : m ≠ 0) :
    sqAreaSubdivisionDefect A m = ((m - 1) / m) * (A * A) := by
  have h1 : A * A = (m / m) * (A * A) := by
    rw [Q.div_self hm, Q.one_mul]
  have h2 : (A * A) / m = (1 / m) * (A * A) := by
    rw [Q.div_def, Q.div_def, Q.one_mul, Q.mul_comm]
  have hsub : A * A - (A * A) / m = (m / m) * (A * A) - (1 / m) * (A * A) := by
    rw [h2]
    exact congrArg (· - (1 / m) * (A * A)) h1
  unfold sqAreaSubdivisionDefect
  rw [sq_area_subdivision_scales_inv_m A m hm, hsub, ← Q.sub_mul, Q.sub_div]

theorem sq_area_subdivision_defect_pos (A m : Q) (hm : 1 < m) (hA : A ≠ 0) :
    0 < sqAreaSubdivisionDefect A m ∧ sqAreaSubdivisionSum A m < A * A := by
  have hm0 : 0 < m := q_pos_of_gt_one hm
  have hm_ne : m ≠ 0 := Q.ne_of_gt hm0
  have hfrac : 0 < (m - 1) / m := q_div_pos (q_sub_pos_of_lt hm) hm0
  have hpos : 0 < sqAreaSubdivisionDefect A m := by
    rw [sq_area_subdivision_defect_formula A m hm_ne]
    exact Q.mul_pos hfrac (q_sq_pos_of_ne_zero hA)
  exact ⟨hpos, q_lt_of_sub_pos hpos⟩

theorem midpoint_and_barycentric_subdivision_witnesses :
    sqAreaSubdivisionSum 1 4 = 1 / 4 ∧
    sqAreaSubdivisionSum 1 16 = 1 / 16 ∧
    sqAreaSubdivisionSum 1 64 = 1 / 64 ∧
    sqAreaSubdivisionSum (1 / 2) 4 = 1 / 16 ∧
    sqAreaSubdivisionSum (1 / 2) 6 = 1 / 24 ∧
    sqAreaSubdivisionDefect (1 / 2) 4 = 3 / 16 ∧
    sqAreaSubdivisionDefect (1 / 2) 6 = 5 / 24 := by
  decide

/-- Uniform-defect rational Regge action proxy `(∑_h A_h^2) * kappa`. -/
def uniformDefectReggeAction (totalAreaSq kappa : Q) : Q :=
  totalAreaSq * kappa

theorem regge_action_linear_in_holonomy_defect (k1 k2 : Q) :
    uniformDefectReggeAction pentatopeTotalAreaSq 0 = 0 ∧
    uniformDefectReggeAction pentatopeTotalAreaSq 1 = 9 / 2 ∧
    uniformDefectReggeAction pentatopeTotalAreaSq 2 = 9 ∧
    uniformDefectReggeAction pentatopeTotalAreaSq k2 -
      uniformDefectReggeAction pentatopeTotalAreaSq k1 = (9 / 2) * (k2 - k1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have htot : pentatopeTotalAreaSq = 9 / 2 := by decide
  unfold uniformDefectReggeAction
  rw [htot]
  rat_ring

theorem regge_curvature_variation_vs_happy_subregion_variation :
    intervalMincut 2 1 = 1 ∧
    intervalMincut 2 2 = 2 ∧
    intervalMincut 2 3 = 3 ∧
    intervalMincut 2 4 = 4 ∧
    intervalMincut 2 8 = 5 ∧
    intervalMincut 0 4 = 1 ∧
    uniformDefectReggeAction pentatopeTotalAreaSq 0 = 0 := by
  decide

/-- Ported and strengthened from `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean`: NO function
`f : Q → Nat` (and in particular no affine function `kappa ↦ a * kappa + b`) evaluated at a single
fixed background curvature `kappa = 0` can match both `intervalMincut 2 1 = 1` and
`intervalMincut 2 2 = 2`. -/
theorem no_fixed_background_regge_function_matches_all_subregion_cuts :
    (∀ f : Q → Nat, ¬ (f 0 = intervalMincut 2 1 ∧ f 0 = intervalMincut 2 2)) ∧
    (∀ a b : Q, ¬ (a * 0 + b = Q.ofInt (Int.ofNat (intervalMincut 2 1)) ∧
                   a * 0 + b = Q.ofInt (Int.ofNat (intervalMincut 2 2)))) := by
  have h1 : intervalMincut 2 1 = 1 := by decide
  have h2 : intervalMincut 2 2 = 2 := by decide
  rw [h1, h2]
  constructor
  · intro f ⟨hf1, hf2⟩
    have h12 : (1 : Nat) = 2 := hf1.symm.trans hf2
    exact absurd h12 (by decide)
  · intro a b ⟨ha1, ha2⟩
    have h12 : Q.ofInt (Int.ofNat 1) = Q.ofInt (Int.ofNat 2) := ha1.symm.trans ha2
    exact absurd h12 (by decide)

/-! ## 5. Collision Family 2: Finite Regge-to-cut correspondence `F` and squared-link collision pairs -/

/-- Combinatorial graph-cut presentation carrying topological incidence counts, unit bond weight,
and an explicit finite boundary-subregion mincut profile. -/
structure GraphCutPresentation where
  vertexCount : Nat
  linkCount : Nat
  hingeCount : Nat
  unitBondWeight : Q
  cutProfile : List Nat
  deriving DecidableEq

/-- Squared link lengths `(s1, s2, s3)` of a triangular hinge (`s1, s2` radial, `s3` opposite apex). -/
structure TriSqLinks where
  s1 : Q
  s2 : Q
  s3 : Q
  deriving DecidableEq

/-- Strict metric admissibility of a triangular hinge: positive squared links and strictly positive
Heron squared area `16 A^2 > 0`. -/
def TriSqLinks.admissible (t : TriSqLinks) : Prop :=
  0 < t.s1 ∧ 0 < t.s2 ∧ 0 < t.s3 ∧ 0 < heron16AreaSq t.s1 t.s2 t.s3

/-- Rational squared area `A^2` of a triangular hinge. -/
def TriSqLinks.areaSq (t : TriSqLinks) : Q :=
  heronAreaSq t.s1 t.s2 t.s3

/-- Rational apex dot product `(s1 + s2 - s3) / 2` measuring the apex angle (`> 0` acute, `= 0` right). -/
def TriSqLinks.apexDot (t : TriSqLinks) : Q :=
  (t.s1 + t.s2 - t.s3) / 2

/-- Finite Regge squared-link presentation on a combinatorial graph-cut skeleton. -/
structure ReggeSqLinkPres where
  cutSkeleton : GraphCutPresentation
  hinges : List TriSqLinks
  declaredDeficitFullTurn : Q
  holonomyDefect : Q
  deriving DecidableEq

/-- A Regge squared-link presentation is admissible when its hinge list matches `cutSkeleton.hingeCount`
and every triangular hinge is strictly metric-admissible. -/
def ReggeSqLinkPres.admissible (R : ReggeSqLinkPres) : Prop :=
  R.hinges.length = R.cutSkeleton.hingeCount ∧ ∀ t ∈ R.hinges, t.admissible

/-- Total rational squared hinge area `∑_h A_h^2` of a Regge squared-link presentation. -/
def ReggeSqLinkPres.totalAreaSq (R : ReggeSqLinkPres) : Q :=
  R.hinges.foldl (fun acc t => acc + t.areaSq) 0

/-- Sum of rational apex dot products across all triangular hinges. -/
def ReggeSqLinkPres.apexDotSum (R : ReggeSqLinkPres) : Q :=
  R.hinges.foldl (fun acc t => acc + t.apexDot) 0

/-- Uniform-defect rational Regge action proxy `(∑_h A_h^2) * holonomyDefect`. -/
def ReggeSqLinkPres.uniformAction (R : ReggeSqLinkPres) : Q :=
  uniformDefectReggeAction R.totalAreaSq R.holonomyDefect

/-- Pure graph-cut translation `F : {Regge squared-link presentations} -> {graph cut presentations}`,
retaining the combinatorial skeleton and unit-weight cut profile while forgetting metric squared
link lengths and holonomy defect weights. -/
def reggeToCutTranslation : TranslationMap ReggeSqLinkPres GraphCutPresentation where
  map R := R.cutSkeleton

/-- 6-triangle star wheel `W_6` (`7` vertices, `12` links, `6` triangular hinges; contiguous boundary
arc mincuts `[3, 4, 5, 4, 3]` for arc lengths `1..5`). -/
def hexWheelCutSkeleton : GraphCutPresentation where
  vertexCount := 7
  linkCount := 12
  hingeCount := 6
  unitBondWeight := 1
  cutProfile := [3, 4, 5, 4, 3]

/-- Flat equilateral 6-triangle star wheel: all `6` triangles have squared links `(1, 1, 1)`
(`A^2 = 3/16`, apex dot `1/2`, apex angle `1/6` turn, total `6 * (1/6) = 1` full turn, deficit `0`). -/
def flatHexStarRegge : ReggeSqLinkPres where
  cutSkeleton := hexWheelCutSkeleton
  hinges := List.replicate 6 ⟨1, 1, 1⟩
  declaredDeficitFullTurn := 0
  holonomyDefect := 0

/-- Curved right-isosceles 6-triangle star wheel on the identical `W_6` skeleton: radial squared
links `1`, boundary squared links `2` (`A^2 = 1/4`, apex dot `0`, apex angle `1/4` turn, total
`6 * (1/4) = 3/2` full turns, exact deficit `-1/2` full turn). -/
def curvedRightHexStarRegge : ReggeSqLinkPres where
  cutSkeleton := hexWheelCutSkeleton
  hinges := List.replicate 6 ⟨1, 1, 2⟩
  declaredDeficitFullTurn := -(1 / 2)
  holonomyDefect := 1

/-- 4-simplex (`K_5`) combinatorial cut skeleton (`5` vertices, `10` links, `10` triangular hinges;
vertex-partition mincuts `[4, 6, 6, 4]` for subset sizes `1..4`). -/
def pentatopeCutSkeleton : GraphCutPresentation where
  vertexCount := 5
  linkCount := 10
  hingeCount := 10
  unitBondWeight := 1
  cutProfile := [4, 6, 6, 4]

/-- 4D orthogonal pentatope squared-link presentation (`6` right hinges `(1,1,2)` + `4` equilateral
hinges `(2,2,2)`, total squared area `9/2`) with declared holonomy defect `kappa`. -/
def orthogonalPentatopeRegge (kappa : Q) : ReggeSqLinkPres where
  cutSkeleton := pentatopeCutSkeleton
  hinges := List.replicate 6 ⟨1, 1, 2⟩ ++ List.replicate 4 ⟨2, 2, 2⟩
  declaredDeficitFullTurn := kappa
  holonomyDefect := kappa

/-- 4D regular unit pentatope squared-link presentation (`10` equilateral hinges `(1,1,1)`, total
squared area `15/8`) on the identical `K_5` cut skeleton with declared holonomy defect `kappa`. -/
def regularPentatopeRegge (kappa : Q) : ReggeSqLinkPres where
  cutSkeleton := pentatopeCutSkeleton
  hinges := List.replicate 10 ⟨1, 1, 1⟩
  declaredDeficitFullTurn := kappa
  holonomyDefect := kappa

/-- Every concrete Regge squared-link presentation used in Gate 0 satisfies strict metric
admissibility (`s_i > 0` and Heron `16 A^2 > 0` on all hinges). -/
theorem regge_presentations_admissible (kappa : Q) :
    flatHexStarRegge.admissible ∧
    curvedRightHexStarRegge.admissible ∧
    (orthogonalPentatopeRegge kappa).admissible ∧
    (regularPentatopeRegge kappa).admissible := by
  have h111 : (⟨1, 1, 1⟩ : TriSqLinks).admissible := by
    exact ⟨by decide, by decide, by decide, by decide⟩
  have h112 : (⟨1, 1, 2⟩ : TriSqLinks).admissible := by
    exact ⟨by decide, by decide, by decide, by decide⟩
  have h222 : (⟨2, 2, 2⟩ : TriSqLinks).admissible := by
    exact ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro t ht
    unfold flatHexStarRegge at ht
    rw [List.mem_replicate] at ht
    rw [ht.2]; exact h111
  · intro t ht
    unfold curvedRightHexStarRegge at ht
    rw [List.mem_replicate] at ht
    rw [ht.2]; exact h112
  · intro t ht
    unfold orthogonalPentatopeRegge at ht
    rcases List.mem_append.mp ht with hL | hR
    · rw [List.mem_replicate] at hL; rw [hL.2]; exact h112
    · rw [List.mem_replicate] at hR; rw [hR.2]; exact h222
  · intro t ht
    unfold regularPentatopeRegge at ht
    rw [List.mem_replicate] at ht
    rw [ht.2]; exact h111

theorem regge_presentation_readout_values :
    flatHexStarRegge.totalAreaSq = 9 / 8 ∧
    curvedRightHexStarRegge.totalAreaSq = 3 / 2 ∧
    flatHexStarRegge.apexDotSum = 3 ∧
    curvedRightHexStarRegge.apexDotSum = 0 ∧
    (orthogonalPentatopeRegge 1).totalAreaSq = 9 / 2 ∧
    (regularPentatopeRegge 1).totalAreaSq = 15 / 8 ∧
    (orthogonalPentatopeRegge 0).uniformAction = 0 ∧
    (orthogonalPentatopeRegge 1).uniformAction = 9 / 2 ∧
    (regularPentatopeRegge 1).uniformAction = 15 / 8 := by
  decide

/-- Collision witness (2a): `flatHexStarRegge` and `curvedRightHexStarRegge` share the exact `W_6`
graph-cut presentation yet differ in total squared area (`9/8 ≠ 3/2`). -/
def reggeCutHexStarAreaCollision :
    TranslationCollision reggeToCutTranslation ReggeSqLinkPres.totalAreaSq where
  left := flatHexStarRegge
  right := curvedRightHexStarRegge
  same_image := rfl
  diff_readout := by decide

/-- Collision witness (2b): `flatHexStarRegge` and `curvedRightHexStarRegge` share the exact `W_6`
graph-cut presentation yet differ in apex-angle dot sum (`3 ≠ 0`). -/
def reggeCutHexStarApexDotCollision :
    TranslationCollision reggeToCutTranslation ReggeSqLinkPres.apexDotSum where
  left := flatHexStarRegge
  right := curvedRightHexStarRegge
  same_image := rfl
  diff_readout := by decide

/-- Collision witness (2c): `flatHexStarRegge` and `curvedRightHexStarRegge` share the exact `W_6`
graph-cut presentation yet differ in full-turn apex curvature deficit (`0 ≠ -1/2`). -/
def reggeCutHexStarDeficitCollision :
    TranslationCollision reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn where
  left := flatHexStarRegge
  right := curvedRightHexStarRegge
  same_image := rfl
  diff_readout := by decide

/-- Pure graph-cut translation `reggeToCutTranslation` forgets squared-link area, apex angle, and
intrinsic curvature deficit on the admissible `W_6` star-wheel collision pair. -/
theorem regge_to_cut_hex_star_collision_refutes_descent :
    ¬ PreservesDistinction reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ PreservesDistinction reggeToCutTranslation ReggeSqLinkPres.apexDotSum ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.apexDotSum ∧
    ¬ PreservesDistinction reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn :=
  ⟨collision_refutes_preservesDistinction _ _ reggeCutHexStarAreaCollision,
   collision_refutes_factorsThrough _ _ reggeCutHexStarAreaCollision,
   collision_refutes_preservesDistinction _ _ reggeCutHexStarApexDotCollision,
   collision_refutes_factorsThrough _ _ reggeCutHexStarApexDotCollision,
   collision_refutes_preservesDistinction _ _ reggeCutHexStarDeficitCollision,
   collision_refutes_factorsThrough _ _ reggeCutHexStarDeficitCollision⟩

/-- Collision witness (2d): on the identical 4-simplex `K_5` cut skeleton, `orthogonalPentatopeRegge 1`
and `regularPentatopeRegge 1` collide under `reggeToCutTranslation` while differing in total squared
area (`9/2 ≠ 15/8`). -/
def reggeCutPentatopeMetricCollision :
    TranslationCollision reggeToCutTranslation ReggeSqLinkPres.totalAreaSq where
  left := orthogonalPentatopeRegge 1
  right := regularPentatopeRegge 1
  same_image := rfl
  diff_readout := by decide

/-- Collision witness (2e): fixed orthogonal pentatope geometry at `kappa = 0` vs `kappa = 1`
collides under `reggeToCutTranslation` while differing in Regge action (`0 ≠ 9/2`). -/
def reggeCutPentatopeHolonomyCollision :
    TranslationCollision reggeToCutTranslation ReggeSqLinkPres.uniformAction where
  left := orthogonalPentatopeRegge 0
  right := orthogonalPentatopeRegge 1
  same_image := rfl
  diff_readout := by decide

theorem regge_to_cut_pentatope_collisions_refute_descent :
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.uniformAction ∧
    reggeToCutTranslation.map (orthogonalPentatopeRegge 1) =
      reggeToCutTranslation.map (regularPentatopeRegge 1) ∧
    reggeToCutTranslation.map (orthogonalPentatopeRegge 0) =
      reggeToCutTranslation.map (orthogonalPentatopeRegge 1) :=
  ⟨collision_refutes_factorsThrough _ _ reggeCutPentatopeMetricCollision,
   collision_refutes_factorsThrough _ _ reggeCutPentatopeHolonomyCollision,
   rfl, rfl⟩

/-- Reverse-direction collision witness (2f): translating HaPPY boundary intervals `(start, len)` to
a single fixed-background curvature parameter `kappa = 0` collides on `(2, 1)` and `(2, 2)` while
`intervalMincut` separates `1 ≠ 2`. -/
def happyFixedBackgroundMap : TranslationMap (Nat × Nat) Q where
  map _ := 0

def happyFixedBackgroundCollision :
    TranslationCollision happyFixedBackgroundMap (fun p => intervalMincut p.1 p.2) where
  left := (2, 1)
  right := (2, 2)
  same_image := rfl
  diff_readout := by decide

theorem happy_fixed_background_collision_refutes_descent :
    ¬ FactorsThrough happyFixedBackgroundMap (fun p => intervalMincut p.1 p.2) :=
  collision_refutes_factorsThrough _ _ happyFixedBackgroundCollision

/-- Direct `Fin 2` `ReportDescent` and `CompleteLocalGlobalSystem` instantiation of the `W_6`
Regge-to-cut collision (`0 ↦ flatHexStarRegge`, `1 ↦ curvedRightHexStarRegge`, integer-scaled
readout `16 * totalAreaSq ∈ {18, 24}`). -/
def hexStarFin2Report : TranslationMap (Fin 2) GraphCutPresentation where
  map
    | ⟨0, _⟩ => reggeToCutTranslation.map flatHexStarRegge
    | ⟨1, _⟩ => reggeToCutTranslation.map curvedRightHexStarRegge

def hexStarFin2Area16Readout : Fin 2 → Int
  | ⟨0, _⟩ => 18
  | ⟨1, _⟩ => 24

theorem regge_cut_fin2_report_descent_fails :
    flatHexStarRegge.totalAreaSq * 16 = Q.ofInt (hexStarFin2Area16Readout ⟨0, by decide⟩) ∧
    curvedRightHexStarRegge.totalAreaSq * 16 = Q.ofInt (hexStarFin2Area16Readout ⟨1, by decide⟩) ∧
    ¬ Descends hexStarFin2Report.map hexStarFin2Area16Readout ∧
    Nonempty (translationCompleteSystem hexStarFin2Report hexStarFin2Area16Readout).ObstructionWitness ∧
    ¬ (translationCompleteSystem hexStarFin2Report hexStarFin2Area16Readout).toLocalGlobalSystem.GlobalExists := by
  have hcol : TranslationCollision hexStarFin2Report hexStarFin2Area16Readout :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, by decide⟩
  have hnf := collision_refutes_factorsThrough _ _ hcol
  refine ⟨by decide, by decide, ?_, ⟨hcol⟩,
    LocalGlobalSystem.no_global_of_obstruction _ hcol⟩
  intro hd
  exact hnf ((finite_translation_factors_iff_descends _ _).mpr hd)

/-! ## 6. Consolidated Gate 0 (`H_correspondence`, `DER-15009`) summary and dependency audit -/

/-- Consolidated Gate 0 verdict theorem combining:
1. Positive shared-schema transport on the binary obstruction layer (`DER-13004` <-> `DER-14603`),
2. Nonabelian frame-curvature collisions defeating EVERY `(Int, Z/2, H1Class)` abelian shadow on
   `Fin 5` and `V4`,
3. Admissible Regge-to-cut squared-link collisions (`W_6` hex star and `Delta^4` pentatope) plus
   `no_uniform_hinge_to_bond_unit_dictionary` and `no_fixed_background_regge_function_matches_all_subregion_cuts`. -/
theorem gate0_correspondence_verdict_summary
    (S5 : AbelianIntShadow (Fin 5)) (S5m : AbelianMod2Shadow (Fin 5))
    (S4 : AbelianIntShadow V4) (S4m : AbelianMod2Shadow V4) :
    Nonempty (SystemTranslation reasoningObstructedSys mpObstructedSys) ∧
    ¬ Nonempty (SystemTranslation reasoningObstructedSys mpGluingSys) ∧
    ¬ FactorsThrough (jointAbelianShadowMap S5 S5m) z5LoopZeroProbe ∧
    ¬ FactorsThrough (jointAbelianShadowMap S4 S4m) fold4LoopWProbe ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧
    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.uniformAction ∧
    ¬ FactorsThrough happyFixedBackgroundMap (fun p => intervalMincut p.1 p.2) :=
  ⟨⟨reasoningToMpObstructed⟩,
   shared_schema_positive_and_boundary.2.2.2.2,
   (z5_swap_abelian_shadow_collision_refutes_descent S5 S5m).2.1,
   (fold4_abelian_shadow_collision_refutes_descent S4 S4m).2.1,
   regge_to_cut_hex_star_collision_refutes_descent.2.1,
   regge_to_cut_hex_star_collision_refutes_descent.2.2.2.2.2,
   regge_to_cut_pentatope_collisions_refute_descent.2.1,
   happy_fixed_background_collision_refutes_descent⟩

#print axioms collision_refutes_preservesDistinction
#print axioms factorsThrough_implies_preservesDistinction
#print axioms collision_refutes_factorsThrough
#print axioms finite_translation_factors_iff_descends
#print axioms finite_translation_preserves_iff_fibre_constant
#print axioms finite_translation_factors_iff_no_collision
#print axioms translationCompleteSystem_global_iff_no_collision
#print axioms systemTranslation_preserves_global
#print axioms systemTranslation_preserves_obstructed
#print axioms no_systemTranslation_obstructed_to_gluing
#print axioms shared_schema_positive_and_boundary
#print axioms binary_status_translation_collides_on_domain_tag
#print axioms flatSquareFrame_is_flat
#print axioms commutator_frame_not_flat
#print axioms jointAbelianShadowMap_on_commutator
#print axioms z5_swap_abelian_shadow_collision_refutes_descent
#print axioms z5_affine_abelian_shadow_collision_refutes_descent
#print axioms fold4_abelian_shadow_collision_refutes_descent
#print axioms no_systemTranslation_nonabelian_to_abelian_shadow
#print axioms z5_fin2_shadow_report_descent_fails
#print axioms bouquet_commutator_shadow_collision
#print axioms simplicial_regge_vs_happy_network_carrier_counts
#print axioms happy_mincut_value_distribution_380
#print axioms heron_hinge_area_values
#print axioms no_uniform_hinge_to_bond_unit_dictionary
#print axioms linear_area_subdivision_invariant
#print axioms sq_area_subdivision_scales_inv_m
#print axioms sq_area_subdivision_defect_formula
#print axioms sq_area_subdivision_defect_pos
#print axioms midpoint_and_barycentric_subdivision_witnesses
#print axioms regge_action_linear_in_holonomy_defect
#print axioms regge_curvature_variation_vs_happy_subregion_variation
#print axioms no_fixed_background_regge_function_matches_all_subregion_cuts
#print axioms regge_presentations_admissible
#print axioms regge_presentation_readout_values
#print axioms regge_to_cut_hex_star_collision_refutes_descent
#print axioms regge_to_cut_pentatope_collisions_refute_descent
#print axioms happy_fixed_background_collision_refutes_descent
#print axioms regge_cut_fin2_report_descent_fails
#print axioms gate0_correspondence_verdict_summary

end WitnessedDifference.FiniteCorrespondenceGate
