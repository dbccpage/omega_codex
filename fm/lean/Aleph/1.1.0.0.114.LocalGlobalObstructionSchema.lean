import Reasoning.ReportClosure
import WitnessedDifference.CechContextCohomology
import WitnessedDifference.ComponentHolonomy
import WitnessedDifference.RelatedFamily2Groupoid

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LocalGlobalObstructionSchema.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# LocalGlobalObstructionSchema: unified local-section / global-obstruction schema across report closure, Z/2 contextuality, and gauge holonomy; constructive OWE-33 discharge and exact WLEM price of OWE-28 (DER-14502)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (Rung 6, Stage 5 Problem 3, retiring `OWE-33` and `OWE-28`). Across `DER-13004`
(`ReportClosure`), `DER-116` / `DER-14501` (`CechContextCohomology`), and `DER-361`
(`ComponentHolonomy`), local sections exist at every declared index while global gluing fails when
an explicit obstruction witness is inhabited. At the same time, Rung `R6` holds two open
holonomy/obstruction terms with different constructive status:
- `OWE-33` (`obstruction_witness_under_closure_terms`): asks whether fixed-point / loop-holonomy
  obstruction data is invariant across `D`, `freeClosure D`, and sound `relatedClosure D E sound`;
- `OWE-28` (`holonomy_root_choice_terms`): asks whether `LocalLoopPairs D` yields a global natural
  section without supplied component representatives and routes.

This module establishes:

1. **Unified `LocalGlobalSystem` and `CompleteLocalGlobalSystem` schema:**
   - `LocalGlobalSystem` (`Idx`, `LocalSec`, `GlobalSec`, `restrict`, `ObstructionWitness`,
     `sound_obstruction`) with `LocalFine`, `GlobalExists`, and `no_global_of_obstruction`;
   - `CompleteLocalGlobalSystem` adding constructive `(ObstructionWitness → Empty) → GlobalExists`
     (`global_iff_obstruction_empty`).
2. **Three domain instantiations:**
   - `reasoningClosureCompleteInstance` (`DER-13004`): global decoders vs `Same`-identified residue
     pairs, instantiated on `r12` singletons (obstructed) vs combined `r12` (unobstructed);
   - `contextualityCompleteInstance` (`DER-116`, `DER-14501`): local context valuations vs global
     valuations and nonzero `H1Z2` class witnesses, instantiated on Mermin-Peres, GHZ, and 3-window
     Specker vs even/flipped positive controls;
   - `gaugeHolonomyInstance` (`DER-361`): admissible fiber pairs vs natural sections `HIsNatural`
     and root loop-movement witnesses, instantiated on `xorParallelFamily` and `squareAdj` (obstructed)
     plus constructive completeness on routed finite `Bool` fibers (`oneObjectBoolCompleteInstance`).
3. **Constructive discharge of `OWE-33` vs exact `WLEM` price of `OWE-28`:**
   - `owe33_closure_obstruction_iff`: in `S0_lean_core_host` (zero `WLEM`), `LoopFixed`,
     `LocalLoopPairs`, fixed-point-free loop obstruction inhabitation, and `HIsNatural` section
     existence are all equivalent across `D`, `freeClosure D`, and `relatedClosure D E sound`,
     retiring `OWE-33` as `DISCHARGED_BY DER-14502`;
   - `routed_gluing_constructive`: with explicit `ComponentRoutes D`, `LocalLoopPairs D` yields a
     natural section constructively in `S0_lean_core_host`;
   - `unrestrictedGluing_on_signFamilies_iff_wlem`: on public two-object proposition-indexed
     families `SignPropFamily p`, `LocalLoopPairs (SignPropFamily p)` always holds, its loop
     obstruction witness type is empty (`signPropFamily_loopObstruction_empty`), and existence of a
     natural section for all `p : Prop` is equivalent to weak excluded middle `∀ p : Prop, ¬ p ∨ ¬¬ p`,
     pricing `OWE-28` (`holonomy_root_choice_terms`) at `WLEM` (`PRICED` by `WLEM` / `DER-14502`);
   - `fork5_heyting_wlem_separation`: finite table check showing `¬a ∨ ¬¬a` evaluates to top
     (`2`) at every element of the 3-chain yet equals `3 ≠ 4` at `{l}` (`1`) in the 5-element
     Kripke fork upset table `Fork5 = {∅, {l}, {t}, {l, t}, {r, l, t}}`; `fork5_lattice_laws`,
     `fork5_neg_pseudocomplement`, and `fork5_heyting_completion` prove the bounded
     distributive-lattice laws and the implication adjunction for the `Fork5` operations
     (as a conjunction of laws; no Heyting-algebra structure instance is packaged).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.LocalGlobalObstructionSchema

open OmegaCodex.Reasoning.ReportClosure
  (Same Recoverable findJoint findJoint_spec closure_iff r12 a3 combined_reports)
open WitnessedDifference.CechContextCohomology
  (finAllZ2 finAllZ2_eq_true_iff Z2CochainSystem classZ2 zeroClassZ2 glues_iff_class_zero
   mpSys mpTarget mpEvenTarget merminPeres_local_sections_inhabited
   merminPeres_class_nonzero merminPeres_evenControl_glues_and_class_zero
   ghzSys ghzTarget ghzFlippedTarget ghz_local_sections_inhabited
   ghz_class_nonzero ghz_flippedControl_glues_and_class_zero
   speckerSys speckerTarget speckerParity_local_and_pairwise_inhabited speckerParity_class_nonzero)
open WitnessedDifference.FamilyClosureNaturality
  (NonZeroPair PresIso HFamily HSec HIsNatural
   mapPair_refl mapPair_symm_right boolEqObs negIso boolPair negIso_moves)
open WitnessedDifference.NaturalSectionHolonomy
  (Walk transport_of_natural LoopFixed oneObject
   flipFamily squareAdj squareWalk squareWalk_transport)
open WitnessedDifference.ComponentHolonomy
  (LocalLoopPairs component_values_iff_unique_section UnrestrictedGluing
   unrestricted_gluing_implies_weak_excluded_middle)
open WitnessedDifference.FamilyRelations
  (freeClosure Equations RespectsEquations relatedClosure
   heterogeneous_closure_naturality related_closure_naturality)
open WitnessedDifference.RelatedFamily2Groupoid
  (freeClosure_natural_and_loops relatedClosure_closed_walk_actions_iff
   xorParallelFamily xorNegArrowWalk walkWPath_mapPair walkIso_xorNegArrowWalk xorNegPath_moves_pair)

/-! ## 1. Unified `LocalGlobalSystem` and `CompleteLocalGlobalSystem` schema -/

/-- Unified local-section / global-obstruction schema across declared local indices `Idx`. -/
structure LocalGlobalSystem where
  Idx : Type
  LocalSec : Idx → Type
  GlobalSec : Type
  restrict : ∀ i : Idx, GlobalSec → LocalSec i
  ObstructionWitness : Type
  sound_obstruction : ObstructionWitness → ¬ Nonempty GlobalSec

namespace LocalGlobalSystem

/-- Every local index admits at least one local section. -/
def LocalFine (S : LocalGlobalSystem) : Prop :=
  ∀ i : S.Idx, Nonempty (S.LocalSec i)

/-- At least one global section exists. -/
def GlobalExists (S : LocalGlobalSystem) : Prop :=
  Nonempty S.GlobalSec

/-- Any inhabited obstruction witness refutes global section existence. -/
theorem no_global_of_obstruction (S : LocalGlobalSystem) (w : S.ObstructionWitness) :
    ¬ S.GlobalExists :=
  S.sound_obstruction w

/-- Any global section restricts to witness `LocalFine` at every index. -/
theorem localFine_of_globalExists (S : LocalGlobalSystem) (hg : S.GlobalExists) :
    S.LocalFine := by
  obtain ⟨g⟩ := hg
  exact fun i => ⟨S.restrict i g⟩

end LocalGlobalSystem

/-- Constructively complete local-to-global system: refuting all obstruction witnesses constructs a
global section without choice assumptions. -/
structure CompleteLocalGlobalSystem extends LocalGlobalSystem where
  complete_gluing : (ObstructionWitness → Empty) → Nonempty GlobalSec

theorem global_iff_obstruction_empty (S : CompleteLocalGlobalSystem) :
    S.toLocalGlobalSystem.GlobalExists ↔ ¬ Nonempty S.ObstructionWitness := by
  constructor
  · rintro hg ⟨w⟩
    exact S.sound_obstruction w hg
  · intro hne
    exact S.complete_gluing (fun w => (hne ⟨w⟩).elim)

/-! ## 2. Domain 1 (`DER-13004`): Reasoning report closure and residue-pair obstructions -/

/-- Constructively complete `LocalGlobalSystem` for `ReportClosure.Recoverable F a`:
local records carry `a x`, global sections are joint-report decoders `g`, and obstruction witnesses
are `Same`-identified record pairs disagreeing on `a`. -/
def reasoningClosureCompleteInstance {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : CompleteLocalGlobalSystem where
  Idx := Fin n
  LocalSec x := { v : Int // v = a x }
  GlobalSec := { g : (Fin f → Fin r) → Int // ∀ x : Fin n, a x = g (fun j => F j x) }
  restrict x g := ⟨g.val (fun j => F j x), (g.property x).symm⟩
  ObstructionWitness := { p : Fin n × Fin n // Same F p.1 p.2 ∧ a p.1 ≠ a p.2 }
  sound_obstruction := by
    rintro ⟨⟨x, y⟩, hsame, hne⟩ ⟨⟨g, hg⟩⟩
    exact hne ((closure_iff F a).mp ⟨g, hg⟩ x y hsame)
  complete_gluing := by
    intro noObs
    have hc : ∀ x y : Fin n, Same F x y → a x = a y := by
      intro x y hsame
      by_cases heq : a x = a y
      · exact heq
      · exact (noObs ⟨(x, y), hsame, heq⟩).elim
    exact ⟨⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩⟩

abbrev reasoningClosureInstance {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : LocalGlobalSystem :=
  (reasoningClosureCompleteInstance F a).toLocalGlobalSystem

theorem reasoningClosure_localFine {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    (reasoningClosureInstance F a).LocalFine :=
  fun x => ⟨⟨a x, rfl⟩⟩

theorem reasoningClosure_global_iff_recoverable {n f r : Nat}
    (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    (reasoningClosureInstance F a).GlobalExists ↔ Recoverable F a :=
  ⟨fun ⟨⟨g, hg⟩⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

/-- Concrete `DER-13004` separation inside `LocalGlobalSystem`: singleton report `r12 0` is locally
fine yet obstructed by residue pair `(0, 1)`, whereas combined `r12` has empty obstruction and glues. -/
theorem reasoningClosure_r12_separation :
    (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).LocalFine ∧
    Nonempty (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).ObstructionWitness ∧
    ¬ (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).GlobalExists ∧
    (reasoningClosureInstance r12 a3).GlobalExists := by
  have hobs : (reasoningClosureInstance (fun _ : Fin 1 => r12 0) a3).ObstructionWitness :=
    ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), fun _ => rfl, by decide⟩
  refine ⟨reasoningClosure_localFine _ _, ⟨hobs⟩,
    LocalGlobalSystem.no_global_of_obstruction _ hobs, ?_⟩
  exact (reasoningClosure_global_iff_recoverable r12 a3).mpr combined_reports.2.2

/-! ## 3. Domain 2 (`DER-116`, `DER-14501`): `Z/2` Cech contextuality systems -/

/-- Prepend a head `Bool` bit `b` to `f : Fin n → Bool` to obtain `Fin (n + 1) → Bool`. -/
def consBitVec {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Tail of `x : Fin (n + 1) → Bool` on `Fin n`. -/
def tailBitVec {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem consBitVec_head_tail {n : Nat} (x : Fin (n + 1) → Bool) :
    consBitVec (x ⟨0, Nat.zero_lt_succ n⟩) (tailBitVec x) = x := by
  funext ⟨val, isLt⟩
  cases val <;> rfl

/-- Exhaustive constructive enumeration of all `2^n` functions `Fin n → Bool`. -/
def allBitVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allBitVecs n).map (consBitVec false) ++ (allBitVecs n).map (consBitVec true)

theorem mem_allBitVecs : ∀ {n : Nat} (x : Fin n → Bool), x ∈ allBitVecs n
  | 0, x => by
      have heq : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      rw [heq]
      exact List.mem_singleton_self _
  | n + 1, x => by
      rw [← consBitVec_head_tail x]
      unfold allBitVecs
      rw [List.mem_append]
      have htail := mem_allBitVecs (tailBitVec x)
      cases x ⟨0, Nat.zero_lt_succ n⟩ with
      | false => exact Or.inl (List.mem_map.mpr ⟨tailBitVec x, htail, rfl⟩)
      | true => exact Or.inr (List.mem_map.mpr ⟨tailBitVec x, htail, rfl⟩)

/-- Search a candidate list for a global valuation solving `S.d0Mod2 x = target`. -/
def findValuationIn (S : Z2CochainSystem) (target : Fin S.numCtxs → Bool) :
    List (Fin S.numVars → Bool) → Option { x : Fin S.numVars → Bool // S.d0Mod2 x = target }
  | [] => none
  | x :: xs =>
      if h : finAllZ2 S.numCtxs (fun j => S.d0Mod2 x j == target j) = true then
        some ⟨x, funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h j)⟩
      else
        findValuationIn S target xs

theorem findValuationIn_none_imp_not_mem (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) :
    ∀ (L : List (Fin S.numVars → Bool)),
      findValuationIn S target L = none →
      ∀ x ∈ L, S.d0Mod2 x ≠ target
  | [], _, _, hmem => by cases hmem
  | x :: xs, hnone, y, hmem => by
      dsimp only [findValuationIn] at hnone
      by_cases h : finAllZ2 S.numCtxs (fun j => S.d0Mod2 x j == target j) = true
      · rw [dif_pos h] at hnone
        nomatch hnone
      · rw [dif_neg h] at hnone
        rcases List.mem_cons.mp hmem with rfl | htail
        · intro heq
          apply h
          refine (finAllZ2_eq_true_iff _).mpr fun j => ?_
          rw [congrFun heq j]
          simp
        · exact findValuationIn_none_imp_not_mem S target xs hnone y htail

/-- Constructively complete `LocalGlobalSystem` for any finite `Z2CochainSystem`:
local sections satisfy context `j`, global sections solve `S.d0Mod2 x = target`, and obstruction
witnesses are nonzero cohomology certificates `PLift (classZ2 S target ≠ zeroClassZ2 S)`. -/
def contextualityCompleteInstance (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) : CompleteLocalGlobalSystem where
  Idx := Fin S.numCtxs
  LocalSec j := { xLoc : Fin S.numVars → Bool // S.d0Mod2 xLoc j = target j }
  GlobalSec := { x : Fin S.numVars → Bool // S.d0Mod2 x = target }
  restrict j g := ⟨g.val, congrFun g.property j⟩
  ObstructionWitness := PLift (classZ2 S target ≠ zeroClassZ2 S)
  sound_obstruction := by
    rintro ⟨hnez⟩ ⟨⟨x, hx⟩⟩
    exact hnez ((glues_iff_class_zero S target).mp ⟨x, hx⟩)
  complete_gluing := by
    intro noObs
    cases hfind : findValuationIn S target (allBitVecs S.numVars) with
    | some sol => exact ⟨sol⟩
    | none =>
        have hno : ¬ ∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target := by
          rintro ⟨x, hx⟩
          exact findValuationIn_none_imp_not_mem S target (allBitVecs S.numVars) hfind
            x (mem_allBitVecs x) hx
        have hnez : classZ2 S target ≠ zeroClassZ2 S :=
          fun hz => hno ((glues_iff_class_zero S target).mpr hz)
        exact (noObs ⟨hnez⟩).elim

abbrev contextualityInstance (S : Z2CochainSystem)
    (target : Fin S.numCtxs → Bool) : LocalGlobalSystem :=
  (contextualityCompleteInstance S target).toLocalGlobalSystem

/-- Mermin-Peres, GHZ, and 3-window Specker inside `contextualityInstance`: all three satisfy
`LocalFine` with inhabited `ObstructionWitness`, while their positive controls satisfy `GlobalExists`. -/
theorem contextuality_benchmarks_in_schema :
    (contextualityInstance mpSys mpTarget).LocalFine ∧
    Nonempty (contextualityInstance mpSys mpTarget).ObstructionWitness ∧
    (contextualityInstance mpSys mpEvenTarget).GlobalExists ∧
    (contextualityInstance ghzSys ghzTarget).LocalFine ∧
    Nonempty (contextualityInstance ghzSys ghzTarget).ObstructionWitness ∧
    (contextualityInstance ghzSys ghzFlippedTarget).GlobalExists ∧
    (contextualityInstance speckerSys speckerTarget).LocalFine ∧
    Nonempty (contextualityInstance speckerSys speckerTarget).ObstructionWitness := by
  refine ⟨?_, ⟨⟨merminPeres_class_nonzero⟩⟩, ?_, ?_, ⟨⟨ghz_class_nonzero⟩⟩, ?_, ?_,
    ⟨⟨speckerParity_class_nonzero⟩⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := merminPeres_local_sections_inhabited j
    exact ⟨⟨xLoc, hx⟩⟩
  · exact ⟨⟨_, merminPeres_evenControl_glues_and_class_zero.1⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := ghz_local_sections_inhabited j
    exact ⟨⟨xLoc, hx⟩⟩
  · exact ⟨⟨_, ghz_flippedControl_glues_and_class_zero.1⟩⟩
  · intro j
    obtain ⟨xLoc, hx⟩ := speckerParity_local_and_pairwise_inhabited.1 j
    exact ⟨⟨xLoc, hx⟩⟩

/-! ## 4. Domain 3 (`DER-361`): Gauge holonomy over `HFamily` -/

/-- General `LocalGlobalSystem` for natural sections over `D : HFamily`:
local sections are admissible `NonZeroPair` values per object, global sections are natural sections
`{ s : HSec D // HIsNatural D s }`, and an obstruction witness picks an object `a` where every
admissible pair `q` is moved by some closed walk `w : Walk D a a`. -/
def gaugeHolonomyInstance (D : HFamily) : LocalGlobalSystem where
  Idx := D.Obj
  LocalSec a := NonZeroPair (D.obs a)
  GlobalSec := { s : HSec D // HIsNatural D s }
  restrict a g := g.val a
  ObstructionWitness := Σ a : D.Obj, ∀ q : NonZeroPair (D.obs a), { w : Walk D a a // w.transport q ≠ q }
  sound_obstruction := by
    rintro ⟨a, hmove⟩ ⟨⟨s, hs⟩⟩
    exact (hmove (s a)).property (transport_of_natural hs (hmove (s a)).val)

/-- Constructively complete `LocalGlobalSystem` on the one-object `Bool` holonomy family carrying
`negIso` (`b = true`) or `PresIso.refl boolEqObs` (`b = false`). -/
def oneObjectBoolCompleteInstance (b : Bool) : CompleteLocalGlobalSystem where
  toLocalGlobalSystem :=
    gaugeHolonomyInstance (oneObject boolEqObs (cond b negIso (PresIso.refl boolEqObs)))
  complete_gluing := by
    intro noObs
    cases b with
    | false =>
        refine ⟨⟨fun _ => boolPair, ?_⟩⟩
        intro u v h
        cases u; cases v; cases h
        exact mapPair_refl boolEqObs boolPair
    | true =>
        let loop : Walk (oneObject boolEqObs negIso) () () :=
          Walk.fwd (D := oneObject boolEqObs negIso) () (Walk.nil (D := oneObject boolEqObs negIso) ())
        have hobs : (gaugeHolonomyInstance (oneObject boolEqObs negIso)).ObstructionWitness :=
          ⟨(), fun q => ⟨loop, negIso_moves q⟩⟩
        exact (noObs hobs).elim

/-- Concrete gauge holonomy obstructions inside `gaugeHolonomyInstance`: both `xorParallelFamily`
and the 4-site 2-label square `flipFamily boolEqObs negIso squareAdj` satisfy `LocalFine` and carry
explicit closed-walk obstruction witnesses refuting `GlobalExists`. -/
theorem gaugeHolonomy_xor_and_square_obstructions :
    (gaugeHolonomyInstance xorParallelFamily).LocalFine ∧
    Nonempty (gaugeHolonomyInstance xorParallelFamily).ObstructionWitness ∧
    ¬ (gaugeHolonomyInstance xorParallelFamily).GlobalExists ∧
    (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).LocalFine ∧
    Nonempty (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).ObstructionWitness ∧
    ¬ (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).GlobalExists := by
  have hobsXor : (gaugeHolonomyInstance xorParallelFamily).ObstructionWitness :=
    ⟨(), fun q => ⟨xorNegArrowWalk, by
      rw [← walkWPath_mapPair xorNegArrowWalk q, walkIso_xorNegArrowWalk]
      exact xorNegPath_moves_pair q⟩⟩
  have hobsSq : (gaugeHolonomyInstance (flipFamily boolEqObs negIso squareAdj)).ObstructionWitness :=
    ⟨.c01, fun q => ⟨squareWalk boolEqObs negIso, by
      rw [squareWalk_transport boolEqObs negIso q]
      exact negIso_moves q⟩⟩
  exact ⟨fun _ => ⟨⟨(false, true), fun hh => Bool.noConfusion hh⟩⟩,
         ⟨hobsXor⟩,
         LocalGlobalSystem.no_global_of_obstruction _ hobsXor,
         fun _ => ⟨boolPair⟩,
         ⟨hobsSq⟩,
         LocalGlobalSystem.no_global_of_obstruction _ hobsSq⟩

/-! ## 5. Constructive discharge of `OWE-33`: closure obstruction equivalence -/

theorem loopFixed_iff_freeClosure (D : HFamily) (a : D.Obj)
    (q : NonZeroPair (D.obs a)) :
    LoopFixed D a q ↔ LoopFixed (freeClosure D) a q := by
  constructor
  · intro hfix W
    have hex : ∃ w : Walk D a a, ∀ p, w.transport p = W.transport p :=
      (freeClosure_natural_and_loops (D := D)).2 a W.transport |>.mpr ⟨W, fun _ => rfl⟩
    obtain ⟨w, hw⟩ := hex
    exact (hw q).symm.trans (hfix w)
  · intro hfix w
    have hex : ∃ W : Walk (freeClosure D) a a, ∀ p, W.transport p = w.transport p := by
      obtain ⟨W, hW⟩ := (freeClosure_natural_and_loops (D := D)).2 a w.transport |>.mp ⟨w, fun _ => rfl⟩
      exact ⟨W, hW⟩
    obtain ⟨W, hW⟩ := hex
    exact (hW q).symm.trans (hfix W)

theorem loopFixed_iff_relatedClosure (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj) (q : NonZeroPair (D.obs a)) :
    LoopFixed D a q ↔ LoopFixed (relatedClosure D E sound) a q := by
  constructor
  · intro hfix W
    obtain ⟨w, hw⟩ :=
      (relatedClosure_closed_walk_actions_iff D E sound a W.transport).mpr ⟨W, fun _ => rfl⟩
    exact (hw q).symm.trans (hfix w)
  · intro hfix w
    obtain ⟨W, hW⟩ :=
      (relatedClosure_closed_walk_actions_iff D E sound a w.transport).mp ⟨w, fun _ => rfl⟩
    exact (hW q).symm.trans (hfix W)

theorem localLoopPairs_iff_closures (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) :
    (LocalLoopPairs D ↔ LocalLoopPairs (freeClosure D)) ∧
    (LocalLoopPairs D ↔ LocalLoopPairs (relatedClosure D E sound)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_freeClosure D a (p a)).mp (hp a)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_freeClosure D a (p a)).mpr (hp a)⟩
  · constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_relatedClosure D E sound a (p a)).mp (hp a)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, fun a => (loopFixed_iff_relatedClosure D E sound a (p a)).mpr (hp a)⟩

/-- `OWE-33` (`obstruction_witness_under_closure_terms` -> `DISCHARGED_BY DER-14502`):
in `S0_lean_core_host`, root loop-obstruction witness inhabitation and global natural-section
existence are constructively equivalent across `D`, `freeClosure D`, and `relatedClosure D E sound`. -/
theorem owe33_closure_obstruction_iff (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj) :
    ((∀ q : NonZeroPair (D.obs a), ∃ w : Walk D a a, w.transport q ≠ q) ↔
      (∀ q : NonZeroPair ((freeClosure D).obs a), ∃ W : Walk (freeClosure D) a a, W.transport q ≠ q)) ∧
    ((∀ q : NonZeroPair (D.obs a), ∃ w : Walk D a a, w.transport q ≠ q) ↔
      (∀ q : NonZeroPair ((relatedClosure D E sound).obs a),
        ∃ W : Walk (relatedClosure D E sound) a a, W.transport q ≠ q)) ∧
    ((∃ s : HSec D, HIsNatural D s) ↔
      (∃ s : HSec (freeClosure D), HIsNatural (freeClosure D) s)) ∧
    ((∃ s : HSec D, HIsNatural D s) ↔
      (∃ s : HSec (relatedClosure D E sound), HIsNatural (relatedClosure D E sound) s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hobs q
      obtain ⟨w, hw⟩ := hobs q
      obtain ⟨W, hW⟩ :=
        (freeClosure_natural_and_loops (D := D)).2 a w.transport |>.mp ⟨w, fun _ => rfl⟩
      exact ⟨W, fun heq => hw ((hW q).symm.trans heq)⟩
    · intro hobs q
      obtain ⟨W, hW⟩ := hobs q
      obtain ⟨w, hw⟩ :=
        (freeClosure_natural_and_loops (D := D)).2 a W.transport |>.mpr ⟨W, fun _ => rfl⟩
      exact ⟨w, fun heq => hW ((hw q).symm.trans heq)⟩
  · constructor
    · intro hobs q
      obtain ⟨w, hw⟩ := hobs q
      obtain ⟨W, hW⟩ :=
        (relatedClosure_closed_walk_actions_iff D E sound a w.transport).mp ⟨w, fun _ => rfl⟩
      exact ⟨W, fun heq => hw ((hW q).symm.trans heq)⟩
    · intro hobs q
      obtain ⟨W, hW⟩ := hobs q
      obtain ⟨w, hw⟩ :=
        (relatedClosure_closed_walk_actions_iff D E sound a W.transport).mpr ⟨W, fun _ => rfl⟩
      exact ⟨w, fun heq => hW ((hw q).symm.trans heq)⟩
  · exact ⟨fun ⟨s, hs⟩ => ⟨s, (heterogeneous_closure_naturality D s).mp hs⟩,
           fun ⟨s, hs⟩ => ⟨s, (heterogeneous_closure_naturality D s).mpr hs⟩⟩
  · exact ⟨fun ⟨s, hs⟩ => ⟨s, (related_closure_naturality D E sound s).mp hs⟩,
           fun ⟨s, hs⟩ => ⟨s, (related_closure_naturality D E sound s).mpr hs⟩⟩

/-! ## 6. Constructive routed gluing vs `OWE-28` (`SignPropFamily` priced at `WLEM`) -/

/-- Explicit component representatives and routes for `D : HFamily`. -/
structure ComponentRoutes (D : HFamily) where
  Comp : Type
  rep : Comp → D.Obj
  compOf : D.Obj → Comp
  rightInv : ∀ c : Comp, compOf (rep c) = c
  route : ∀ a : D.Obj, Walk D (rep (compOf a)) a
  sameComp : ∀ {a b : D.Obj}, D.Hom a b → compOf a = compOf b

/-- With supplied `ComponentRoutes D`, `LocalLoopPairs D` glues constructively to a natural section
in `S0_lean_core_host` without `WLEM`. -/
theorem routed_gluing_constructive (D : HFamily) (R : ComponentRoutes D)
    (hloc : LocalLoopPairs D) :
    ∃ s : HSec D, HIsNatural D s := by
  obtain ⟨p, hp⟩ := hloc
  obtain ⟨s, hs, _, _⟩ :=
    (component_values_iff_unique_section (D := D) R.rep R.compOf R.rightInv R.route R.sameComp
      (fun c => p (R.rep c))).mp (fun c => hp (R.rep c))
  exact ⟨s, hs⟩

/-- Public sign-tagged arrow witness between `false` and `true` indexed by `p : Prop`. -/
inductive SignWitness (p : Prop) : Type where
  | agree : p → SignWitness p
  | disagree : (¬ p) → SignWitness p

def signWitnessIso {p : Prop} : SignWitness p → PresIso boolEqObs boolEqObs
  | .agree _ => PresIso.refl boolEqObs
  | .disagree _ => negIso

theorem signWitnessIso_eq {p : Prop} (u v : SignWitness p) :
    signWitnessIso u = signWitnessIso v := by
  cases u with
  | agree hp =>
      cases v with
      | agree _ => rfl
      | disagree hnp => exact (hnp hp).elim
  | disagree hnp =>
      cases v with
      | agree hp => exact (hnp hp).elim
      | disagree _ => rfl

/-- Public two-object proposition-indexed family pricing `OWE-28` at `WLEM`. -/
abbrev SignPropFamily (p : Prop) : HFamily where
  Obj := Bool
  car _ := Bool
  res _ := Bool
  obs _ := boolEqObs
  Hom
    | false, true => SignWitness p
    | _, _ => Empty
  iso
    | false, true, h => signWitnessIso h
    | false, false, h => h.elim
    | true, false, h => h.elim
    | true, true, h => h.elim

def signHomExtract {p : Prop} {a b : Bool} : (SignPropFamily p).Hom a b → SignWitness p :=
  match a, b with
  | false, true => id
  | false, false => Empty.elim
  | true, false => Empty.elim
  | true, true => Empty.elim

def signBasedSection {p : Prop} (root : Bool) (h : SignWitness p) : HSec (SignPropFamily p)
  | false => cond root ((signWitnessIso h).symm.mapPair boolPair) boolPair
  | true => cond root boolPair ((signWitnessIso h).mapPair boolPair)

theorem signBasedSection_at {p : Prop} (root : Bool) (h : SignWitness p) :
    signBasedSection root h root = boolPair := by
  cases root <;> rfl

theorem signBasedSection_natural {p : Prop} (root : Bool) (h : SignWitness p) :
    HIsNatural (SignPropFamily p) (signBasedSection root h) := by
  intro a b g
  cases a <;> cases b
  · exact g.elim
  · change (signWitnessIso g).mapPair (signBasedSection root h false) = signBasedSection root h true
    rw [signWitnessIso_eq g h]
    cases root
    · rfl
    · exact mapPair_symm_right (signWitnessIso h) boolPair
  · exact g.elim
  · exact g.elim

theorem signLoop_fixes_boolPair_aux {p : Prop} :
    ∀ {a b : Bool} (w : Walk (SignPropFamily p) a b),
      a = b → w.transport boolPair = boolPair
  | _, _, .nil _, _ => rfl
  | a, _, .fwd g tail, rfl => by
      have hnat := signBasedSection_natural a (signHomExtract g)
      have holds := transport_of_natural hnat (.fwd g tail)
      rwa [signBasedSection_at] at holds
  | a, _, .bwd g tail, rfl => by
      have hnat := signBasedSection_natural a (signHomExtract g)
      have holds := transport_of_natural hnat (.bwd g tail)
      rwa [signBasedSection_at] at holds

theorem signLoop_fixes_boolPair {p : Prop} {a : Bool}
    (w : Walk (SignPropFamily p) a a) : w.transport boolPair = boolPair :=
  signLoop_fixes_boolPair_aux w rfl

/-- Every `SignPropFamily p` satisfies `LocalLoopPairs` constructively in `S0_lean_core_host`. -/
theorem signPropFamily_localLoopPairs (p : Prop) :
    LocalLoopPairs (SignPropFamily p) :=
  ⟨fun _ => boolPair, fun _ w => signLoop_fixes_boolPair w⟩

/-- Guard A witness: on `SignPropFamily p`, the loop-movement `ObstructionWitness` of
`gaugeHolonomyInstance` is always uninhabited, so unrouted completeness cannot hold without `WLEM`. -/
theorem signPropFamily_loopObstruction_empty (p : Prop) :
    ¬ Nonempty (gaugeHolonomyInstance (SignPropFamily p)).ObstructionWitness := by
  rintro ⟨⟨a, hmove⟩⟩
  exact (hmove boolPair).property (signLoop_fixes_boolPair (hmove boolPair).val)

/-- Exact logical price of `OWE-28` (`holonomy_root_choice_terms` -> `PRICED` by `WLEM` / `DER-14502`):
unrouted natural-section gluing on `SignPropFamily` holds for all `p : Prop` if and only if weak
excluded middle `∀ p : Prop, ¬ p ∨ ¬¬ p` holds. -/
theorem unrestrictedGluing_on_signFamilies_iff_wlem :
    (∀ p : Prop, LocalLoopPairs (SignPropFamily p) →
      ∃ s : HSec (SignPropFamily p), HIsNatural (SignPropFamily p) s) ↔
    (∀ p : Prop, ¬ p ∨ ¬¬ p) := by
  constructor
  · intro hglue p
    obtain ⟨s, hs⟩ := hglue p (signPropFamily_localLoopPairs p)
    by_cases heq : (s false).val.1 = (s true).val.1
    · right
      intro hnp
      have he := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
        (hs false true (SignWitness.disagree hnp))
      change (!(s false).val.1) = (s true).val.1 at he
      rw [← heq] at he
      exact (show ∀ b : Bool, (!b) ≠ b from by decide) (s false).val.1 he
    · left
      intro hp
      have he := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
        (hs false true (SignWitness.agree hp))
      exact heq he
  · intro hwlem p _
    rcases hwlem p with hnp | hnnp
    · refine ⟨fun b => cond b (negIso.mapPair boolPair) boolPair, ?_⟩
      intro a b g
      cases a <;> cases b
      · exact g.elim
      · cases g with
        | agree hp => exact (hnp hp).elim
        | disagree _ => rfl
      · exact g.elim
      · exact g.elim
    · refine ⟨fun _ => boolPair, ?_⟩
      intro a b g
      cases a <;> cases b
      · exact g.elim
      · cases g with
        | agree _ => exact mapPair_refl boolEqObs boolPair
        | disagree hnp => exact (hnnp hnp).elim
      · exact g.elim
      · exact g.elim

/-- Unrestricted gluing across all `HFamily` instances entails `WLEM` (`DER-361` + `SignPropFamily`). -/
theorem owe28_unrestrictedGluing_implies_wlem (h : UnrestrictedGluing) :
    ∀ p : Prop, ¬ p ∨ ¬¬ p :=
  unrestricted_gluing_implies_weak_excluded_middle h

/-! ## 7. Finite Heyting truth-value separation (3-chain control vs `Fork5`) -/

/-- Five upsets of the 3-world Kripke fork `r <= l`, `r <= t`:
`0 = ∅`, `1 = {l}`, `2 = {t}`, `3 = {l, t}`, `4 = {r, l, t}` (top). -/
def fork5Meet (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 0, _ | _, 0 => 0
  | 4, _ => b
  | _, 4 => a
  | 1, 1 | 1, 3 | 3, 1 => 1
  | 2, 2 | 2, 3 | 3, 2 => 2
  | 3, 3 => 3
  | _, _ => 0

def fork5Join (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 4, _ | _, 4 => 4
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 3

/-- Heyting implication table for `Fork5`: `fork5Imp a b` is the largest upset `c`
(with `≤` read as `fork5Meet c d = c`) such that `fork5Meet a c ≤ b`; the adjunction
is proved in `fork5_heyting_completion`, not assumed from this description. -/
def fork5Imp (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 0, _ => 4
  | 1, 1 | 1, 3 | 1, 4 => 4
  | 1, _ => 2
  | 2, 2 | 2, 3 | 2, 4 => 4
  | 2, _ => 1
  | 3, 0 => 0
  | 3, 1 => 1
  | 3, 2 => 2
  | 3, _ => 4
  | 4, _ => b
  | _, _ => 0

/-- Negation table in `Fork5`; proved equal to `fork5Imp a 0` and a pseudocomplement
in `fork5_heyting_completion` / `fork5_neg_pseudocomplement`. -/
def fork5Neg (a : Fin 5) : Fin 5 :=
  match a.val with
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 0

def fork5Wlem (a : Fin 5) : Fin 5 :=
  fork5Join (fork5Neg a) (fork5Neg (fork5Neg a))

/-- Negation table in the 3-element chain `{0 < 1 < 2}` (`0 ↦ 2`, otherwise `0`);
proved a pseudocomplement (for meet `chain3Meet`) in `chain3_neg_pseudocomplement` below. -/
def chain3Neg (a : Fin 3) : Fin 3 :=
  if a.val = 0 then 2 else 0

def chain3Join (a b : Fin 3) : Fin 3 :=
  if a.val ≤ b.val then b else a

/-- Meet table on the 3-chain; local definition rather than `min` on `Fin 3`
(no `Min (Fin n)` instance in pinned toolchain v4.33.0). -/
def chain3Meet (a b : Fin 3) : Fin 3 :=
  if a.val ≤ b.val then a else b

/-- Sharp finite Heyting witness: on the 3-chain `{0 < 1 < 2}`, `¬a ∨ ¬¬a = 2` (top) for all `a`,
whereas in the 5-element Kripke fork algebra `Fork5`, at `p = {l}` (`1 : Fin 5`), `¬p = {t}` (`2`),
`¬¬p = {l}` (`1`), and `¬p ∨ ¬¬p = {l, t}` (`3 ≠ 4`), failing to reach top `4`. -/
theorem fork5_heyting_wlem_separation :
    (finAllZ2 3 (fun a => chain3Join (chain3Neg a) (chain3Neg (chain3Neg a)) == 2) = true) ∧
    fork5Neg 1 = 2 ∧
    fork5Neg (fork5Neg 1) = 1 ∧
    fork5Wlem 1 = 3 ∧
    fork5Wlem 1 ≠ 4 := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- The `Fork5` operations satisfy exactly these lattice laws, checked exhaustively
on `Fin 5`: commutativity and associativity of meet and join, both absorption laws,
and meet-over-join distributivity. Bounds, join-over-meet distributivity, and the
implication adjunction are in `fork5_heyting_completion`; together the two
conjunctions are the bounded distributive-lattice + Heyting-implication laws for
the five-upset table (no structure instance is packaged). -/
theorem fork5_lattice_laws :
    (∀ a b : Fin 5, fork5Meet a b = fork5Meet b a) ∧
    (∀ a b : Fin 5, fork5Join a b = fork5Join b a) ∧
    (∀ a b c : Fin 5, fork5Meet (fork5Meet a b) c = fork5Meet a (fork5Meet b c)) ∧
    (∀ a b c : Fin 5, fork5Join (fork5Join a b) c = fork5Join a (fork5Join b c)) ∧
    (∀ a b : Fin 5, fork5Meet a (fork5Join a b) = a) ∧
    (∀ a b : Fin 5, fork5Join a (fork5Meet a b) = a) ∧
    (∀ a b c : Fin 5,
      fork5Meet a (fork5Join b c) = fork5Join (fork5Meet a b) (fork5Meet a c)) := by
  decide

/-- `fork5Neg a` is the pseudocomplement of `a`: `a ⊓ b = 0` iff `b ≤ ¬a`
(with `b ≤ ¬a` read as `fork5Meet b (fork5Neg a) = b`). -/
theorem fork5_neg_pseudocomplement :
    ∀ a b : Fin 5, fork5Meet a b = 0 ↔ fork5Meet b (fork5Neg a) = b := by
  decide

/-- Completion of the `Fork5` Heyting laws, checked exhaustively on `Fin 5`:
bounds (`0` bottom, `4` top for both operations), idempotence, join-over-meet
distributivity, `fork5Neg a = fork5Imp a 0`, and the implication adjunction
`a ∧ b ≤ c ↔ b ≤ (a ⇒ c)` with `x ≤ y` read as `fork5Meet x y = x`. -/
theorem fork5_heyting_completion :
    (∀ a : Fin 5, fork5Meet a 4 = a) ∧
    (∀ a : Fin 5, fork5Join a 0 = a) ∧
    (∀ a : Fin 5, fork5Meet a 0 = 0) ∧
    (∀ a : Fin 5, fork5Join a 4 = 4) ∧
    (∀ a : Fin 5, fork5Meet a a = a ∧ fork5Join a a = a) ∧
    (∀ a b c : Fin 5,
      fork5Join a (fork5Meet b c) = fork5Meet (fork5Join a b) (fork5Join a c)) ∧
    (∀ a : Fin 5, fork5Neg a = fork5Imp a 0) ∧
    (∀ a b c : Fin 5,
      fork5Meet (fork5Meet a b) c = fork5Meet a b ↔
        fork5Meet b (fork5Imp a c) = b) := by
  decide

/-- `chain3Neg a` is the pseudocomplement of `a` for meet `chain3Meet` on `Fin 3`:
`chain3Meet a b = 0` iff `b ≤ chain3Neg a` (read as `chain3Meet b (chain3Neg a) = b`). -/
theorem chain3_neg_pseudocomplement :
    ∀ a b : Fin 3, chain3Meet a b = 0 ↔ chain3Meet b (chain3Neg a) = b := by
  decide

end WitnessedDifference.LocalGlobalObstructionSchema
