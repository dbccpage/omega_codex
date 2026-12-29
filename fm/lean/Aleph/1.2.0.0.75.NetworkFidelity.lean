import Aleph.«0.4.4.0.149.NoOutsideFidelity»
import Aleph.«0.4.4.0.41.EndogenousFidelityGenerator»
import WitnessedDifference.NaturalSectionHolonomy
import Aleph.Discovery.ProjectionObstruction.ProjectionFactor

/-!
# Aleph.«1.2.0.0.75.NetworkFidelity»

AuthorityEffect: None.

Relocated from `0.2.4.0.4.NetworkFidelity.lean`.

Restates `fm/lean/AnomalonCosmos/U0/NetworkFidelity.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.1.3.0.1.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-! Transporting the maintained natural-section walks into the frozen fidelity network. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.NetworkFidelity
open WitnessedDifference.FamilyClosureNaturality WitnessedDifference.NaturalSectionHolonomy
open PresentationDescent FidelityClosure

def pairNetwork (D : HFamily) : TranslationNetwork where
  Index := D.Obj
  Carrier i := NonZeroPair (D.obs i)
  Attempt := D.Hom
  pair := fun {i j} h => {
    forward := fun x => some ((D.iso i j h).mapPair x)
    backward := fun x => some ((D.iso i j h).symm.mapPair x) }

def edgeRealization {D : HFamily} {i j : D.Obj} (h : D.Hom i j) :
    Totalization ((pairNetwork D).pair h) :=
  ⟨(D.iso i j h).mapPair, (D.iso i j h).symm.mapPair, fun _ => rfl, fun _ => rfl⟩

theorem edge_coherent {D : HFamily} {i j : D.Obj} (h : D.Hom i j) :
    RoundTripCoherent (edgeRealization (D := D) h) :=
  ⟨mapPair_symm_left (D.iso i j h), mapPair_symm_right (D.iso i j h)⟩

theorem edge_reachable {D : HFamily} {i j : D.Obj} (h : D.Hom i j) :
    FidelityRel (pairNetwork D) i j :=
  EndogenousFidelityGenerator.admitted_step_has_fidelity_path
    ⟨h, edgeRealization (D := D) h, edge_coherent (D := D) h⟩

def edgePath {D : HFamily} {i j : D.Obj} (h : D.Hom i j) :
    FidelityPath (pairNetwork D) i j :=
  .step h (edgeRealization (D := D) h) (edge_coherent (D := D) h)

def walkPath {D : HFamily} : {i j : D.Obj} → Walk D i j → FidelityPath (pairNetwork D) i j
  | _, _, .nil a => FidelityPath.refl (N := pairNetwork D) a
  | _, _, .fwd h rest => .trans (edgePath (D := D) h) (walkPath rest)
  | _, _, .bwd h rest => .trans (.symm (edgePath (D := D) h)) (walkPath rest)

theorem walk_action {D : HFamily} {i j : D.Obj} (w : Walk D i j)
    (x : NonZeroPair (D.obs i)) : (walkPath w).toBij.fwd x = w.transport x := by
  induction w with
  | nil => rfl
  | fwd h _ ih => exact ih ((D.iso _ _ h).mapPair x)
  | bwd h _ ih => exact ih ((D.iso _ _ h).symm.mapPair x)

theorem moved_loop_blocks {D : HFamily} {i : D.Obj} (w : Walk D i i)
    (x : NonZeroPair (D.obs i)) (moved : w.transport x ≠ x) :
    ¬ Nonempty (FaithfulNetworkDescent (pairNetwork D)) :=
  holonomy_residual_refuses_faithful_network_descent
    ⟨i, walkPath w, x, fun fixed => moved ((walk_action w x).symm.trans fixed)⟩

theorem four_label_boundary :
    (∃ s : HSec fourFamily, HIsNatural fourFamily s) ∧
      ¬ Nonempty (FaithfulNetworkDescent (pairNetwork fourFamily)) :=
  ⟨⟨fun _ => pair23, constant23_natural⟩,
    moved_loop_blocks (D := fourFamily) (squareWalk (eqObs (Fin 4)) swapLowIso)
      pair01 fourWalk_moves_pair01⟩

/-- One support, two full records, and a larger report that distinguishes them. -/
theorem notes_split_report :
    ∃ w w' : Represented.World, Represented.supp w = Represented.supp w' ∧
      PresentationRelativity.supportNotesView w ≠ PresentationRelativity.supportNotesView w' := by
  obtain ⟨w, w', same, different, _⟩ := NoOutsideFidelity.support_fiber_contains_distinct_notes
  exact ⟨w, w', same, (PresentationRelativity.support_identifies_while_supportNotes_separates
    same different).2⟩

theorem support_fidelity_boundary (back : Represented.Supp → Represented.World) :
    ¬ Nonempty (FaithfulCommonDescent (NoOutsideFidelity.supportTotalization back)) :=
  NoOutsideFidelity.support_translation_never_faithfully_erases_index back

theorem operational_notes : type_of% @NoOutsideFidelity.notes_fiber_has_no_operational_authority :=
  @NoOutsideFidelity.notes_fiber_has_no_operational_authority

open ProjectionObstruction.Factorization in
theorem projection_cannot_read_leftover :
    ¬ ∃ read : State → Bool, ∀ s, read (retract s) = s.leftover := by
  rintro ⟨read, h⟩
  have a := h ⟨false, false⟩
  have b := h (ambientStep ⟨false, false⟩)
  exact Bool.noConfusion (a.symm.trans b)

#print axioms pairNetwork
#print axioms edgeRealization
#print axioms edge_coherent
#print axioms edge_reachable
#print axioms edgePath
#print axioms walkPath
#print axioms walk_action
#print axioms moved_loop_blocks
#print axioms four_label_boundary
#print axioms notes_split_report
#print axioms support_fidelity_boundary
#print axioms operational_notes
#print axioms projection_cannot_read_leftover

end OmegaCodexEschaton.NetworkFidelity
