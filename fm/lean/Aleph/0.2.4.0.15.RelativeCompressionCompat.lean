import Aleph.«1.2.0.0.8.ObsDescent»
import InformationTheory.RelativeCompression

/-!
# Aleph.«0.2.4.0.15.RelativeCompressionCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/RelativeCompressionCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.RelativeCompressionCompat

theorem signature_eq : RelativeCompression.SigEq = Compression.SigEq := rfl

theorem pick_eq (D : List Nat) (P : Nat → Bool) :
    Reasoning.ObserverResolution.pick D P = Compression.pick D P := by
  induction D with
  | nil => rfl
  | cons a t ih => rw [Reasoning.ObserverResolution.pick_cons, Compression.pick_cons, ih]

theorem representative_eq : RelativeCompression.pQ = Compression.pQ := by
  funext D Q x
  unfold RelativeCompression.pQ Reasoning.ObserverResolution.pQ Compression.pQ
  rw [pick_eq]
  rfl

theorem pQ_exact : type_of% @Compression.pQ_exact := by
  rw [← representative_eq, ← signature_eq]
  exact RelativeCompression.pQ_exact

theorem pQ_adequate : type_of% @Compression.pQ_adequate := by
  rw [← representative_eq]
  exact RelativeCompression.pQ_adequate

theorem pQ_coarsest : type_of% @Compression.pQ_coarsest := by
  rw [← representative_eq]
  exact RelativeCompression.pQ_coarsest

theorem descent_witness : type_of% @Compression.descent_witness :=
  @RelativeCompression.descent_witness

theorem absolute_adequacy_iff_injective : type_of% @Compression.absolute_adequacy_iff_injective :=
  @RelativeCompression.absolute_adequacy_iff_injective

theorem dup_no_refine : type_of% @Compression.dup_no_refine :=
  @RelativeCompression.dup_no_refine

theorem postcompose_no_refine : type_of% @Compression.postcompose_no_refine :=
  @RelativeCompression.postcompose_no_refine

theorem refinement_not_unique : type_of% @Compression.refinement_not_unique :=
  @RelativeCompression.refinement_not_unique

theorem refinement_tie : type_of% @Compression.refinement_tie :=
  @RelativeCompression.refinement_tie

theorem strictChain_iff (D : List Nat) :
    ∀ L, RelativeCompression.StrictChain D L ↔ Compression.StrictChain D L
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: q :: t => and_congr Iff.rfl (strictChain_iff D (q :: t))

theorem chain_bounded : type_of% @Compression.chain_bounded :=
  fun D hD L hc => RelativeCompression.chain_bounded D hD L ((strictChain_iff D L).mpr hc)

theorem classConstant_iff_fiberConstant_all : type_of% @ObsDescent.classConstant_iff_fiberConstant_all :=
  @RelativeCompression.classConstant_iff_fiberConstant_all

theorem descend_iff_factorsOn_all : type_of% @ObsDescent.descend_iff_factorsOn_all :=
  @RelativeCompression.descend_iff_factorsOn_all

theorem fiberConstant_fixed_D_not_classConstant : type_of% @ObsDescent.fiberConstant_fixed_D_not_classConstant :=
  @RelativeCompression.fiberConstant_fixed_D_not_classConstant

#print axioms signature_eq
#print axioms pick_eq
#print axioms representative_eq
#print axioms pQ_exact
#print axioms pQ_adequate
#print axioms pQ_coarsest
#print axioms descent_witness
#print axioms absolute_adequacy_iff_injective
#print axioms dup_no_refine
#print axioms postcompose_no_refine
#print axioms refinement_not_unique
#print axioms refinement_tie
#print axioms strictChain_iff
#print axioms chain_bounded
#print axioms classConstant_iff_fiberConstant_all
#print axioms descend_iff_factorsOn_all
#print axioms fiberConstant_fixed_D_not_classConstant

end OmegaCodexEschaton.RelativeCompressionCompat
