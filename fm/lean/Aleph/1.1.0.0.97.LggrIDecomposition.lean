import Aleph.«1.1.0.0.112.LggrIZeroGate»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIDecomposition.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E7: exact source statements and constructive Omega count-proof reuse.
Original classical count proofs remain in the archive and audit-only replay. -/
namespace WitnessedDifference.LggrIDecomposition
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrIZeroGate.Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple

/-- Both current Omega identities give an additive partition without truncation. -/
theorem omega_egd_zdr_partition (samples : List EvaluatorGluingDefect.EvalTriple) :
    EvaluatorGluingDefect.egd samples + EvaluatorGluingDefect.cnt EvaluatorGluingDefect.zdr samples = samples.length := by
  have he := EvaluatorGluingDefect.egd_eq_ngd_add_pgd samples
  have hp := EvaluatorGluingDefect.defect_kinds_partition_length samples
  omega

/-- A second derivation of both source conjuncts from current remote Omega. -/
theorem source_decomposition_from_omega (samples : List EvalTriple) :
    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧
    egdCount samples + classCount isZDRTriple samples = samples.length := by
  constructor
  · rw [LggrIZeroGate.source_egd_count,source_class_count samples _ _ source_ngd,
      source_class_count samples _ _ source_pgd]
    exact EvaluatorGluingDefect.egd_eq_ngd_add_pgd (samples.map toOmega)
  · rw [LggrIZeroGate.source_egd_count,source_class_count samples _ _ source_zdr]
    have h := omega_egd_zdr_partition (samples.map toOmega)
    simpa only [List.length_map] using h

theorem source_subtraction_from_omega (samples : List EvalTriple) :
    egdCount samples = samples.length - classCount isZDRTriple samples := by
  rw [LggrIZeroGate.source_egd_count,source_class_count samples _ _ source_zdr]
  have h := EvaluatorGluingDefect.egd_eq_length_sub_zdr (samples.map toOmega)
  simpa only [List.length_map] using h

/-- These bounds follow from the additive equations, not from truncated subtraction. -/
theorem source_count_bounds (samples : List EvalTriple) :
    egdCount samples ≤ samples.length ∧
    classCount isNGDTriple samples ≤ egdCount samples ∧
    classCount isPGDTriple samples ≤ egdCount samples ∧
    classCount isZDRTriple samples ≤ samples.length := by
  rcases source_decomposition_from_omega samples with ⟨he,hp⟩
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem empty_decomposition :
    egdCount [] = 0 ∧ classCount isNGDTriple [] = 0 ∧
    classCount isPGDTriple [] = 0 ∧ classCount isZDRTriple [] = 0 := ⟨rfl,rfl,rfl,rfl⟩

/-- Natural subtraction by itself admits an inconsistent supplied count record. -/
theorem truncated_subtraction_is_insufficient :
    (0 : Nat) = 1 - 2 ∧ ¬ ((0 : Nat) + 2 = 1) := by decide

namespace Source
theorem pointwise_egd_iff_ngd_or_pgd (t : EvalTriple) :
    isEGDTriple t = true ↔ isNGDTriple t = true ∨ isPGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :
    egdCount samples =
      classCount isNGDTriple samples + classCount isPGDTriple samples :=
  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).1

theorem egd_zdr_count_partition (samples : List EvalTriple) :
    egdCount samples + classCount isZDRTriple samples = samples.length :=
  (WitnessedDifference.LggrIDecomposition.source_decomposition_from_omega samples).2

theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :
    egdCount samples = samples.length - classCount isZDRTriple samples := by
  have h := egd_zdr_count_partition samples
  omega

end Source
open Source

theorem E7_egd_decomposition (samples : List EvalTriple) :
    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧
    egdCount samples + classCount isZDRTriple samples = samples.length :=
  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩

end WitnessedDifference.LggrIDecomposition
