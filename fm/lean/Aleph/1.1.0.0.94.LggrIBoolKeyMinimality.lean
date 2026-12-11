import Aleph.«1.1.0.0.98.LggrIDefectKindNormalForm»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIBoolKeyMinimality.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIBoolKeyMinimality
open WitnessedDifference LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrIPacketInsufficiency.Source LggrILocalQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source LggrIZeroGate.Source PaperAE004
namespace Source
theorem three_pairwise_distinct_diagnostic_classes :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          allGreenTriple localRedGlobalRedTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          lggrTriple localRedGlobalRedTriple := by
  change ¬ sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true ∧
    ¬ sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true ∧
    ¬ sameDiagnosticDashboardDiff lggrTriple localRedGlobalRedTriple = true
  decide

theorem bool_dashboard_cannot_be_exact_diagnostic_dashboard :
    ¬ (∃ f : EvalTriple → Bool,
        ∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro ⟨f,hf⟩
  obtain ⟨h1,h2,h3⟩ := three_pairwise_distinct_diagnostic_classes
  rcases EvaluatorGluingDefect.pigeon_three (f allGreenTriple) (f lggrTriple) (f localRedGlobalRedTriple) with h | h | h
  · exact h1 ((hf _ _).mp h)
  · exact h2 ((hf _ _).mp h)
  · exact h3 ((hf _ _).mp h)

theorem exact_diagnostic_dashboard_needs_non_bool_key :
    ∀ f : EvalTriple → Bool,
      ¬ (∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro f hf
  exact bool_dashboard_cannot_be_exact_diagnostic_dashboard ⟨f, hf⟩
end Source
open Source

theorem E16_bool_dashboard_cannot_be_exact :
    ¬ ∃ key : EvalTriple → Bool,
      ∀ x y : EvalTriple, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=
  bool_dashboard_cannot_be_exact_diagnostic_dashboard

theorem named_witness_correspondence :
    toOmega allGreenTriple = EvaluatorGluingDefect.tAllGreen ∧
    toOmega lggrTriple = EvaluatorGluingDefect.tLggr ∧
    toOmega localRedGlobalRedTriple = EvaluatorGluingDefect.tRed := ⟨rfl,rfl,rfl⟩

theorem three_classes_via_omega :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple localRedGlobalRedTriple ∧
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel lggrTriple localRedGlobalRedTriple := by
  obtain ⟨h1,h2,h3⟩ := EvaluatorGluingDefect.three_distinct_diag_classes
  exact ⟨fun h => h1 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),
    fun h => h2 ((LggrIDiagnosticQuotient.source_relation _ _).mp h),
    fun h => h3 ((LggrIDiagnosticQuotient.source_relation _ _).mp h)⟩


theorem source_no_bool_key_via_omega :
    ¬ ∃ key : EvalTriple → Bool, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  intro ⟨key,h⟩
  apply EvaluatorGluingDefect.no_bool_key_exact
  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩
  intro x y
  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans
    (LggrIDiagnosticQuotient.source_relation _ _)
  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔
    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =
    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh
  simpa only [LggrILocalQuotient.to_fromOmega] using hh

theorem source_no_three_key_via_omega :
    ¬ ∃ key : EvalTriple → Fin 3, ∀ x y, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  intro ⟨key,h⟩
  apply EvaluatorGluingDefect.no_three_valued_key_exact
  refine ⟨fun x => key (LggrILocalQuotient.fromOmega x),?_⟩
  intro x y
  have hh := (h (LggrILocalQuotient.fromOmega x) (LggrILocalQuotient.fromOmega y)).trans
    (LggrIDiagnosticQuotient.source_relation _ _)
  change key (LggrILocalQuotient.fromOmega x) = key (LggrILocalQuotient.fromOmega y) ↔
    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega x)) =
    EvaluatorGluingDefect.diagClass (toOmega (LggrILocalQuotient.fromOmega y)) at hh
  simpa only [LggrILocalQuotient.to_fromOmega] using hh

def sourceKey4 (x : EvalTriple) : Fin 4 := EvaluatorGluingDefect.key4 (toOmega x)
theorem source_key4_exact (x y : EvalTriple) :
    sourceKey4 x = sourceKey4 y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=
  (EvaluatorGluingDefect.key4_exact (toOmega x) (toOmega y)).trans (LggrIDiagnosticQuotient.source_relation x y).symm


def sourceKeyFactor : SourceQuotient → Fin 4 :=
  Quotient.lift sourceKey4 (fun x y h => (source_key4_exact x y).mpr h)
def keyRepresentative (k : Fin 4) : EvalTriple :=
  ⟨k.val/2 == 1,k.val/2 == 1,k.val%2 == 1⟩
def classForKey (k : Fin 4) : SourceQuotient :=
  OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (keyRepresentative k)
theorem key_representative_roundtrip (k : Fin 4) : sourceKey4 (keyRepresentative k) = k := by
  revert k
  decide
theorem key_factor_mk (x : EvalTriple) :
    sourceKeyFactor (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = sourceKey4 x := rfl
theorem key_factor_right_inverse (k : Fin 4) : sourceKeyFactor (classForKey k) = k :=
  key_representative_roundtrip k
theorem key_factor_left_inverse (q : SourceQuotient) : classForKey (sourceKeyFactor q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Quotient.sound
  apply (source_key4_exact _ _).mp
  exact key_representative_roundtrip (sourceKey4 x)


theorem representatives_distinct (k l : Fin 4) (h : k ≠ l) :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel (keyRepresentative k) (keyRepresentative l) := by
  intro hz
  have hh := (source_key4_exact _ _).mpr hz
  rw [key_representative_roundtrip,key_representative_roundtrip] at hh
  exact h hh

theorem source_key_factor_unique (F : SourceQuotient → Fin 4)
    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = sourceKey4 x) :
    F = sourceKeyFactor :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) sourceKey4
    (fun x y h => (source_key4_exact x y).mpr h) F hF

def omegaKeyFactor : OmegaQuotient → Fin 4 :=
  OmegaCodex.ZeroEquivalence.unaryFactor omegaDiagnosticSetoid EvaluatorGluingDefect.key4
    (fun x y h => (EvaluatorGluingDefect.key4_exact x y).mpr h)

theorem omega_key_factor_mk (x : EvaluatorGluingDefect.EvalTriple) :
    omegaKeyFactor (Quotient.mk omegaDiagnosticSetoid x) = EvaluatorGluingDefect.key4 x := rfl

theorem key_factor_correspondence (q : SourceQuotient) :
    sourceKeyFactor q = omegaKeyFactor (toOmegaQuotient q) := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem quotient_no_bool_key :
    ¬ ∃ f : SourceQuotient → Bool, ∀ q r, f q = f r ↔ q = r := by
  intro ⟨f,h⟩
  apply source_no_bool_key_via_omega
  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩
  intro x y
  constructor
  · intro hh
    exact Quotient.exact ((h _ _).mp hh)
  · intro hh
    exact (h _ _).mpr (Quotient.sound hh)

theorem quotient_no_three_key :
    ¬ ∃ f : SourceQuotient → Fin 3, ∀ q r, f q = f r ↔ q = r := by
  intro ⟨f,h⟩
  apply source_no_three_key_via_omega
  refine ⟨fun x => f (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x),?_⟩
  intro x y
  constructor
  · intro hh
    exact Quotient.exact ((h _ _).mp hh)
  · intro hh
    exact (h _ _).mpr (Quotient.sound hh)

end WitnessedDifference.LggrIBoolKeyMinimality
