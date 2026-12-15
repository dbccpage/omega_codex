import Aleph.«0.2.1.3.0.FiniteReportWidth»
import Aleph.«0.2.4.9.0.InstitutionRecovery»
import ReportFiberDescent
import Aleph.«0.8.1.0.8.PartitionAppendObstruction»
import Aleph.«0.8.1.0.4.LastLiteralReportReadout»

namespace Probe
open InstitutionalReasoning
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

theorem sameTest (r : X → Y) (d : X → Z) :
    FiberConstant r d = ReportFiberDescent.ConstantOnFibers r d := rfl

theorem transport (r : X → Y) (d : X → Z) :
    Recoverable r d ↔
    ∃ g : ReportFiberDescent.Image r → Z,
      (∀ x, g (ReportFiberDescent.lifted r x) = d x) ∧
      ∀ h : ReportFiberDescent.Image r → Z,
        (∀ x, h (ReportFiberDescent.lifted r x) = d x) → h = g :=
  (recoverable_iff_fiber_constant r d).trans
    (ReportFiberDescent.unique_decoder_iff r d).symm

open Aleph.FiniteReport.IR
theorem gap :
    partitionWord [7] = partitionWord [8] ∧
    partitionWord [7,7] ≠ partitionWord [8,7] :=
  partition_append_obstruction

#print axioms sameTest
#print axioms transport
#print axioms gap
#print axioms InstitutionalReasoning.recoverable_iff_fiber_constant
#print axioms ReportFiberDescent.unique_decoder_iff
end Probe

namespace Probe
universe u v w
-- A failed reflexivity check can still be a theorem of equivalence.
theorem quotientIff {X : Type u} {Y : Type v} {Z : Type w}
    (r : X → Y) (d : X → Z) :
    InstitutionalReasoning.Recoverable r d ↔ ReportFiberDescent.ConstantOnFibers r d :=
  InstitutionalReasoning.recoverable_iff_fiber_constant r d
#print axioms quotientIff
end Probe

namespace Probe
-- The total decoder has an extra requirement on an unobserved report.
theorem separated :
    ReportFiberDescent.ConstantOnFibers (Empty.elim : Empty → Unit) (id : Empty → Empty) ∧
    ¬ Anomalon.Reports.Factors (Empty.elim : Empty → Unit) (id : Empty → Empty) :=
  ⟨(fun x => nomatch x), fun ⟨g,_⟩ => Empty.elim (g ())⟩
#print axioms separated
end Probe

namespace Probe
open InstitutionalReasoning Aleph.Discovery.TransformationDescent
-- A transfer test for a classified relation. It covers the realized quotient.
theorem transportCriterion {X R : Type} (N : X → R) (E : X → X → Prop)
    (classifies : ∀ x y, N x = N y ↔ E x y) (T : X → X) :
    (∀ x y, E x y → E (T x) (T y)) ↔
    ∃ f : Image N → Image N, ∀ x, f (compress N x) = compress N (T x) := by
  rw [← adequate_iff_quotient]
  exact ⟨fun h x y e => (classifies _ _).mpr (h x y ((classifies x y).mp e)),
         fun h x y e => (classifies _ _).mp (h x y ((classifies x y).mpr e))⟩

open Aleph.FiniteReport.IR
-- Same operation, two candidate reports. The rich one has a concrete implementation.
theorem appendContrast :
    (¬ Descends partitionWord (· ++ [7])) ∧
    (∀ u v, combine (normalizeColumn u) (normalizeColumn v) = normalizeColumn (u ++ v)) :=
  ⟨no_partition_append_decoder, combine_normalizeColumn⟩
#print axioms transportCriterion
#print axioms appendContrast
end Probe
