/-!
# ANA-001 report factorization and added-information boundary

Direct proofs of the six ideas exposed by the supplied ShadowFactorization.lean
facade. No Legacy or Imported module is needed. The source, report, and target
types are supplied; the results are not restricted to finite carriers.

The quotient below identifies exactly equal report values. Its factorization
criterion does not authorize quotienting an arbitrary nontransitive comparison,
or define a decoder at report values outside the realized image. A successful
extra coordinate must supply a distinction that the old report did not retain.
-/

namespace Anomalon.ANA001.ReportBoundary

universe u v w z

def FiberConstant {Source : Type u} {Report : Type v} {Value : Type w}
    (report : Source → Report) (value : Source → Value) : Prop :=
  ∀ a b : Source, report a = report b → value a = value b

def reportSetoid {Source : Type u} {Report : Type v}
    (report : Source → Report) : Setoid Source where
  r a b := report a = report b
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }

abbrev ReportQuotient {Source : Type u} {Report : Type v}
    (report : Source → Report) := Quotient (reportSetoid report)

def reportClass {Source : Type u} {Report : Type v}
    (report : Source → Report) (source : Source) : ReportQuotient report :=
  Quotient.mk (reportSetoid report) source

/-- One lost required distinction blocks every total report-only decoder. -/
theorem shadow_collision_blocks_total_decoder
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value) (a b : Source)
    (hShadow : shadow a = shadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : Shadow → Value,
      ∀ source : Source, decode (shadow source) = value source := by
  rintro ⟨decode, hDecode⟩
  apply hValue
  rw [← hDecode a, ← hDecode b, hShadow]

/-- A supplied decoder forces its target to be constant on report fibers. -/
theorem shadow_factorization_implies_fiber_invariance
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value)
    (hFactor : ∃ decode : Shadow → Value,
      ∀ source : Source, decode (shadow source) = value source) :
    FiberConstant shadow value := by
  obtain ⟨decode, hDecode⟩ := hFactor
  intro a b hShadow
  rw [← hDecode a, ← hDecode b, hShadow]

/-- Constructive descent to the report-equality quotient, without choosing representatives. -/
theorem shadow_quotient_descent_iff_fiber_invariance
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value) :
    (∃ decode : ReportQuotient shadow → Value,
      ∀ source : Source, decode (reportClass shadow source) = value source)
      ↔ FiberConstant shadow value := by
  constructor
  · rintro ⟨decode, hDecode⟩ a b hShadow
    have hClass : reportClass shadow a = reportClass shadow b :=
      Quotient.sound hShadow
    exact (hDecode a).symm.trans ((congrArg decode hClass).trans (hDecode b))
  · intro hConstant
    exact ⟨Quotient.lift value hConstant, fun _ => rfl⟩

/-- Postcomposition cannot recover a distinction already lost by the fine report. -/
theorem shadow_coarsening_cannot_repair_collision
    {Source : Type u} {FineShadow : Type v} {CoarseShadow : Type z} {Value : Type w}
    (fineShadow : Source → FineShadow) (coarsen : FineShadow → CoarseShadow)
    (value : Source → Value) (a b : Source)
    (hFineCollision : fineShadow a = fineShadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : CoarseShadow → Value,
      ∀ source : Source, decode (coarsen (fineShadow source)) = value source :=
  shadow_collision_blocks_total_decoder
    (fun source => coarsen (fineShadow source)) value a b
    (congrArg coarsen hFineCollision) hValue

/-- Any successful extra coordinate must separate this same-report/different-target pair. -/
theorem shadow_augmentation_must_separate_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Source → Shadow) (extra : Source → Extra) (value : Source → Value)
    (a b : Source) (hShadow : shadow a = shadow b) (hValue : value a ≠ value b)
    (decode : Shadow × Extra → Value)
    (hDecode : ∀ source : Source,
      decode (shadow source, extra source) = value source) : extra a ≠ extra b := by
  intro hExtra
  apply hValue
  rw [← hDecode a, ← hDecode b, hShadow, hExtra]

/-- An extra coordinate computed solely from the old report cannot repair its collision. -/
theorem shadow_derived_augmentation_cannot_repair_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Source → Shadow) (deriveExtra : Shadow → Extra) (value : Source → Value)
    (a b : Source) (hShadow : shadow a = shadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : Shadow × Extra → Value,
      ∀ source : Source,
        decode (shadow source, deriveExtra (shadow source)) = value source := by
  rintro ⟨decode, hDecode⟩
  exact (shadow_augmentation_must_separate_collision shadow
    (fun source => deriveExtra (shadow source)) value a b hShadow hValue
    decode hDecode) (congrArg deriveExtra hShadow)

end Anomalon.ANA001.ReportBoundary
