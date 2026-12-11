import Aleph.«1.2.0.0.36.OccasionNameVerdict»

/-!
# Aleph.«1.2.0.0.50.VerdictMinimum»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/VerdictMinimum.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.50.VerdictMinimum` is a filing address.
-/


open OmegaCodex.Cosmos.OccasionNameBinding OmegaCodex.Cosmos.OccasionNameVerdict

/-!
# Minimum report for a fixed speaker and occasion

The cost is the number of values realized by the report. The lower bound
requires confirmed, refuted, and unresolved histories. Both warrants are
recomputed on the report and agree with the full view at every history.
The three exemplars rule out every report with Boolean values.
-/

namespace OmegaCodex.Cosmos.VerdictMinimum
open OmegaCodex.Cosmos.EncounterPerformance

universe u v w

theorem same_report_same_warrant {H : Type u} {R : Type v}
    (report : H → R) (P : H → Prop) (a b : H)
    (same : report a = report b) :
    WarrantsAt report P a ↔ WarrantsAt report P b := by
  rw [warrantsAt_iff, warrantsAt_iff]
  rw [same]

theorem three_report_values {H : Type u} {V : Type v} {R : Type w}
    (view : H → V) (report : H → R) (P : H → Prop)
    (preserveP : ∀ h, WarrantsAt report P h ↔ WarrantsAt view P h)
    (preserveNotP : ∀ h, WarrantsAt report (fun k => ¬ P k) h ↔
      WarrantsAt view (fun k => ¬ P k) h)
    (yes no unclear : H)
    (yesP : WarrantsAt view P yes)
    (noP : WarrantsAt view (fun k => ¬ P k) no)
    (unclearP : ¬ WarrantsAt view P unclear)
    (unclearNotP : ¬ WarrantsAt view (fun k => ¬ P k) unclear) :
    report yes ≠ report no ∧ report yes ≠ report unclear ∧
      report no ≠ report unclear := by
  have yesTruth : P yes := (warrantsAt_iff view P yes).1 yesP yes rfl
  constructor
  · intro same
    have reportYes : WarrantsAt report (fun k => ¬ P k) yes :=
      (same_report_same_warrant report (fun k => ¬ P k) yes no same).2
        ((preserveNotP no).2 noP)
    exact ((warrantsAt_iff report (fun k => ¬ P k) yes).1 reportYes yes rfl) yesTruth
  constructor
  · intro same
    apply unclearP
    exact (preserveP unclear).1
      ((same_report_same_warrant report P yes unclear same).1 ((preserveP yes).2 yesP))
  · intro same
    apply unclearNotP
    exact (preserveNotP unclear).1
      ((same_report_same_warrant report (fun k => ¬ P k) no unclear same).1
        ((preserveNotP no).2 noP))

def localReport {A : Type} (side : Bool) (v : A × Bool × Fin 3 × Fin 3 × Option Bool) : Verdict :=
  readVerdict side v.2.2.2.1 v.2.2.2.2

theorem report_factors (scope : Nat) (side : Bool) (h : Trial) :
    localReport side (view scope side h) = verdict side h := rfl

theorem report_preserves_positive (scope : Nat) (side : Bool) (h : Trial) :
    WarrantsAt (fun k => localReport side (view scope side k)) (tagFits side) h ↔
      WarrantsAt (view scope side) (tagFits side) h := by
  constructor
  · intro w
    apply (warrantsAt_iff _ _ _).2
    intro k same
    exact (warrantsAt_iff _ _ _).1 w k (congrArg (localReport side) same)
  · intro w
    apply (warrantsAt_iff _ _ _).2
    intro k same
    have hit : verdict side k = .confirmed :=
      (report_factors scope side k).symm.trans
        (same.trans ((report_factors scope side h).trans ((confirmed_iff_warrants scope side h).2 w)))
    have kw := (confirmed_iff_warrants scope side k).1 hit
    exact (warrantsAt_iff _ _ _).1 kw k rfl

theorem report_preserves_negative (scope : Nat) (side : Bool) (h : Trial) :
    WarrantsAt (fun k => localReport side (view scope side k)) (fun k => ¬ tagFits side k) h ↔
      WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h := by
  constructor
  · intro w
    apply (warrantsAt_iff _ _ _).2
    intro k same
    exact (warrantsAt_iff _ _ _).1 w k (congrArg (localReport side) same)
  · intro w
    apply (warrantsAt_iff _ _ _).2
    intro k same
    have hit : verdict side k = .refuted :=
      (report_factors scope side k).symm.trans
        (same.trans ((report_factors scope side h).trans ((refuted_iff_warrants scope side h).2 w)))
    have kw := (refuted_iff_warrants scope side k).1 hit
    exact (warrantsAt_iff _ _ _).1 kw k rfl

abbrev View :=
  (List UInt8 × Option WitnessedDifference.BoundaryReceipt.Receipt ×
    Option OmegaCodex.AdmissionReplay.PresentedEvent × Nat × List Bool × (Nat → Bool)) ×
      Bool × Fin 3 × Fin 3 × Option Bool

theorem minimum_on_exemplars (scope : Nat) (side : Bool) {R : Type w}
    (f : View → R)
    (pos : ∀ h, WarrantsAt (fun k => f (view scope side k)) (tagFits side) h ↔
      WarrantsAt (view scope side) (tagFits side) h)
    (neg : ∀ h, WarrantsAt (fun k => f (view scope side k)) (fun k => ¬ tagFits side k) h ↔
      WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h) :
    let a := exemplar side .confirmed
    let b := exemplar side .refuted
    let c := exemplar side .unresolved
    f (view scope side a) ≠ f (view scope side b) ∧
    f (view scope side a) ≠ f (view scope side c) ∧
    f (view scope side b) ≠ f (view scope side c) := by
  apply three_report_values (view scope side) (fun k => f (view scope side k))
    (tagFits side) pos neg
  · exact (confirmed_iff_warrants scope side _).1 (verdict_exemplar side .confirmed)
  · exact (refuted_iff_warrants scope side _).1 (verdict_exemplar side .refuted)
  · exact ((unresolved_iff_neither_warrant scope side _).1 (verdict_exemplar side .unresolved)).1
  · exact ((unresolved_iff_neither_warrant scope side _).1 (verdict_exemplar side .unresolved)).2

theorem bool_report_cannot_preserve_both (scope : Nat) (side : Bool) (f : View → Bool)
    (pos : ∀ h, WarrantsAt (fun k => f (view scope side k)) (tagFits side) h ↔
      WarrantsAt (view scope side) (tagFits side) h)
    (neg : ∀ h, WarrantsAt (fun k => f (view scope side k)) (fun k => ¬ tagFits side k) h ↔
      WarrantsAt (view scope side) (fun k => ¬ tagFits side k) h) : False := by
  have distinct := minimum_on_exemplars scope side f pos neg
  dsimp only at distinct
  generalize f (view scope side (exemplar side .confirmed)) = yes at distinct
  generalize f (view scope side (exemplar side .refuted)) = no at distinct
  generalize f (view scope side (exemplar side .unresolved)) = unclear at distinct
  obtain ⟨yesNo, yesUnclear, noUnclear⟩ := distinct
  cases yes <;> cases no <;> cases unclear <;> contradiction

end OmegaCodex.Cosmos.VerdictMinimum
