import Aleph.«1.1.0.0.143.ReceiptAdmission»
import Aleph.«1.2.0.0.29.IncidenceIdentity»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptPartnerIncidence.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.ReceiptPartnerIncidence

open ReceiptAdmission
open OmegaCodex.IncidenceIdentity

/-- The licensed proposition certifies the report fibers. The supplied
endpoint function makes each certified fiber's endpoint available as data. -/
structure CertifiedPair (X : Type) where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  report : X → Bool
  licensed : Licensed frame receiptScope reportScope report
  endpoint : Bool → X
  endpoint_reports : ∀ b, report (endpoint b) = b

theorem report_injective {X : Type} (p : CertifiedPair X) {x y : X}
    (equal : p.report x = p.report y) : x = y := by
  obtain ⟨a, _, unique⟩ := p.licensed.2.2 (p.report y)
  exact (unique x equal).trans (unique y rfl).symm

theorem endpoint_report {X : Type} (p : CertifiedPair X) (x : X) :
    p.endpoint (p.report x) = x := by
  exact report_injective p (p.endpoint_reports (p.report x))

def partner {X : Type} (p : CertifiedPair X) (x : X) : X :=
  p.endpoint (!(p.report x))

theorem partner_report {X : Type} (p : CertifiedPair X) (x : X) :
    p.report (partner p x) = !(p.report x) :=
  p.endpoint_reports _

theorem partner_involutive {X : Type} (p : CertifiedPair X) (x : X) :
    partner p (partner p x) = x := by
  apply report_injective p
  rw [partner_report, partner_report, Bool.not_not]

theorem partner_free {X : Type} (p : CertifiedPair X) (x : X) :
    partner p x ≠ x := by
  intro equal
  have opposite := (partner_report p x).symm.trans (congrArg p.report equal)
  cases h : p.report x <;>
    exact Bool.noConfusion ((congrArg Bool.not h).symm.trans (opposite.trans h))

theorem partner_unique {X : Type} (p : CertifiedPair X) (x y : X)
    (opposite : p.report y = !(p.report x)) : y = partner p x :=
  report_injective p (opposite.trans (partner_report p x).symm)

def complement {X : Type} (p : CertifiedPair X) : CertifiedPair X where
  frame := p.frame
  receiptScope := p.receiptScope
  reportScope := p.reportScope
  report := fun x => !(p.report x)
  licensed := (flip_preserves_license p.frame p.receiptScope p.reportScope p.report).mpr p.licensed
  endpoint := fun b => p.endpoint (!b)
  endpoint_reports b := by
    rw [p.endpoint_reports, Bool.not_not]

theorem complement_partner {X : Type} (p : CertifiedPair X) (x : X) :
    partner (complement p) x = partner p x := by
  change p.endpoint (!(!(!(p.report x)))) = p.endpoint (!(p.report x))
  exact congrArg p.endpoint (Bool.not_not _)

def pairLabel {X : Type} (p : CertifiedPair X) : Aleph.Unpointed.PairLabel X where
  a := p.endpoint false
  b := p.endpoint true
  distinct equal := Bool.noConfusion
    ((p.endpoint_reports false).symm.trans ((congrArg p.report equal).trans (p.endpoint_reports true)))
  covers x := by
    have cover := (endpoint_report p x).symm
    cases h : p.report x
    · exact Or.inl (by simpa only [h] using cover)
    · exact Or.inr (by simpa only [h] using cover)

def ends {X : Type} (p : CertifiedPair X) : Aleph.Unpointed.Ends X where
  swap := partner p
  free := partner_free p
  oneOrbit := by
    have atFirst : partner p (p.endpoint false) = p.endpoint true :=
      congrArg p.endpoint (congrArg Bool.not (p.endpoint_reports false))
    exact ⟨p.endpoint false, fun x =>
      ((pairLabel p).covers x).imp_right (fun h => h.trans atFirst.symm)⟩

theorem complement_occurrence {X : Type} (p : CertifiedPair X) :
    (Quot.mk Aleph.Unpointed.SamePair (pairLabel (complement p)) : Aleph.Unpointed.UnorderedOccurrence X) =
      Quot.mk Aleph.Unpointed.SamePair (pairLabel p) := by
  apply Quot.sound
  exact Or.inr ⟨rfl, rfl⟩

/-! The family index and its local carriers are supplied. The tags record
local provenance. Global occupants will be determined by the declared links. -/

def endpointAt {I : Type} {X : I → Type} (sites : ∀ i, CertifiedPair (X i))
    (pole : Pole I) : Sigma X :=
  ⟨pole.1, (sites pole.1).endpoint pole.2⟩

def poleAt {I : Type} {X : I → Type} (sites : ∀ i, CertifiedPair (X i))
    (x : Sigma X) : Pole I :=
  (x.1, (sites x.1).report x.2)

theorem pole_of_endpoint {I : Type} {X : I → Type} (sites : ∀ i, CertifiedPair (X i))
    (pole : Pole I) : poleAt sites (endpointAt sites pole) = pole := by
  rcases pole with ⟨i, b⟩
  exact congrArg (fun bit => (i, bit)) ((sites i).endpoint_reports b)

theorem endpoint_of_pole {I : Type} {X : I → Type} (sites : ∀ i, CertifiedPair (X i))
    (x : Sigma X) : endpointAt sites (poleAt sites x) = x := by
  rcases x with ⟨i, a⟩
  exact congrArg (fun e => Sigma.mk i e : X i → Sigma X) (endpoint_report (sites i) a)

theorem endpoints_locally_distinct {I : Type} {X : I → Type}
    (sites : ∀ i, CertifiedPair (X i)) : LocallyDistinct (endpointAt sites) := by
  intro i equal
  have h := congrArg (fun x => (poleAt sites x).2) equal
  change (sites i).report ((sites i).endpoint false) =
    (sites i).report ((sites i).endpoint true) at h
  rw [(sites i).endpoint_reports, (sites i).endpoint_reports] at h
  exact Bool.noConfusion h

def poleLinks {I : Type} {X : I → Type} (sites : ∀ i, CertifiedPair (X i))
    (links : Sigma X → Sigma X → Prop) : Pole I → Pole I → Prop :=
  fun a b => links (endpointAt sites a) (endpointAt sites b)

/-- The completion consumes endpoint links. The pole presentation is a
change of coordinates so the existing quotient criterion applies. -/
theorem endpoint_completion_iff_no_local_collapse {I : Type} {X : I → Type}
    (sites : ∀ i, CertifiedPair (X i)) (links : Sigma X → Sigma X → Prop) :
    (∃ (A : Type) (fill : Sigma X → A), LocallyDistinct (fill ∘ endpointAt sites) ∧
      (∀ a b, links a b → fill a = fill b)) ↔ NoLocalCollapse (poleLinks sites links) := by
  constructor
  · rintro ⟨A, fill, distinct, respects⟩
    apply (completion_iff_no_local_collapse _).mp
    exact ⟨A, fill ∘ endpointAt sites, distinct, fun {_ _} h => respects _ _ h⟩
  · intro noCollapse
    obtain ⟨A, fill, distinct, respects⟩ :=
      (completion_iff_no_local_collapse _).mpr noCollapse
    refine ⟨A, fill ∘ poleAt sites, ?_, ?_⟩
    · intro i equal
      apply distinct i
      simpa only [Function.comp_apply, pole_of_endpoint] using equal
    · intro a b linked
      apply respects
      simpa only [poleLinks, endpoint_of_pole] using linked

end WitnessedDifference.ReceiptPartnerIncidence
