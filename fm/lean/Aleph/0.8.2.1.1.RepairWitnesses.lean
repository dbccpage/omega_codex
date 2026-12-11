import Aleph.«0.8.2.1.0.QuotientClassifiers»

/-!
# Witnesses and admissibility for supplied repair maps

A map is evaluated at the given class. The classifier measures that same source
class. The passage certificate carries the transition history and budget debit.
-/

namespace ObstructionCore
namespace PrimitiveRepairWitness

universe u v

variable {α : Type u} {β : Type v}

abbrev RepairMap (P : PointedPrimitiveDifference α β) :=
  PointedResidualQuotient P → PointedResidualQuotient P

def RepairsToZero
    (P : PointedPrimitiveDifference α β)
    (_C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) : Prop :=
  r q = P.zeroClass

structure RepairWitness
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) where
  repaired : PointedResidualQuotient P
  original_eq : repaired = r q
  repair_eq : repaired = P.zeroClass

def ExactRepairStatusOnly
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) : Prop :=
  C.IsExactRepair q

def ExactRepairHasWitness
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) : Prop :=
  Nonempty (RepairWitness P C r q)

def WitnessedExactRepair
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) : Prop :=
  C.IsExactRepair q ∧ ExactRepairHasWitness P C r q

theorem repairWitness_implies_repaired_zero
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P)
    (w : RepairWitness P C r q) :
    w.repaired = P.zeroClass :=
  w.repair_eq

theorem witnessedExactRepair_implies_exact
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) :
    WitnessedExactRepair P C r q → C.IsExactRepair q :=
  fun h => h.1

theorem exactRepair_status_without_witness_is_only_classifier
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) :
    C.IsExactRepair q → ExactRepairStatusOnly P C q :=
  fun h => h

theorem repairMap_repairs_to_zero_gives_witness
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P)
    (hrepair : RepairsToZero P C r q) :
    ExactRepairHasWitness P C r q :=
  ⟨{
    repaired := r q
    original_eq := rfl
    repair_eq := hrepair
  }⟩

/-- The extra endpoint in the witness is forced by the supplied map. -/
theorem hasWitness_iff_repairsToZero
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (r : RepairMap P) (q : PointedResidualQuotient P) :
    ExactRepairHasWitness P C r q ↔ RepairsToZero P C r q := by
  constructor
  · rintro ⟨w⟩
    exact w.original_eq.symm.trans w.repair_eq
  · exact repairMap_repairs_to_zero_gives_witness P C r q

def identityRepairMap (P : PointedPrimitiveDifference α β) : RepairMap P :=
  fun q => q

def boolSeparatedPointed : PointedPrimitiveDifference Bool Bool where
  δ := fun x y =>
    match x, y with
    | false, false => false
    | true, true => false
    | _, _ => true
  Zero := fun b => b = false
  zero_refl := by
    intro x
    cases x <;> rfl
  zero_symm := by
    intro x y hxy
    cases x <;> cases y <;> simp at hxy ⊢
  zero_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp at hxy hyz ⊢
  zero := false

def boolTrueClass : PointedResidualQuotient boolSeparatedPointed :=
  PrimitiveDifference.classOf boolSeparatedPointed.toPrimitiveDifference true

def boolZeroClassifier :
    ObstructionClassifier (PointedResidualQuotient boolSeparatedPointed) where
  Phi := fun _ => 0
  Gamma := fun _ => 0

theorem boolTrueClass_ne_zeroClass :
    boolTrueClass ≠ boolSeparatedPointed.zeroClass := by
  intro hclass
  have hrel :
      boolSeparatedPointed.toPrimitiveDifference.ZeroRel true false :=
    Quotient.exact hclass
  simp [boolSeparatedPointed, PrimitiveDifference.ZeroRel] at hrel

theorem bool_exact_without_identity_repair_witness :
    boolZeroClassifier.IsExactRepair boolTrueClass ∧
      ¬ ExactRepairHasWitness
        boolSeparatedPointed
        boolZeroClassifier
        (identityRepairMap boolSeparatedPointed)
        boolTrueClass := by
  constructor
  · rfl
  · intro h
    cases h with
    | intro w =>
        have hq : boolTrueClass = boolSeparatedPointed.zeroClass :=
          w.original_eq.symm.trans w.repair_eq
        exact boolTrueClass_ne_zeroClass hq

end PrimitiveRepairWitness
end ObstructionCore

namespace ObstructionCore
namespace PrimitiveAdmissibleRepair

universe u v

variable {Q : Type u}
variable {α : Type u} {β : Type v}

structure AdmissibleRepairSystem (Q : Type u) where
  admissible : (Q → Q) → Prop

def AdmissibleRepair (S : AdmissibleRepairSystem Q) (r : Q → Q) : Prop :=
  S.admissible r

structure AdmissibleRepairWitness
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) (q : Q) where
  repair : Q → Q
  admissible_repair : AdmissibleRepair S repair
  repairs_to_zero : repair q = zeroClass

def AdmissibleWitnessedExactRepair
    (C : ObstructionClassifier Q)
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) (q : Q) : Prop :=
  C.IsExactRepair q ∧ Nonempty (AdmissibleRepairWitness S zeroClass q)

def constantZeroRepair (zeroClass : Q) : Q → Q :=
  fun _ => zeroClass

def NoTrivialRepairCollapse
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) : Prop :=
  ¬ AdmissibleRepair S (constantZeroRepair zeroClass)

def RepairCost (Q : Type u) :=
  (Q → Q) → Nat

def BudgetAdmissible
    (S : AdmissibleRepairSystem Q) (cost : RepairCost Q)
    (budget : Nat) (repair : Q → Q) : Prop :=
  AdmissibleRepair S repair ∧ cost repair ≤ budget

theorem budgetAdmissible_implies_admissible
    (S : AdmissibleRepairSystem Q) (cost : RepairCost Q)
    (budget : Nat) (repair : Q → Q) :
    BudgetAdmissible S cost budget repair → AdmissibleRepair S repair :=
  fun h => h.1

theorem admissibleRepairWitness_implies_repairWitness
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : AdmissibleRepairSystem (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (w : AdmissibleRepairWitness S P.zeroClass q) :
    PrimitiveRepairWitness.ExactRepairHasWitness P C w.repair q :=
  (PrimitiveRepairWitness.hasWitness_iff_repairsToZero P C w.repair q).mpr w.repairs_to_zero

theorem admissibleWitnessedExactRepair_implies_witnessedExactRepair
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : AdmissibleRepairSystem (PointedResidualQuotient P))
    (q : PointedResidualQuotient P) :
    AdmissibleWitnessedExactRepair C S P.zeroClass q →
      ∃ r : PrimitiveRepairWitness.RepairMap P,
        PrimitiveRepairWitness.WitnessedExactRepair P C r q := by
  intro h
  cases h.2 with
  | intro w =>
      exact ⟨w.repair, ⟨h.1,
        admissibleRepairWitness_implies_repairWitness P C S q w⟩⟩

theorem admissibleWitnessedExactRepair_implies_exact
    (C : ObstructionClassifier Q)
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) (q : Q) :
    AdmissibleWitnessedExactRepair C S zeroClass q → C.IsExactRepair q :=
  fun h => h.1

theorem constantZeroRepair_inadmissible_blocks_constant_zero_witness
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) (q : Q)
    (hnot : ¬ AdmissibleRepair S (constantZeroRepair zeroClass)) :
    ¬ (∃ w : AdmissibleRepairWitness S zeroClass q,
        w.repair = constantZeroRepair zeroClass) := by
  intro h
  rcases h with ⟨w, hw⟩
  exact hnot (hw ▸ w.admissible_repair)

theorem noTrivialRepairCollapse_blocks_constant_zero_witness
    (S : AdmissibleRepairSystem Q) (zeroClass : Q) (q : Q) :
    NoTrivialRepairCollapse S zeroClass →
      ¬ (∃ w : AdmissibleRepairWitness S zeroClass q,
          w.repair = constantZeroRepair zeroClass) :=
  constantZeroRepair_inadmissible_blocks_constant_zero_witness S zeroClass q

end PrimitiveAdmissibleRepair
end ObstructionCore

namespace ObstructionCore
namespace PrimitiveRepairCertificate

universe u v

variable {Q : Type u}
variable {α : Type u} {β : Type v}

structure RepairCertificate
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) where
  exact_status : C.IsExactRepair q
  witness : PrimitiveAdmissibleRepair.AdmissibleRepairWitness S zeroClass q

def HasRepairCertificate
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) : Prop :=
  Nonempty (RepairCertificate C S zeroClass q)

def CertificateHasAdmissibleRepair
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) : Prop :=
  PrimitiveAdmissibleRepair.AdmissibleRepair S cert.witness.repair

def CertificateRepairsToZero
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) : Prop :=
  cert.witness.repair q = zeroClass

def CertificateMatchesClassifier
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (_cert : RepairCertificate C S zeroClass q) : Prop :=
  C.IsExactRepair q

def ExactStatusOnly (C : ObstructionClassifier Q) (q : Q) : Prop :=
  C.IsExactRepair q

def certificateEmptyRepairSystem (Q : Type u) :
    PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q where
  admissible := fun _ => False

theorem certificate_implies_exact
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    C.IsExactRepair q :=
  cert.exact_status

theorem certificate_implies_admissible_witness
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    Nonempty (PrimitiveAdmissibleRepair.AdmissibleRepairWitness S zeroClass q) :=
  ⟨cert.witness⟩

theorem certificate_implies_admissible_witnessed_exact
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    PrimitiveAdmissibleRepair.AdmissibleWitnessedExactRepair
      C S zeroClass q :=
  ⟨cert.exact_status, ⟨cert.witness⟩⟩

theorem certificate_implies_repair_to_zero
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    cert.witness.repair q = zeroClass :=
  cert.witness.repairs_to_zero

theorem certificate_has_admissible_repair
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    CertificateHasAdmissibleRepair C S zeroClass q cert :=
  cert.witness.admissible_repair

theorem certificate_repairs_to_zero
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    CertificateRepairsToZero C S zeroClass q cert :=
  cert.witness.repairs_to_zero

theorem certificate_matches_classifier
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : RepairCertificate C S zeroClass q) :
    CertificateMatchesClassifier C S zeroClass q cert :=
  cert.exact_status

theorem hasCertificate_implies_exact
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) :
    HasRepairCertificate C S zeroClass q → C.IsExactRepair q := by
  intro h
  cases h with
  | intro cert =>
      exact cert.exact_status

theorem certificate_implies_ordinary_witnessed_exact
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (cert : RepairCertificate C S P.zeroClass q) :
    ∃ r : PrimitiveRepairWitness.RepairMap P,
      PrimitiveRepairWitness.WitnessedExactRepair P C r q :=
  PrimitiveAdmissibleRepair.admissibleWitnessedExactRepair_implies_witnessedExactRepair P C S q
    (certificate_implies_admissible_witnessed_exact C S P.zeroClass q cert)

theorem certificate_from_admissible_witnessed_exact
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) :
    PrimitiveAdmissibleRepair.AdmissibleWitnessedExactRepair C S zeroClass q →
      HasRepairCertificate C S zeroClass q := by
  intro h
  cases h.2 with
  | intro w =>
      exact ⟨{
        exact_status := h.1
        witness := w
      }⟩

/-- Exact classification of the source and a permitted map to the distinguished
endpoint are precisely the data required by this record. -/
theorem hasCertificate_iff_witnessed
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass q : Q) :
    HasRepairCertificate C S zeroClass q ↔
      PrimitiveAdmissibleRepair.AdmissibleWitnessedExactRepair C S zeroClass q := by
  constructor
  · rintro ⟨cert⟩
    exact certificate_implies_admissible_witnessed_exact C S zeroClass q cert
  · exact certificate_from_admissible_witnessed_exact C S zeroClass q

theorem no_certificate_under_certificate_empty_system
    (C : ObstructionClassifier Q) (zeroClass : Q) (q : Q) :
    ¬ HasRepairCertificate C (certificateEmptyRepairSystem Q) zeroClass q := by
  intro h
  cases h with
  | intro cert =>
      exact cert.witness.admissible_repair

theorem exact_status_alone_is_not_repairCertificate
    (C : ObstructionClassifier Q) (zeroClass : Q) (q : Q) :
    ExactStatusOnly C q →
      ∃ S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q,
        ExactStatusOnly C q ∧ ¬ HasRepairCertificate C S zeroClass q := by
  intro hExact
  exact ⟨certificateEmptyRepairSystem Q, hExact,
    no_certificate_under_certificate_empty_system C zeroClass q⟩

end PrimitiveRepairCertificate
end ObstructionCore
