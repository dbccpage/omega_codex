/-
Provenance: the choice-free quotient decoder in
experiments/myasi/reports/new_evidence/NewEvidence.lean.
`total_decoder_iff` in that file uses Classical.choice and is not copied.
AuthorityEffect: None.
-/

namespace QuotientReport

def FibreConstant {C R A : Type} (E : C → R) (f : C → A) : Prop :=
  ∀ x y, E x = E y → f x = f y

def FibreRel {C R : Type} (E : C → R) (x y : C) : Prop := E x = E y

abbrev FibreQuot {C R : Type} (E : C → R) : Type := Quot (FibreRel E)

def fibreMk {C R : Type} (E : C → R) (c : C) : FibreQuot E := Quot.mk (FibreRel E) c

theorem quotient_decoder_iff {C R A : Type} (E : C → R) (f : C → A) :
    FibreConstant E f ↔
      ∃ dec : FibreQuot E → A, ∀ c, dec (fibreMk E c) = f c := by
  constructor
  · intro hfc
    refine ⟨Quot.lift f (fun x y hxy => hfc x y hxy), fun _ => rfl⟩
  · intro ⟨dec, hdec⟩ x y hxy
    have hq : fibreMk E x = fibreMk E y := Quot.sound hxy
    calc
      f x = dec (fibreMk E x) := (hdec x).symm
      _   = dec (fibreMk E y) := congrArg dec hq
      _   = f y               := hdec y

end QuotientReport

#print axioms QuotientReport.quotient_decoder_iff
