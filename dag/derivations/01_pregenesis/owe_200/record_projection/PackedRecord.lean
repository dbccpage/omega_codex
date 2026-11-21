import Init

namespace Owe200

/-- A native record in Type 1. Its second field takes its type from the first. -/
structure Packed where
  carrier : Type
  element : carrier

namespace Packed

def carrierRec (p : Packed) : Type :=
  Packed.rec (motive := fun _ => Type) (fun A _ => A) p

noncomputable def elementRec (p : Packed) : carrierRec p :=
  Packed.rec (motive := carrierRec) (fun _ a => a) p

theorem carrierRec_mk (A : Type) (a : A) : carrierRec ⟨A, a⟩ = A := rfl

theorem elementRec_mk (A : Type) (a : A) : elementRec ⟨A, a⟩ = a := rfl

theorem carrierRec_projection (p : Packed) : carrierRec p = p.carrier := rfl

theorem elementRec_projection (p : Packed) : elementRec p = p.element := rfl

theorem recursor_eta (p : Packed) : Packed.mk (carrierRec p) (elementRec p) = p := rfl

#print axioms carrierRec_mk
#print axioms elementRec_mk
#print axioms carrierRec_projection
#print axioms elementRec_projection
#print axioms recursor_eta

end Packed
end Owe200
