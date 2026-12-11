import Aleph.«0.2.4.0.6.Observation»
import Aleph.«1.2.0.0.8.ObsDescent»

/-!
# Aleph.«0.2.4.0.7.ObservationCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ObservationCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Correspondence on the small types of the pinned Genesis observer. -/
set_option autoImplicit false

namespace OmegaCodexEschaton.ObservationCompat

open OmegaCodexEschaton.Observation
variable {X R Y : Type}

def ofFrozen (O : DiffInterface.DiffObs X R) : Observer X R :=
  ⟨O.delta, O.Zero, O.zero_refl, O.zero_symm, O.zero_trans⟩

def toFrozen (O : Observer X R) : DiffInterface.DiffObs X R :=
  ⟨O.delta, O.Zero, O.zero_refl, O.zero_symm, O.zero_trans⟩

theorem frozen_roundtrip (O : DiffInterface.DiffObs X R) : toFrozen (ofFrozen O) = O := rfl

theorem native_roundtrip (O : Observer X R) : ofFrozen (toFrozen O) = O := rfl

theorem zeroRel_iff (O : DiffInterface.DiffObs X R) (x y : X) :
    ZeroRel (ofFrozen O) x y ↔ DiffInterface.ZeroRel O x y := Iff.rfl

theorem setoid_eq (O : DiffInterface.DiffObs X R) :
    obsSetoid (ofFrozen O) = DiffInterface.obsSetoid O := rfl

theorem quotient_eq (O : DiffInterface.DiffObs X R) :
    ObsQuotient (ofFrozen O) = DiffInterface.ObsQuotient O := rfl

theorem project_eq (O : DiffInterface.DiffObs X R) :
    project (ofFrozen O) = DiffInterface.ObsQuotient.mk O := rfl

theorem classConstant_iff (O : DiffInterface.DiffObs X R) (f : X → Y) :
    ClassConstant (ofFrozen O) f ↔ ObsDescent.ClassConstant O f := Iff.rfl

theorem descend_eq (O : DiffInterface.DiffObs X R) (f : X → Y) (h : ObsDescent.ClassConstant O f) :
    descend (ofFrozen O) f h = ObsDescent.descend O f h := rfl

theorem kernelObs_eq (view : X → R) :
    ofFrozen (DiffInterface.kernelObs view) = kernelObs view := rfl

#print axioms ofFrozen
#print axioms toFrozen
#print axioms frozen_roundtrip
#print axioms native_roundtrip
#print axioms zeroRel_iff
#print axioms setoid_eq
#print axioms quotient_eq
#print axioms project_eq
#print axioms classConstant_iff
#print axioms descend_eq
#print axioms kernelObs_eq

end OmegaCodexEschaton.ObservationCompat
