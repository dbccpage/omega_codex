import Aleph.«1.2.0.0.8.ObsDescent»
import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Aleph.«0.2.4.0.5.ObsDescentBridge»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ObsDescentBridge.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Unary descent for the frozen observer, using the maintained arbitrary-setoid theorem.
The adapter only repackages the observer fields. The factorization proofs use its original setoid. -/
namespace OmegaCodexEschaton.ObsDescentBridge

open OmegaCodex.ZeroEquivalence
variable {X R Y : Type}

def toKernel (O : DiffInterface.DiffObs X R) : Kernel X R where
  δ := O.delta
  Zero := O.Zero
  zero_refl := O.zero_refl
  zero_symm := fun _ _ h => O.zero_symm h
  zero_trans := fun _ _ _ h₁ h₂ => O.zero_trans h₁ h₂

theorem delta_eq (O : DiffInterface.DiffObs X R) : (toKernel O).δ = O.delta := rfl

theorem zero_eq (O : DiffInterface.DiffObs X R) : (toKernel O).Zero = O.Zero := rfl

theorem zeroRel_iff (O : DiffInterface.DiffObs X R) (x y : X) :
    ZeroRel (toKernel O) x y ↔ DiffInterface.ZeroRel O x y := Iff.rfl

theorem classConstant_iff (O : DiffInterface.DiffObs X R) (f : X → Y) :
    ObsDescent.ClassConstant O f ↔ UnaryCongruent (DiffInterface.obsSetoid O) f := Iff.rfl

theorem descends_iff (O : DiffInterface.DiffObs X R) (f : X → Y) :
    UnaryDescends (DiffInterface.obsSetoid O) f ↔ ObsDescent.ClassConstant O f :=
  unary_descends_iff (DiffInterface.obsSetoid O) f

theorem factor_unique (O : DiffInterface.DiffObs X R) (f : X → Y)
    (h : ObsDescent.ClassConstant O f) (F : DiffInterface.ObsQuotient O → Y)
    (hF : ∀ x, F (DiffInterface.ObsQuotient.mk O x) = f x) :
    F = ObsDescent.descend O f h :=
  unaryFactor_unique (DiffInterface.obsSetoid O) f h F hF

#check same_zeroRel_different_descent
#print axioms toKernel
#print axioms delta_eq
#print axioms zero_eq
#print axioms zeroRel_iff
#print axioms classConstant_iff
#print axioms descends_iff
#print axioms factor_unique

end OmegaCodexEschaton.ObsDescentBridge
