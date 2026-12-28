-- Adversarial: universe difference. Box0 and Box1 differ only in sort
-- level; their type trees must differ. IdU/IdV differ only in the *name*
-- of the universe parameter: after pilot normalization (parameters
-- numbered) their trees agree, so the universe mapping is part of the
-- edge evidence, not recoverable from the tree alone.
namespace Adv.UniverseDifference

def Box0 : Type := Nat

def Box1 : Type 1 := ULift Nat

def IdU.{u} (α : Type u) : Type u := α

def IdV.{v} (α : Type v) : Type v := α

theorem idU_nat : IdU Nat = Nat := rfl

end Adv.UniverseDifference
