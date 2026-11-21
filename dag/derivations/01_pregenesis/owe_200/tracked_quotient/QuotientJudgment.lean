import CertifiedStream
import Lean4Lean.Theory.Quot

namespace Owe200.TrackedQuotientJudgment

open Lean4Lean Owe200.DeclarationBridge

private def header (n : Lean.Name) (c : VConstant) : VConstVal := ⟨c, n⟩

def eqEnv : VEnv := (addHeader ∅ (header ``Eq eqConst)).getD ∅

private def signatures := [header ``Quot quotConst, header ``Quot.mk quotMkConst,
  header ``Quot.lift quotLiftConst, header ``Quot.ind quotIndConst]

def signatureEnv : VEnv := (signatures.foldlM addHeader eqEnv).getD ∅
def quotEnv : VEnv := signatureEnv.addDefEq quotDefEq

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem ordered_headers (E F : VEnv) (cs : List VConstVal) (ord : E.Ordered)
    (installed : cs.foldlM addHeader E = some F) : F.Ordered := by
  induction cs generalizing E with
  | nil => cases Option.some.inj installed; exact ord
  | cons c cs ih =>
    cases h : addHeader E c with
    | none => simp [List.foldlM, h] at installed
    | some G => exact ih G (addHeader_ordered ord h) (by simpa [List.foldlM, h] using installed)

theorem quotient_installed : eqEnv.QuotReady ∧ eqEnv.addQuot = some quotEnv := ⟨rfl, rfl⟩

theorem rule_typed : quotDefEq.WF signatureEnv := ⟨inferred_hasType rfl, inferred_hasType rfl⟩

theorem ordered : quotEnv.Ordered :=
  .defeq (ordered_headers eqEnv signatureEnv signatures (addHeader_ordered .empty
    (ci := header ``Eq eqConst) rfl) rfl) rule_typed

/-- The equation installed by the pinned quotient rule, at every well-scoped
    universe assignment in any extension preserving those declarations. -/
theorem installed_conversion {E : VEnv} (inc : quotEnv ≤ E) {U : Nat} (Γ : List VExpr)
    (ls : List VLevel) (scope : ∀ l ∈ ls, l.WF U) (arity : ls.length = quotDefEq.uvars) :
    E.IsDefEq U Γ (quotDefEq.lhs.instL ls) (quotDefEq.rhs.instL ls) (quotDefEq.type.instL ls) :=
  .extra (inc.defeqs (Or.inl rfl)) scope arity

#print axioms quotient_installed
#print axioms rule_typed
#print axioms ordered
#print axioms installed_conversion

end Owe200.TrackedQuotientJudgment
