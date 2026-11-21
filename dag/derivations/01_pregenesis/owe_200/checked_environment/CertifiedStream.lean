import BodyCertificates

namespace Owe200.DeclarationBridge

open Lean Lean4Lean

def advance (E : VEnv) (d : Declaration) : Option VEnv := do
  let e ← read d
  guard (checks E e)
  install E e

def build (E : VEnv) (ds : List Declaration) : Option VEnv := ds.foldlM advance E

theorem certified_stream {E F ds} (h : build E ds = some F) : Stream E ds F := by
  induction ds generalizing E with
  | nil =>
    cases Option.some.inj h
    exact .nil
  | cons d ds ih =>
    cases next : advance E d with
    | none => simp [build, List.foldlM, next] at h
    | some E' =>
      have rest : build E' ds = some F := by simpa [build, List.foldlM, next] using h
      simp [advance, Option.bind_eq_some_iff, guard] at next
      obtain ⟨e, parsed, ok, installed⟩ := next
      exact .cons parsed (checked_of_checks ok) installed (ih rest)

/-- Read the type formers and constructors used in the formula grammar. The
    native recursor rules would require a separate declaration interpretation. -/
def headers : Declaration → Option (List VConstVal)
  | .inductDecl ps _ types false => do
    let header := fun (n : Name) (A : Expr) => do
      return (⟨⟨ps.length, ← lower ps A⟩, n⟩ : VConstVal)
    let formers ← types.mapM fun t => header t.name t.type
    let ctors ← (types.flatMap (·.ctors)).mapM fun c => header c.name c.type
    return formers ++ ctors
  | _ => none

def addHeader (E : VEnv) (ci : VConstVal) : Option VEnv := do
  let .sort _ ← inferredType E ci.uvars [] ci.type | none
  E.addConst ci.name ci.toVConstant

def addHeaders (E : VEnv) (ds : List Declaration) : Option VEnv := do
  let groups ← ds.mapM headers
  groups.flatten.foldlM addHeader E

theorem addHeader_ordered {E F ci} (ord : VEnv.Ordered E) (h : addHeader E ci = some F) :
    F.Ordered := by
  unfold addHeader at h
  cases lookup : inferredType E ci.uvars [] ci.type with
  | none => simp [lookup] at h
  | some A =>
    cases A <;> simp [lookup] at h
    exact .const ord ⟨_, inferred_hasType lookup⟩ h

private theorem foldHeaders_ordered {E F} {cs : List VConstVal} (ord : VEnv.Ordered E)
    (h : cs.foldlM addHeader E = some F) : F.Ordered := by
  induction cs generalizing E with
  | nil => cases Option.some.inj h; exact ord
  | cons c cs ih =>
    cases next : addHeader E c with
    | none => simp [List.foldlM, next] at h
    | some E' => exact ih (addHeader_ordered ord next) (by simpa [List.foldlM, next] using h)

theorem addHeaders_ordered {E F ds} (ord : VEnv.Ordered E) (h : addHeaders E ds = some F) :
    F.Ordered := by
  unfold addHeaders at h
  cases headersEq : ds.mapM headers with
  | none => simp [headersEq] at h
  | some groups => exact foldHeaders_ordered ord (by simpa [headersEq] using h)

#print axioms certified_stream
#print axioms addHeader_ordered
#print axioms addHeaders_ordered

end Owe200.DeclarationBridge
