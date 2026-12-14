import Lean
import Game
import Model.Matrices

/-!
# Transfer of the game's theorems to the complex matrices, checked by Lean

A level of the game proves a statement about the abstract model `QI.theModel`. This file
turns each such proof into a proof about an arbitrary model, and then about the matrices.

For every definition or theorem `c` of the game that depends on `QI.theModel`, the command
`transfer_game` adds a declaration `QIModel.T.c` with one more argument `M : QI.Model`. Its
type and its body are those of `c`, with `QI.theModel` replaced by `M` and every other
dependent constant `d` replaced by `QIModel.T.d M`. Each new declaration is sent to Lean's
kernel, which checks it like any other. So `QIModel.T.QI.H_X_H : ∀ M : QI.Model, …` is a
Lean theorem, and `QIModel.T.QI.H_X_H matrixModel` is the statement for complex matrices.

The second half of the file restates the levels with Mathlib's operations and proves each
restatement by that specialisation.
-/

open Lean Meta Elab Command

namespace QIModel

/-- The name of the copy of `c` that takes the model as an argument. -/
def tname (c : Name) : Name := `QIModel.T ++ c

/-- Replace `QI.theModel` by `m`, and every constant that already has a transferred copy by
that copy applied to `m`. -/
def replaceModel (e m : Expr) : CoreM Expr := do
  let env ← getEnv
  Core.transform e (pre := fun e => do
    match e with
    | .const n ls =>
      if n == ``QI.theModel then return .done m
      else if env.contains (tname n) then return .done (mkApp (mkConst (tname n) ls) m)
      else return .done e
    | _ => return .continue)

/-- Does the constant `c` depend on `QI.theModel`? If it does, make sure its transferred
copy exists. The state collects the constants found not to depend on it. -/
partial def transferConst (c : Name) : StateRefT NameSet CoreM Bool := do
  if c == ``QI.theModel then return true
  let env ← getEnv
  if env.contains (tname c) then return true
  if (← get).contains c then return false
  -- only declarations of the game can depend on the model
  let fromGame := match env.getModuleIdxFor? c with
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Game
    | none => false
  unless fromGame do
    modify (·.insert c)
    return false
  let info ← getConstInfo c
  -- helper declarations made for the compiler only are not part of any proof
  if let .defnInfo dinfo := info then
    unless dinfo.safety == .safe do
      modify (·.insert c)
      return false
  let val? : Option Expr := match info with
    | .defnInfo d => some d.value
    | .thmInfo t => some t.value
    | _ => none
  let mut used := info.type.getUsedConstants
  if let some v := val? then used := used ++ v.getUsedConstants
  let mut dep := false
  for u in used do
    if u != c then
      if ← transferConst u then dep := true
  unless dep do
    modify (·.insert c)
    return false
  let some val := val?
    | throwError "cannot transfer {c}: it depends on the model but has no body"
  let fv : Expr := .fvar ⟨`_transfer_model⟩
  let modelTy := mkConst ``QI.Model
  let newType := Expr.forallE `M modelTy ((← replaceModel info.type fv).abstract #[fv]) .default
  let newVal := Expr.lam `M modelTy ((← replaceModel val fv).abstract #[fv]) .default
  match info with
  | .thmInfo _ =>
    addDecl (.thmDecl { name := tname c, levelParams := info.levelParams, type := newType, value := newVal })
  | .defnInfo d =>
    let dv := mkDefinitionValEx (tname c) info.levelParams newType newVal d.hints d.safety [tname c]
    addDecl (.defnDecl dv)
    setReducibilityStatus (tname c) (← getReducibilityStatus c)
  | _ => unreachable!
  return true

/-- Does `c` depend on `QI.theModel`, through declarations of any module? -/
partial def reachesModel (c : Name) : StateRefT (NameMap Bool) CoreM Bool := do
  if c == ``QI.theModel then return true
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  let some info := (← getEnv).find? c | return false
  let mut used := info.type.getUsedConstants
  if let some v := info.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
  let mut r := false
  for u in used do
    if ← reachesModel u then
      r := true
      break
  modify (·.insert c r)
  return r

/-- Transfer every theorem and definition declared in the game's files, and then check the
result: no copy may still depend on `QI.theModel` by any route, and every declaration of
the game that depends on it must have a copy. Reports how many copies were made. -/
elab "transfer_game" : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if (env.header.moduleNames[idx.toNat]!).getRoot == `Game then
        names := names.push c
  let mut done : Array Name := #[]
  let (_, _) ← liftCoreM <| (do
    for c in names do
      discard <| transferConst c : StateRefT NameSet CoreM Unit).run {}
  let env ← getEnv
  for c in names do
    if env.contains (tname c) then done := done.push c
  let thms := done.filter fun c => (env.find? c).any (· matches .thmInfo _)
  -- completeness and independence
  let (missing, leaking) ← liftCoreM <| (do
    let mut missing : Array Name := #[]
    let mut leaking : Array Name := #[]
    for c in names do
      if env.contains (tname c) then
        if ← reachesModel (tname c) then leaking := leaking.push c
      else if c != ``QI.theModel then
        let isSafe : Bool := match env.find? c with
          | some (.defnInfo dinfo) => dinfo.safety == .safe
          | some (.thmInfo _) => true
          | _ => false
        if isSafe then
          if ← reachesModel c then missing := missing.push c
    return (missing, leaking) : StateRefT (NameMap Bool) CoreM (Array Name × Array Name)).run' {}
  unless missing.isEmpty do
    throwError "these declarations depend on the model but were not transferred: {missing}"
  unless leaking.isEmpty do
    throwError "the copies of these declarations still depend on QI.theModel: {leaking}"
  logInfo m!"transferred {done.size} declarations, of which {thms.size} theorems; \
    no copy depends on QI.theModel and no model-dependent declaration was left out"

transfer_game

/-! ## The twenty levels, stated for complex matrices

Each statement below is written with Mathlib's matrices and the objects of
`Model/Matrices.lean`, and is proved by applying the transferred level theorem to
`matrixModel`. Lean accepts each line only if the game's statement, read in the matrix
model, is the Mathlib statement written here. -/

namespace Levels

open Matrix

/-! ### Pauli World -/

theorem qubit1 : X * Z = X * Z := T.QI.MyGame.Pauli.level1 matrixModel
theorem qubit2 : X * X * Z = Z := T.QI.MyGame.Pauli.level2 matrixModel
theorem qubit3 : X * Z * Z = X := T.QI.MyGame.Pauli.level3 matrixModel
theorem qubit4 : X * (X * Z) = Z := T.QI.MyGame.Pauli.level4 matrixModel
theorem Z_X_Z : Z * X * Z = -X := T.QI.Z_X_Z matrixModel
theorem X_mul_Y : X * Y = Complex.I • Z := T.QI.X_mul_Y matrixModel
theorem Y_sq : Y * Y = 1 := T.QI.Y_sq matrixModel
theorem X_add_Z_sq : (X + Z) * (X + Z) = (2 : ℂ) • (1 : M 2) := T.QI.X_add_Z_sq matrixModel
theorem H_sq : H * H = 1 := T.QI.H_sq matrixModel
theorem H_X_H : H * X * H = Z := T.QI.H_X_H matrixModel

/-! ### Two-Qubit World -/

theorem tensor1 : kron X 1 * kron 1 Z = kron X Z := T.QI.MyGame.TwoQubit.level1 matrixModel
theorem kron_sq (A B : M 2) (hA : A * A = 1) (hB : B * B = 1) : kron A B * kron A B = 1 :=
  T.QI.kron_sq matrixModel A B hA hB
theorem tensor3 : kron X Z * kron X Z = 1 := T.QI.MyGame.TwoQubit.level3 matrixModel
theorem trace_kron_mul (A B C D : M 2) :
    Matrix.trace (kron A B * kron C D) = Matrix.trace (A * C) * Matrix.trace (B * D) :=
  T.QI.trace_kron_mul matrixModel A B C D
theorem kron_anti_anti {m n : ℕ} (A B : M m) (C D : M n) (h1 : A * B = -(B * A))
    (h2 : C * D = -(D * C)) :
    kron A C * kron B D = kron B D * kron A C := T.QI.kron_anti_anti matrixModel A B C D h1 h2
theorem XX_comm_ZZ : kron X X * kron Z Z = kron Z Z * kron X X := T.QI.XX_comm_ZZ matrixModel
theorem kron_unitary (U V : M 2) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (kron U V)ᴴ * kron U V = 1 ∧ kron U V * (kron U V)ᴴ = 1 :=
  T.QI.kron_unitary matrixModel U V hU hV
theorem tensor8 : kron X Z *ᵥ kprod ket0 ket1 = -kprod ket1 ket1 :=
  T.QI.MyGame.TwoQubit.level7 matrixModel
theorem XX_Phi : kron X X *ᵥ Phi = Phi := T.QI.XX_Phi matrixModel
theorem slide_X : kron X 1 *ᵥ Phi = kron 1 X *ᵥ Phi := T.QI.slide_X matrixModel

end Levels

end QIModel
