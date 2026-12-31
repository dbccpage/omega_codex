import KernelObservations

namespace Owe200.TargetEnvironment

open Lean
open Owe200.CorrectedHost (Binding observes)

/-- The signatures use de Bruijn indices. Binder names do not enter conversion. -/
private def allE (domain body : Expr) (bi := BinderInfo.default) : Expr :=
  .forallE .anonymous domain body bi

private abbrev var := Expr.bvar
private abbrev propE := Expr.sort .zero

private def eqAt (u : Level) (A a b : Expr) := mkApp3 (.const ``Eq [u]) A a b
private def iffAt (a b : Expr) := mkApp2 (.const ``Iff []) a b

def equalityDecl (u : Name) : Declaration :=
  let l := Level.param u
  let ty := allE (.sort l) (allE (var 0) (allE (var 1) propE)) .implicit
  let reflTy := allE (.sort l) (allE (var 0) (eqAt l (var 1) (var 0) (var 0))) .implicit
  .inductDecl [u] 2 [⟨``Eq, ty, [⟨``Eq.refl, reflTy⟩]⟩] false

def iffDecl : Declaration :=
  let ty := allE propE (allE propE propE)
  let args := allE (allE (var 1) (var 1)) (allE (allE (var 1) (var 3)) (iffAt (var 3) (var 2)))
  let introTy := allE propE (allE propE args .implicit) .implicit
  .inductDecl [] 2 [⟨``Iff, ty, [⟨``Iff.intro, introTy⟩]⟩] false

def propextType : Expr :=
  allE propE (allE propE
    (allE (iffAt (var 1) (var 0)) (eqAt (.succ .zero) propE (var 2) (var 1))) .implicit) .implicit

def quotSoundType (u : Name) : Expr :=
  let l := Level.param u
  let rel := allE (var 0) (allE (var 1) propE)
  let q := mkApp2 (.const ``Quot [l]) (var 4) (var 3)
  let mk := mkApp2 (.const ``Quot.mk [l]) (var 4) (var 3)
  let result := eqAt l q (.app mk (var 2)) (.app mk (var 1))
  let body := allE (mkApp2 (var 2) (var 1) (var 0)) result
  allE (.sort l) (allE rel (allE (var 1) (allE (var 2) body .implicit) .implicit) .implicit) .implicit

/-- Only these two native axiom declarations, at their standard types. -/
def primitive (a : AxiomVal) : Bool :=
  !a.isUnsafe && match a.levelParams with
    | [] => a.name == ``propext && a.type == propextType
    | [u] => a.name == ``Quot.sound && a.type == quotSoundType u
    | _ => false

private def reserved (n : Name) : Bool :=
  [``Classical.choice, ``sorryAx, ``propext, ``Quot.sound, ``Eq, ``Eq.refl, ``Eq.rec,
   ``Iff, ``Iff.intro, ``Iff.rec, ``Quot, ``Quot.mk, ``Quot.ind, ``Quot.lift].contains n

/-- Axioms are checked at their signatures. Declarations introducing the
    primitives used by those signatures are checked at their constructor types. -/
def allowed (d : Declaration) : Bool :=
  match d with
  | .axiomDecl a => primitive a
  | .quotDecl => true
  | .defnDecl a => a.safety == .safe && !reserved a.name
  | .thmDecl a => !reserved a.name
  | .opaqueDecl a => !a.isUnsafe && !reserved a.name
  | .mutualDefnDecl _ => false
  | .inductDecl ps _ _ unsafeFlag =>
    !unsafeFlag && (!d.getNames.any reserved ||
      match ps with
      | [] => d == iffDecl
      | [u] => d == equalityDecl u
      | _ => false)

def step (env : Kernel.Environment) (d : Declaration) : Option Kernel.Environment := do
  guard (allowed d && env.header.trustLevel == 0)
  let next ← (env.addDeclCore 0 0 d none).toOption
  guard (next.header.trustLevel == 0 && (next.find? ``Classical.choice).isNone &&
    (next.find? ``sorryAx).isNone)
  return next

def replay (env : Kernel.Environment) (ds : List Declaration) : Option Kernel.Environment :=
  ds.foldlM step env

/-- A step records the actual corrected kernel call as well as the policy. -/
inductive Trace : Kernel.Environment → List Declaration → Kernel.Environment → Prop where
  | nil : Trace E [] E
  | cons : step E d = some E' → Trace E' ds F → Trace E (d :: ds) F

theorem replay_iff_trace {E F : Kernel.Environment} {ds : List Declaration} :
    replay E ds = some F ↔ Trace E ds F := by
  induction ds generalizing E with
  | nil =>
    constructor
    · intro h; cases (Option.some.inj h); exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    constructor
    · intro h
      cases one : step E d with
      | none => simp [replay, List.foldlM, one] at h
      | some E' =>
        exact .cons one (ih.mp (by simpa [replay, List.foldlM, one] using h))
    · intro h
      cases h with
      | cons one rest => simpa [replay, List.foldlM, one] using ih.mpr rest

theorem step_checked {E F : Kernel.Environment} {d : Declaration} (h : step E d = some F) :
    allowed d = true ∧ (E.addDeclCore 0 0 d none).toOption = some F ∧
      (F.find? ``Classical.choice).isNone = true ∧ (F.find? ``sorryAx).isNone = true := by
  simp [step, Option.bind_eq_some_iff, guard] at h
  obtain ⟨⟨policy, _⟩, installed, _, choiceFree, clean⟩ := h
  exact ⟨policy, installed, by simp [choiceFree], by simp [clean]⟩

theorem Trace.all_allowed {E F : Kernel.Environment} {ds : List Declaration} (t : Trace E ds F) :
    ∀ d ∈ ds, allowed d = true := by
  induction t with
  | nil => simp
  | cons h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (step_checked h).1
    · exact ih _ hd

theorem axiom_policy {a : AxiomVal} (h : allowed (.axiomDecl a) = true) :
    a.isUnsafe = false ∧
      ((a.name = ``propext ∧ a.levelParams = [] ∧ a.type == propextType) ∨
       ∃ u, a.name = ``Quot.sound ∧ a.levelParams = [u] ∧ a.type == quotSoundType u) := by
  cases ls : a.levelParams with
  | nil =>
    simp [allowed, primitive, ls, Bool.and_eq_true] at h
    exact ⟨h.1, .inl ⟨h.2.1, rfl, h.2.2⟩⟩
  | cons u us =>
    cases us with
    | nil =>
      simp [allowed, primitive, ls, Bool.and_eq_true] at h
      exact ⟨h.1, .inr ⟨u, h.2.1, rfl, h.2.2⟩⟩
    | cons v vs => simp [allowed, primitive, ls] at h

/-- The mathematical starting condition. The executable entry point obtains
    its starting environment only from Lean's trust-zero empty constructor. -/
def EmptyStart (E : Kernel.Environment) : Prop :=
  E.header.trustLevel = 0 ∧ E.quotInit = false ∧ ∀ n, E.find? n = none

def correctVersion : Bool := Lean.githash == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

/-- The operational typed judgment includes checking the telescope, both
    endpoints at A, and their conversion. The stream supplies the environment. -/
def Judgment (seed : Kernel.Environment) (ds : List Declaration) (U : List Name)
    (Γ : List Binding) (t u A : Expr) : Prop :=
  correctVersion = true ∧ EmptyStart seed ∧ ∃ E, Trace seed ds E ∧ observes (.ofKernelEnv E) U Γ t u A = true

theorem judgment_iff {seed ds U Γ t u A} (version : correctVersion = true) (empty : EmptyStart seed) :
    Judgment seed ds U Γ t u A ↔
      (replay seed ds).any (fun E => observes (.ofKernelEnv E) U Γ t u A) = true := by
  cases h : replay seed ds with
  | none =>
    constructor
    · rintro ⟨_, _, E, trace, _⟩
      have := replay_iff_trace.mpr trace
      simp [h] at this
    · simp
  | some F =>
    constructor
    · rintro ⟨_, _, E, trace, ok⟩
      have eq := replay_iff_trace.mpr trace
      rw [h] at eq
      cases Option.some.inj eq
      exact ok
    · intro ok; exact ⟨version, empty, F, replay_iff_trace.mp h, ok⟩

theorem Trace.excludes_choice {E F ds} (h : Trace E ds F) (initial : E.find? ``Classical.choice = none) :
    F.find? ``Classical.choice = none := by
  induction h with
  | nil => exact initial
  | cons one _ ih => exact ih (by simpa using (step_checked one).2.2.1)

theorem Judgment.axioms_allowed {seed ds U Γ t u A} (h : Judgment seed ds U Γ t u A)
    (a : AxiomVal) (mem : Declaration.axiomDecl a ∈ ds) :
    a.isUnsafe = false ∧
      ((a.name = ``propext ∧ a.levelParams = [] ∧ a.type == propextType) ∨
       ∃ v, a.name = ``Quot.sound ∧ a.levelParams = [v] ∧ a.type == quotSoundType v) := by
  obtain ⟨_, _, _, trace, _⟩ := h
  exact axiom_policy (trace.all_allowed _ mem)

def run (ds : List Declaration) (U : List Name) (Γ : List Binding) (t u A : Expr) : IO Bool := do
  if !correctVersion then
    throw <| IO.userError "The judgment requires corrected Lean 4.33.1"
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  return (replay seed ds).any fun E => observes (.ofKernelEnv E) U Γ t u A

#print axioms Trace.excludes_choice
#print axioms Judgment.axioms_allowed
#print axioms Lean.Kernel.Environment.addDeclCore
#print axioms replay_iff_trace
#print axioms step_checked
#print axioms Trace.all_allowed
#print axioms axiom_policy
#print axioms judgment_iff

end Owe200.TargetEnvironment
