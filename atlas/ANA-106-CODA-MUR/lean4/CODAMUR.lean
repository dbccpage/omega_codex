namespace CODAMUR

structure Transport (X : Type _) (A : Type _) (Y : Type _) (B : Type _) (p : X → A) (q : Y → B) where
  states : X → Y
  observations : A → B
  commutes : ∀ x, q (states x) = observations (p x)

def Transport.comp {X A Y B Z C : Type _} {p : X → A} {q : Y → B} {r : Z → C}
    (f : Transport X A Y B p q) (g : Transport Y B Z C q r) : Transport X A Z C p r where
  states := g.states ∘ f.states
  observations := g.observations ∘ f.observations
  commutes := by intro x; simp [g.commutes, f.commutes]

theorem composite_commutes {X A Y B Z C : Type _} {p : X → A} {q : Y → B} {r : Z → C}
    (f : Transport X A Y B p q) (g : Transport Y B Z C q r) (x : X) :
    r (g.states (f.states x)) = g.observations (f.observations (p x)) := by
  rw [g.commutes, f.commutes]

theorem collision_transports {X A Y B : Type _} {p : X → A} {q : Y → B}
    (f : Transport X A Y B p q) {x y : X} (same : p x = p y) :
    q (f.states x) = q (f.states y) := by rw [f.commutes, f.commutes, same]

theorem postprocess_preserves_collision {X A B : Type _} (p : X → A) (f : A → B)
    {x y : X} (h : p x = p y) : f (p x) = f (p y) := congrArg f h

theorem loss_is_not_recoverable :
    ¬ ∃ recover : Unit → Bool, ∀ b, recover () = b := by
  rintro ⟨recover, h⟩
  have impossible : false = true := (h false).symm.trans (h true)
  cases impossible

end CODAMUR

#check CODAMUR.composite_commutes
#print axioms CODAMUR.composite_commutes
#check CODAMUR.collision_transports
#print axioms CODAMUR.collision_transports
#check CODAMUR.postprocess_preserves_collision
#print axioms CODAMUR.postprocess_preserves_collision
#check CODAMUR.loss_is_not_recoverable
#print axioms CODAMUR.loss_is_not_recoverable


import D01D02D03Records
import L01FiniteCoreAction
import L02TerminalNonBypass
import L03P01T06Soundness
import T01CertificatePasting
import T02T07Kernel
import T03T04T05LossNoCreation
import T04LossAlgebra
import Algebra

/-!
# CODA-MUR programme wrapper (binding only)

Re-exports kernels and reconstruction MUR algebra. Not a second theorem home.
-/


/-!
# CODA-MUR: Certified Representation Transport Records (D01, D02, D03)

**AuthorityEffect:** None.

Defines:
1. `MorphismKind`: Exact, quotient, embedding, approximation, unmeasured
2. `LossRequired`: Predicate indicating when representation change demands loss accounting
3. `LossLedger`: Finite Boolean loss ledger (e, i, a, u) with associative monoidal accumulation
4. `DescentSquareCertificate`: Commuting descent square certificates
-/

namespace CODA_MUR

inductive MorphismKind where
  | exact
  | quotient
  | embedding
  | approximation
  | unmeasured
  deriving DecidableEq, Repr

def LossRequired : MorphismKind -> Prop
  | MorphismKind.quotient => True
  | MorphismKind.approximation => True
  | MorphismKind.unmeasured => True
  | _ => False

theorem quotient_loss_required : LossRequired MorphismKind.quotient := by
  trivial

structure LossLedger where
  e : Bool := false
  i : Bool := false
  a : Bool := false
  u : Bool := false
  deriving DecidableEq, Repr

namespace LossLedger

def empty : LossLedger :=
  ⟨false, false, false, false⟩

def sum (L M : LossLedger) : LossLedger :=
  ⟨L.e || M.e, L.i || M.i, L.a || M.a, L.u || M.u⟩

end LossLedger

/-- Exact D03 commuting descent square certificate. -/
structure DescentSquareCertificate
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    (F : RepA -> RepB) (barF : CoreA -> CoreB)
    (D_A : RepA -> CoreA) (D_B : RepB -> CoreB) : Prop where
  commutes : ∀ x : RepA, D_B (F x) = barF (D_A x)

/-- Certified representation morphism record (GTMUR-D02). -/
structure CertifiedMorphismRecord where
  kind : MorphismKind
  lossDefined : Prop
  chiExists : Prop
  lossLedger : Option LossLedger := none

/-- Representation transport certificate structure (GTMUR-D01). -/
structure RepresentationTransportCertificate where
  source : String
  target : String
  chiCertified : Bool
  lossRecorded : Bool

end CODA_MUR


/-!
Lean 4 proof kernel for GTMUR-L01 and PL-995-1.

AuthorityEffect: None.

GTMUR-L01 says that a representation map induces a finite-core action on the
live accepted core exactly when target descent is total on accepted
representatives and invariant on accepted descent fibers.

PL-995-1 asks for the next functoriality step: once finite-core actions are
induced in this L01 sense, the composite action is not extra declared data. It
is the pointwise composite of the induced actions on live cores.
-/

namespace CODA_MUR

universe uA uB uC vA vB vC

/-- The live finite core is the image of accepted descent. -/
abbrev LiveCore {Rep : Type uA} {Core : Type vA}
    (D : Rep -> Option Core) : Type vA :=
  { c : Core // ∃ x : Rep, D x = some c }

/-- Target packet totality on accepted representatives. -/
def TargetPacketTotal
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    (D_A : RepA -> Option CoreA) (D_B : RepB -> Option CoreB)
    (F : RepA -> RepB) : Prop :=
  ∀ x cA, D_A x = some cA -> ∃ cB, D_B (F x) = some cB

/-- Descent-fiber invariance for accepted representatives. -/
def DescentFiberInvariant
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    (D_A : RepA -> Option CoreA) (D_B : RepB -> Option CoreB)
    (F : RepA -> RepB) : Prop :=
  ∀ x x' cA,
    D_A x = some cA ->
    D_A x' = some cA ->
    D_B (F x) = D_B (F x')

/-- A finite-core action induced by a representation map. -/
structure FiniteCoreAction
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    (D_A : RepA -> Option CoreA) (D_B : RepB -> Option CoreB)
    (F : RepA -> RepB) where
  act : LiveCore D_A -> CoreB
  spec :
    ∀ x cA, (hx : D_A x = some cA) ->
      D_B (F x) = some (act ⟨cA, ⟨x, hx⟩⟩)

theorem FiniteCoreAction.target_total
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (A : FiniteCoreAction D_A D_B F) :
    TargetPacketTotal D_A D_B F := by
  intro x cA hx
  exact ⟨A.act ⟨cA, ⟨x, hx⟩⟩, A.spec x cA hx⟩

theorem FiniteCoreAction.fiber_invariant
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (A : FiniteCoreAction D_A D_B F) :
    DescentFiberInvariant D_A D_B F := by
  intro x x' cA hx hx'
  let c₁ : LiveCore D_A := ⟨cA, ⟨x, hx⟩⟩
  let c₂ : LiveCore D_A := ⟨cA, ⟨x', hx'⟩⟩
  have hact : A.act c₁ = A.act c₂ := by
    exact congrArg A.act (Subtype.ext rfl)
  calc
    D_B (F x) = some (A.act c₁) := A.spec x cA hx
    _ = some (A.act c₂) := congrArg some hact
    _ = D_B (F x') := (A.spec x' cA hx').symm

noncomputable def chosenLiveRep
    {Rep : Type uA} {Core : Type vA}
    {D : Rep -> Option Core} (c : LiveCore D) : Rep :=
  Classical.choose c.property

theorem chosenLiveRep_spec
    {Rep : Type uA} {Core : Type vA}
    {D : Rep -> Option Core} (c : LiveCore D) :
    D (chosenLiveRep c) = some c.val :=
  Classical.choose_spec c.property

noncomputable def inducedCoreValue
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (hTot : TargetPacketTotal D_A D_B F)
    (c : LiveCore D_A) : CoreB :=
  Classical.choose (hTot (chosenLiveRep c) c.val (chosenLiveRep_spec c))

theorem inducedCoreValue_spec
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (hTot : TargetPacketTotal D_A D_B F)
    (c : LiveCore D_A) :
    D_B (F (chosenLiveRep c)) = some (inducedCoreValue hTot c) :=
  Classical.choose_spec (hTot (chosenLiveRep c) c.val (chosenLiveRep_spec c))

/-- Construct the induced finite-core action from totality and fiber invariance. -/
noncomputable def inducedFiniteCoreAction
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (hTot : TargetPacketTotal D_A D_B F)
    (hInv : DescentFiberInvariant D_A D_B F) :
    FiniteCoreAction D_A D_B F where
  act := inducedCoreValue hTot
  spec := by
    intro x cA hx
    let c : LiveCore D_A := ⟨cA, ⟨x, hx⟩⟩
    have hChosen :
        D_B (F (chosenLiveRep c)) = some (inducedCoreValue hTot c) :=
      inducedCoreValue_spec hTot c
    have hSame : D_B (F (chosenLiveRep c)) = D_B (F x) :=
      hInv (chosenLiveRep c) x cA (chosenLiveRep_spec c) hx
    change D_B (F x) = some (inducedCoreValue hTot c)
    exact hSame.symm.trans hChosen

/-- GTMUR-L01: finite-core actions exist exactly under totality and fiber invariance. -/
theorem finiteCoreAction_exists_iff_total_and_fiberInvariant
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB} :
    Nonempty (FiniteCoreAction D_A D_B F) ↔
      TargetPacketTotal D_A D_B F ∧ DescentFiberInvariant D_A D_B F := by
  constructor
  · intro h
    rcases h with ⟨A⟩
    exact ⟨A.target_total, A.fiber_invariant⟩
  · intro h
    exact ⟨inducedFiniteCoreAction h.1 h.2⟩

/-- Induced actions are unique on the live core. -/
theorem finiteCoreAction_unique
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (A B : FiniteCoreAction D_A D_B F) :
    A.act = B.act := by
  funext c
  rcases c.property with ⟨x, hx⟩
  have hA := A.spec x c.val hx
  have hB := B.spec x c.val hx
  have hSome : some (A.act c) = some (B.act c) := hA.symm.trans hB
  exact Option.some.inj hSome

/-- A target refusal on an accepted representative blocks any induced action. -/
theorem finiteCoreAction_refusal_blocks
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (x : RepA) (cA : CoreA)
    (hx : D_A x = some cA)
    (hRefuse : D_B (F x) = none) :
    ¬ Nonempty (FiniteCoreAction D_A D_B F) := by
  intro h
  rcases h with ⟨A⟩
  have hSpec := A.spec x cA hx
  rw [hRefuse] at hSpec
  cases hSpec

/-- A descent-fiber mismatch blocks any induced action. -/
theorem finiteCoreAction_fiber_mismatch_blocks
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (x x' : RepA) (cA : CoreA)
    (hx : D_A x = some cA)
    (hx' : D_A x' = some cA)
    (hMismatch : D_B (F x) ≠ D_B (F x')) :
    ¬ Nonempty (FiniteCoreAction D_A D_B F) := by
  intro h
  rcases h with ⟨A⟩
  exact hMismatch (A.fiber_invariant x x' cA hx hx')

/-- An induced finite-core action maps live cores to live cores. -/
def FiniteCoreAction.liveMap
    {RepA : Type uA} {RepB : Type uB}
    {CoreA : Type vA} {CoreB : Type vB}
    {D_A : RepA -> Option CoreA} {D_B : RepB -> Option CoreB}
    {F : RepA -> RepB}
    (A : FiniteCoreAction D_A D_B F)
    (c : LiveCore D_A) : LiveCore D_B :=
  ⟨A.act c, by
    rcases c.property with ⟨x, hx⟩
    exact ⟨F x, A.spec x c.val hx⟩⟩

/-- PL-995-1: induced finite-core actions compose without extra declared data. -/
def FiniteCoreAction.comp
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> Option CoreA}
    {D_B : RepB -> Option CoreB}
    {D_C : RepC -> Option CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    (GAction : FiniteCoreAction D_B D_C G)
    (FAction : FiniteCoreAction D_A D_B F) :
    FiniteCoreAction D_A D_C (fun x => G (F x)) where
  act := fun c => GAction.act (FAction.liveMap c)
  spec := by
    intro x cA hx
    let c : LiveCore D_A := ⟨cA, ⟨x, hx⟩⟩
    have hF : D_B (F x) = some (FAction.act c) :=
      FAction.spec x cA hx
    have hG :
        D_C (G (F x)) =
          some (GAction.act ⟨FAction.act c, ⟨F x, hF⟩⟩) :=
      GAction.spec (F x) (FAction.act c) hF
    have hLive :
        (⟨FAction.act c, ⟨F x, hF⟩⟩ : LiveCore D_B) =
          FAction.liveMap c := by
      exact Subtype.ext rfl
    change D_C (G (F x)) = some (GAction.act (FAction.liveMap c))
    exact hG.trans (congrArg some (congrArg GAction.act hLive))

/-- Any separately supplied composite action agrees with the derived composite. -/
theorem finiteCoreAction_functoriality
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> Option CoreA}
    {D_B : RepB -> Option CoreB}
    {D_C : RepC -> Option CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    (FAction : FiniteCoreAction D_A D_B F)
    (GAction : FiniteCoreAction D_B D_C G)
    (GFAction : FiniteCoreAction D_A D_C (fun x => G (F x))) :
    GFAction.act = (GAction.comp FAction).act :=
  finiteCoreAction_unique GFAction (GAction.comp FAction)

end CODA_MUR

#print axioms CODA_MUR.finiteCoreAction_exists_iff_total_and_fiberInvariant
#print axioms CODA_MUR.finiteCoreAction_unique
#print axioms CODA_MUR.finiteCoreAction_refusal_blocks
#print axioms CODA_MUR.finiteCoreAction_fiber_mismatch_blocks
#print axioms CODA_MUR.finiteCoreAction_functoriality


/-!
Lean 4 proof kernel for GTMUR-L02 / MUR-T6: Terminal Non-Bypass.

The point is deliberately small. A descent certificate may permit a transport
attempt, but target authority is a separate target-side terminalization witness
plus target-side `IsAuth`. This file proves the definitional projection and a
concrete countermodel to "χ alone implies authority", as well as an explicit
concrete transport countermodel where the commuting square is verified.

AuthorityEffect: None.
-/

namespace CODA_MUR

set_option linter.checkUnivs false

universe u v

/-- Minimal target-regime data needed for terminal non-bypass. -/
structure TerminalRegime where
  Rep : Type u
  Terminal : Type v
  terminalize : Rep -> Option Terminal
  IsAuth : Terminal -> Prop

/-- Target authority requires an accepted terminal representation. -/
def TargetAuthority (R : TerminalRegime) (x : R.Rep) : Prop :=
  ∃ t, R.terminalize x = some t ∧ R.IsAuth t

/-- GTMUR-L02: target authority unfolds to a target terminal plus `IsAuth`. -/
theorem targetAuthority_unfolds
    (B : TerminalRegime.{u, v}) (x : B.Rep) :
    TargetAuthority B x ↔
      ∃ t : B.Terminal, B.terminalize x = some t ∧ B.IsAuth t :=
  Iff.rfl

/-- A target authority proof contains target terminalization. -/
theorem targetAuthority_implies_terminalized
    (B : TerminalRegime.{u, v}) (x : B.Rep) :
    TargetAuthority B x -> ∃ t : B.Terminal, B.terminalize x = some t := by
  intro h
  rcases h with ⟨t, ht, _⟩
  exact ⟨t, ht⟩

/-- A target authority proof contains the target-side authority predicate. -/
theorem targetAuthority_implies_isAuth
    (B : TerminalRegime.{u, v}) (x : B.Rep) :
    TargetAuthority B x -> ∃ t : B.Terminal, B.IsAuth t := by
  intro h
  rcases h with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- A target regime where no representation terminalizes. -/
def noTerminalRegime : TerminalRegime where
  Rep := Unit
  Terminal := Unit
  terminalize := fun _ => none
  IsAuth := fun _ => True

/-- In the no-terminal regime, target authority cannot be inhabited. -/
theorem noTerminalRegime_no_authority :
    ¬ TargetAuthority noTerminalRegime () := by
  intro h
  rcases h with ⟨t, ht, _⟩
  cases ht

/--
There is no valid CODA_MUR rule saying "a descent certificate proposition χ alone
implies target authority". The countermodel has χ true but no target terminal.
-/
theorem chi_alone_does_not_imply_target_authority :
    ¬ (∀ (B : TerminalRegime.{0, 0}) (x : B.Rep) (χ : Prop),
        χ -> TargetAuthority B x) := by
  intro h
  exact noTerminalRegime_no_authority (h noTerminalRegime () True trivial)

/--
MUR-T6 concrete transport countermodel (`4.2):
A concrete commuting square (Bool -> Unit with p = id, q = id, states = const (), observations = const ())
commutes definitionally, yet target authority in noTerminalRegime is strictly uninhabited.
-/
theorem concrete_commuting_square_uninhabited_standing :
    (∀ x : Bool, (fun _ : Unit => ()) ((fun _ : Bool => ()) x) = (fun _ : Bool => ()) (id x)) ∧
    ¬ TargetAuthority noTerminalRegime () := by
  constructor
  · intro x; rfl
  · exact noTerminalRegime_no_authority

end CODA_MUR

#print axioms CODA_MUR.targetAuthority_unfolds
#print axioms CODA_MUR.targetAuthority_implies_terminalized
#print axioms CODA_MUR.targetAuthority_implies_isAuth
#print axioms CODA_MUR.noTerminalRegime_no_authority
#print axioms CODA_MUR.chi_alone_does_not_imply_target_authority
#print axioms CODA_MUR.concrete_commuting_square_uninhabited_standing


import L02TerminalNonBypass

/-!
# CODA-MUR: Soundness is the L02 non-bypass kernel

Publication wrapper. The load-bearing statements are in
`L02TerminalNonBypass.lean`: target authority unfolds to a
terminal plus `IsAuth`, and a descent certificate χ alone does not imply
target standing. There is no vacuous `True` soundness theorem here.
-/

#check CODA_MUR.targetAuthority_unfolds
#print axioms CODA_MUR.targetAuthority_unfolds
#check CODA_MUR.targetAuthority_implies_terminalized
#print axioms CODA_MUR.targetAuthority_implies_terminalized
#check CODA_MUR.chi_alone_does_not_imply_target_authority
#print axioms CODA_MUR.chi_alone_does_not_imply_target_authority


import D01D02D03Records
import L01FiniteCoreAction

/-!
Lean 4 proof kernel for the L01/live-core case of GTMUR-T01.

AuthorityEffect: None.

For finite-core actions induced in the GTMUR-L01 sense, the descent-square
certificate is the `spec` field of `FiniteCoreAction`. Pasting two such
certificates is exactly the `spec` field of the composite action constructed by
`FiniteCoreAction.comp`.

This mechanizes the pointwise certificate-pasting law for live-core actions.
It also mechanizes the generic exact commuting-square pasting law for D03
descent-square certificates.
The full bicategorical coherence of arbitrary certified 2-cells remains the
GTMUR-T02 coherence-data problem.
-/

namespace CODA_MUR

universe uA uB uC vA vB vC

/-- The pointwise pasted certificate for L01-induced finite-core actions. -/
def PastedCertificate
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> Option CoreA}
    {D_B : RepB -> Option CoreB}
    {D_C : RepC -> Option CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    (FAction : FiniteCoreAction D_A D_B F)
    (GAction : FiniteCoreAction D_B D_C G) : Prop :=
  ∀ x cA, (hx : D_A x = some cA) ->
    D_C (G (F x)) =
      some ((GAction.comp FAction).act ⟨cA, ⟨x, hx⟩⟩)

/-- GTMUR-T01, exact D03 form: commuting descent-square certificates paste. -/
theorem descentSquareCertificate_paste
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> CoreA}
    {D_B : RepB -> CoreB}
    {D_C : RepC -> CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    {barF : CoreA -> CoreB} {barG : CoreB -> CoreC}
    (chiF : DescentSquareCertificate F barF D_A D_B)
    (chiG : DescentSquareCertificate G barG D_B D_C) :
    DescentSquareCertificate
      (fun x => G (F x))
      (fun c => barG (barF c))
      D_A
      D_C := by
  constructor
  intro x
  calc
    D_C (G (F x)) = barG (D_B (F x)) := chiG.commutes (F x)
    _ = barG (barF (D_A x)) := by rw [chiF.commutes x]

/-- GTMUR-T01, L01/live-core form: induced certificates paste pointwise. -/
theorem certificate_pasting_from_induced_actions
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> Option CoreA}
    {D_B : RepB -> Option CoreB}
    {D_C : RepC -> Option CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    (FAction : FiniteCoreAction D_A D_B F)
    (GAction : FiniteCoreAction D_B D_C G) :
    PastedCertificate FAction GAction := by
  intro x cA hx
  exact (GAction.comp FAction).spec x cA hx

/--
Any separately supplied composite certificate agrees, on its finite-core action,
with the pasted certificate derived from the two component certificates.
-/
theorem certificate_pasting_agrees_with_composite_action
    {RepA : Type uA} {RepB : Type uB} {RepC : Type uC}
    {CoreA : Type vA} {CoreB : Type vB} {CoreC : Type vC}
    {D_A : RepA -> Option CoreA}
    {D_B : RepB -> Option CoreB}
    {D_C : RepC -> Option CoreC}
    {F : RepA -> RepB} {G : RepB -> RepC}
    (FAction : FiniteCoreAction D_A D_B F)
    (GAction : FiniteCoreAction D_B D_C G)
    (GFAction : FiniteCoreAction D_A D_C (fun x => G (F x))) :
    GFAction.act = (GAction.comp FAction).act :=
  finiteCoreAction_functoriality FAction GAction GFAction

end CODA_MUR

#print axioms CODA_MUR.certificate_pasting_from_induced_actions
#print axioms CODA_MUR.certificate_pasting_agrees_with_composite_action
#print axioms CODA_MUR.descentSquareCertificate_paste


import D01D02D03Records

/-!
# CODA-MUR: Strict locally-discrete bicategory instances (GTMUR-06 / GTMUR-T02-T07)

**AuthorityEffect:** None.
Status: OPEN (bicategory refinement).
-/

namespace CODA_MUR

/-- GTMUR-06: locally-discrete bicategory carrier placeholder under open refinement. -/
def RegChiCarrier : Type := Unit

end CODA_MUR


import D01D02D03Records

/-!
# CODA-MUR: Bicategory and 2-cell kernel

**AuthorityEffect:** None.
Status: OPEN.
-/

namespace CODA_MUR

/-- 2-cell modification structure for representation transport. -/
structure TransportTwoCell where
  source_id : String
  target_id : String
  certified : Bool

end CODA_MUR


import D01D02D03Records

/-!
Lean 4 proof kernels for GTMUR-T03, GTMUR-T04, and GTMUR-T05.

AuthorityEffect: None.

T03 and T05 are encoded as conditional authority-transport rules:
lossy transport requires a ledger, and lossy transport cannot be the sole
source of target authority under the stated no-third-source hypothesis.

T04 is represented by a finite Boolean loss ledger. This captures the
structural accumulation law and its unit/associativity properties. Richer
paper-level components such as equivalence closure and approximation
composition remain semantic refinements of this kernel.
-/

namespace CODA_MUR

/-- Minimal transport evidence relevant to loss-ledger necessity. -/
structure TransportEvidence where
  kind : MorphismKind
  lossDefined : Prop
  chiExists : Prop

/-- Loss accounting admissibility requires every lossy move to define a loss ledger. -/
def LossAccountingAdmissible (F : TransportEvidence) : Prop :=
  LossRequired F.kind -> F.lossDefined

/-- Backward-compatible alias for policy predicate. -/
def AuthorityPreserving := LossAccountingAdmissible

/-- MUR-T7: if loss is required but missing, the move is not loss-accounting admissible. -/
theorem loss_accounting_admissible_necessity
    (F : TransportEvidence)
    (hLossy : LossRequired F.kind)
    (hMissing : ¬ F.lossDefined) :
    ¬ LossAccountingAdmissible F := by
  intro hAdmiss
  exact hMissing (hAdmiss hLossy)

/-- Backward-compatible alias for MUR-T7. -/
abbrev loss_ledger_necessity := loss_accounting_admissible_necessity

/-- Concrete quotient case of MUR-T7. -/
theorem quotient_without_ledger_not_loss_accounting_admissible
    (chi : Prop) :
    ¬ LossAccountingAdmissible
      { kind := MorphismKind.quotient, lossDefined := False, chiExists := chi } := by
  exact loss_accounting_admissible_necessity _ quotient_loss_required (by intro h; exact h)

/-- Backward-compatible alias for quotient case. -/
abbrev quotient_without_ledger_not_authority_preserving := quotient_without_ledger_not_loss_accounting_admissible

theorem bool_or_assoc (a b c : Bool) : (a || b) || c = a || (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_false_or (a : Bool) : false || a = a := by
  cases a <;> rfl

theorem bool_or_false (a : Bool) : a || false = a := by
  cases a <;> rfl

/-- T04 finite-ledger associativity. -/
theorem loss_sum_assoc (L M N : LossLedger) :
    (L.sum M).sum N = L.sum (M.sum N) := by
  cases L with
  | mk Le Li La Lu =>
    cases M with
    | mk Me Mi Ma Mu =>
      cases N with
      | mk Ne Ni Na Nu =>
        cases Le <;> cases Li <;> cases La <;> cases Lu <;>
        cases Me <;> cases Mi <;> cases Ma <;> cases Mu <;>
        cases Ne <;> cases Ni <;> cases Na <;> cases Nu <;> rfl

/-- T04 empty ledger is a left unit. -/
theorem loss_sum_left_unit (L : LossLedger) :
    LossLedger.empty.sum L = L := by
  cases L with
  | mk e i a u =>
    cases e <;> cases i <;> cases a <;> cases u <;> rfl

/-- T04 empty ledger is a right unit. -/
theorem loss_sum_right_unit (L : LossLedger) :
    L.sum LossLedger.empty = L := by
  cases L with
  | mk e i a u =>
    cases e <;> cases i <;> cases a <;> cases u <;> rfl

/-- Composite loss ledger: push forward earlier loss, then accumulate later loss. -/
def composeLoss (push : LossLedger -> LossLedger)
    (lossF lossG : LossLedger) : LossLedger :=
  (push lossF).sum lossG

/-- GTMUR-T04 formula in the finite Boolean ledger kernel. -/
theorem loss_composition_formula
    (push : LossLedger -> LossLedger)
    (lossF lossG : LossLedger) :
    composeLoss push lossF lossG = (push lossF).sum lossG :=
  rfl

/-- Pushforward distributes over finite-ledger sum when declared so. -/
def PushDistributes (push : LossLedger -> LossLedger) : Prop :=
  ∀ L M, push (L.sum M) = (push L).sum (push M)

/-- Pushforward preserves empty ledger when declared so. -/
def PushPreservesEmpty (push : LossLedger -> LossLedger) : Prop :=
  push LossLedger.empty = LossLedger.empty

/-- Identity composition law for ledger transport. -/
theorem loss_identity_left
    (push : LossLedger -> LossLedger)
    (hEmpty : PushPreservesEmpty push)
    (lossF : LossLedger) :
    composeLoss push LossLedger.empty lossF = lossF := by
  unfold composeLoss
  rw [hEmpty]
  exact loss_sum_left_unit lossF

/-- Associativity of three-step Boolean loss accumulation under declared push laws. -/
theorem loss_chain_assoc
    (pushH pushG pushHG : LossLedger -> LossLedger)
    (hComp : ∀ L, pushH (pushG L) = pushHG L)
    (hDistrib : PushDistributes pushH)
    (lossF lossG lossH : LossLedger) :
    composeLoss pushH (composeLoss pushG lossF lossG) lossH =
      (pushHG lossF).sum ((pushH lossG).sum lossH) := by
  unfold composeLoss
  rw [hDistrib]
  rw [hComp]
  exact loss_sum_assoc (pushHG lossF) (pushH lossG) lossH

/-- Minimal no-creation context for lossy morphisms. -/
structure NoCreationContext where
  targetAuthority : Prop
  freshDescent : Prop
  certifiedPreimage : Prop
  noThirdAuthoritySource :
    targetAuthority -> freshDescent ∨ certifiedPreimage

/-- GTMUR-T05: under the exhaustiveness hypothesis, lossy transport cannot be the sole source. -/
theorem lossy_no_creation
    (C : NoCreationContext)
    (hAuthority : C.targetAuthority) :
    C.freshDescent ∨ C.certifiedPreimage :=
  C.noThirdAuthoritySource hAuthority

/-- Authority-by-collapse is refused when neither permitted source is present. -/
theorem authority_by_collapse_refused
    (C : NoCreationContext)
    (hAuthority : C.targetAuthority)
    (hNoFresh : ¬ C.freshDescent)
    (hNoPreimage : ¬ C.certifiedPreimage) :
    False := by
  cases C.noThirdAuthoritySource hAuthority with
  | inl hFresh => exact hNoFresh hFresh
  | inr hPreimage => exact hNoPreimage hPreimage

end CODA_MUR

#print axioms CODA_MUR.loss_ledger_necessity
#print axioms CODA_MUR.quotient_without_ledger_not_authority_preserving
#print axioms CODA_MUR.loss_sum_assoc
#print axioms CODA_MUR.loss_sum_left_unit
#print axioms CODA_MUR.loss_sum_right_unit
#print axioms CODA_MUR.loss_composition_formula
#print axioms CODA_MUR.loss_identity_left
#print axioms CODA_MUR.loss_chain_assoc
#print axioms CODA_MUR.lossy_no_creation
#print axioms CODA_MUR.authority_by_collapse_refused


import T03T04T05LossNoCreation

/-!
Lean 4 proof kernel for the abstract GTMUR-T04 loss-algebra law.

AuthorityEffect: None.

`GTMUR_T03_T04_T05_LossNoCreation.lean` proves a concrete finite Boolean
ledger. This file factors out the theorem actually used by the paper: any
declared loss algebra with associative accumulation, empty ledger units, and
pushforward laws has unital and associative composite loss accounting.
-/

namespace CODA_MUR

universe u

/-- Abstract loss-ledger algebra used by GTMUR-T04. -/
structure LossAlgebra (Loss : Type u) where
  empty : Loss
  sum : Loss -> Loss -> Loss
  sum_assoc : ∀ L M N, sum (sum L M) N = sum L (sum M N)
  empty_sum : ∀ L, sum empty L = L
  sum_empty : ∀ L, sum L empty = L

/-- Pushforward distributes over the declared loss accumulation law. -/
def GenericPushDistributes {Loss : Type u}
    (A : LossAlgebra Loss) (push : Loss -> Loss) : Prop :=
  ∀ L M, push (A.sum L M) = A.sum (push L) (push M)

/-- Pushforward preserves the declared empty ledger. -/
def GenericPushPreservesEmpty {Loss : Type u}
    (A : LossAlgebra Loss) (push : Loss -> Loss) : Prop :=
  push A.empty = A.empty

/-- Generic composite loss: push earlier loss into the codomain, then accumulate. -/
def genericComposeLoss {Loss : Type u}
    (A : LossAlgebra Loss)
    (push : Loss -> Loss)
    (lossF lossG : Loss) : Loss :=
  A.sum (push lossF) lossG

/-- GTMUR-T04 abstract composition formula. -/
theorem generic_loss_composition_formula {Loss : Type u}
    (A : LossAlgebra Loss)
    (push : Loss -> Loss)
    (lossF lossG : Loss) :
    genericComposeLoss A push lossF lossG = A.sum (push lossF) lossG :=
  rfl

/-- Left identity law for generic loss composition. -/
theorem generic_loss_identity_left {Loss : Type u}
    (A : LossAlgebra Loss)
    (push : Loss -> Loss)
    (hEmpty : GenericPushPreservesEmpty A push)
    (lossF : Loss) :
    genericComposeLoss A push A.empty lossF = lossF := by
  unfold genericComposeLoss
  unfold GenericPushPreservesEmpty at hEmpty
  rw [hEmpty]
  exact A.empty_sum lossF

/-- Right identity law for generic loss composition. -/
theorem generic_loss_identity_right {Loss : Type u}
    (A : LossAlgebra Loss)
    (lossF : Loss) :
    genericComposeLoss A (fun L => L) lossF A.empty = lossF := by
  unfold genericComposeLoss
  exact A.sum_empty lossF

/-- Associativity of three-step generic loss accumulation under declared push laws. -/
theorem generic_loss_chain_assoc {Loss : Type u}
    (A : LossAlgebra Loss)
    (pushH pushG pushHG : Loss -> Loss)
    (hComp : ∀ L, pushH (pushG L) = pushHG L)
    (hDistrib : GenericPushDistributes A pushH)
    (lossF lossG lossH : Loss) :
    genericComposeLoss A pushH (genericComposeLoss A pushG lossF lossG) lossH =
      A.sum (pushHG lossF) (A.sum (pushH lossG) lossH) := by
  unfold genericComposeLoss
  rw [hDistrib]
  rw [hComp]
  exact A.sum_assoc (pushHG lossF) (pushH lossG) lossH

/-- The finite Boolean ledger from the T03/T04/T05 file is an instance. -/
def booleanLossAlgebra : LossAlgebra LossLedger where
  empty := LossLedger.empty
  sum := LossLedger.sum
  sum_assoc := loss_sum_assoc
  empty_sum := loss_sum_left_unit
  sum_empty := loss_sum_right_unit

end CODA_MUR

#print axioms CODA_MUR.generic_loss_composition_formula
#print axioms CODA_MUR.generic_loss_identity_left
#print axioms CODA_MUR.generic_loss_identity_right
#print axioms CODA_MUR.generic_loss_chain_assoc
#print axioms CODA_MUR.booleanLossAlgebra


