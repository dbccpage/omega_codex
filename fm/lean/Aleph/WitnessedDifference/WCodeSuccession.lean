import WitnessedDifference.CodeUniverse
import WitnessedDifference.SuccessionNaturals

/-!
# WCodeSuccession: W-code succession naturals, Type-valued recursion, and cyclic obstruction (DER-14201, OWE-250, OWE-251)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (`OWE-250`, `OWE-251`). `DER-500` (`SuccessionNaturals`) characterizes succession
structures `(origin, step)` through bijectivity of `iter S : Nat → α`, carries unary occurrence
histories on host `List`, and states addition `Plus S a b c : Prop` as a relation because
`Minimal S` eliminates only into `Prop`.
- `OWE-250` asks for succession naturals and occurrence histories built inside Codex type formers
  over a two-point floor (`U Bool` / decidable `Ends F`) with zero mention of host `Nat` or host
  `List` in their construction, using host `Nat` only afterward as a comparison target.
- `OWE-251` asks for `Type`-valued step recursion (`stepRec`) and functional addition (`addC`)
  directly on the succession carrier, contrasted with non-initial pointed step structures where
  `Prop`-minimality holds yet `Type`-valued step recursion has zero solutions.

Main results in this model:
1. **Code-universe succession carrier (`SuccCode`, `NCode := El SuccCode`):** Built inside `U Bool`
   via `U.wType U.floor succArity` (`false ↦ U.empty`, `true ↦ U.unit`) with zero mention of host
   `Nat` or `List`. Establishes `succC_ne_zeroC`, `succC_inj`, `ncode_ind`, and `DecidableEq NCode`,
   plus `CodeEquiv (El (SuccCodeU0 e a0)) NCode` over any decidable `U0` floor `Ends F`.
2. **`Type`-valued step recursion and commutative cancellative monoid (`stepRec`, `addC`):**
   Defines total functional recursion `stepRec : {C : Type} → C → (NCode → C → C) → NCode → C`
   with definitional computation equations `stepRec_zero` and `stepRec_succ`, establishes
   uniqueness `stepRec_unique` (initiality among pointed step algebras in `Type`), defines
   `addC : NCode → NCode → NCode` via `stepRec`, and establishes `addC_zero_right`,
   `addC_succ_right`, `addC_zero_left`, `addC_succ_left`, `addC_assoc`, `addC_comm`,
   `addC_cancel_right`, `addC_cancel_left`, and `addC_eq_zeroC`.
3. **Code-universe occurrence histories (`OccHistCode`, `countH`):** For any coded occurrence
   carrier `Ω : U Bool`, builds finite occurrence histories `El (OccHistCode Ω)` inside `U Bool`
   (zero host `List`), defines functional concatenation `appendH` and occurrence counter
   `countH : El (OccHistCode Ω) → NCode` (zero host `Nat`), and establishes
   `countH_append : countH (appendH h1 h2) = addC (countH h1) (countH h2)` and uniqueness
   `countH_unique`.
4. **Cyclic and rho obstructions to `Type`-valued step recursion (`OWE-251`):** On the 2-state
   `Z/2` swap `(Bool, false, Bool.not)` (which satisfies `StepInjective` and `Prop`-`Minimal` while
   failing `OriginFresh`), any target `(C, c0, stepF)` with `stepF (stepF c0) ≠ c0` admits zero
   step-commuting functions `Bool → C` (`z2_swap_no_stepRec`, `z2_swap_no_hom_to_ncode`). Thus
   `Prop`-valued `Minimal` plus `StepInjective` does not yield `Type`-valued `HasTypeStepElim`.
5. **Comparison target (`DER-500`):** Separated in the final section, `ncodePointed` satisfies
   `IsSuccession`, `addC a b = c ↔ Plus ncodePointed a b c`, and `ncodeEquivNat : CodeEquiv NCode Nat`
   transports `addC` to `Nat.add`.

Scope (`OWE-250`, `OWE-251`, `OWE-07`). `NCode`, `OccHistCode`, `stepRec`, and `addC` recover the
iteration carrier, histories, recursion, and sum inside `U Bool` without host `Nat` or `List`; the
step operation itself stays supplied (`OWE-07`), and `S0_lean_core_host` still supplies inductive
`WTree` elimination in Lean core.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.WCodeSuccession

open Aleph.Unpointed (Ends)
open WitnessedDifference.CodeUniverse (WTree CodeEquiv U El)
open WitnessedDifference.SuccessionNaturals
  (Pointed StepInjective OriginFresh Minimal IsSuccession Plus iter stepN)

/-! ## Section 1: `SuccCode` and `NCode` inside `U Bool` (zero `Nat`, zero `List`) -/

/-- Arity code family over the two-point floor `Bool`: `false` has `Empty` arity (origin leaf),
`true` has `Unit` arity (unary step node). -/
def succArity : Bool → U Bool
  | false => U.empty
  | true => U.unit

/-- Reflected W-type code for succession inside `U Bool`. -/
def SuccCode : U Bool :=
  U.wType U.floor succArity

/-- Decoded succession carrier `El SuccCode` (built without host `Nat` or `List`). -/
abbrev NCode : Type :=
  El SuccCode

/-- Origin element of `NCode`. -/
def zeroC : NCode :=
  WTree.sup false Empty.elim

/-- Unary step constructor on `NCode`. -/
def succC (n : NCode) : NCode :=
  WTree.sup true (fun _ : Unit => n)

/-- Every leaf with tag `false` is equal to `zeroC`. -/
theorem sup_false_eq_zeroC (f : Empty → NCode) :
    (WTree.sup false f : NCode) = zeroC :=
  congrArg (WTree.sup false) (funext fun x => Empty.elim x)

/-- Every unary node with tag `true` is `succC` of its `()` child. -/
theorem sup_true_eq_succC (f : Unit → NCode) :
    (WTree.sup true f : NCode) = succC (f ()) :=
  rfl

/-- Origin freshness on `NCode`: `succC n` never equals `zeroC`. -/
theorem succC_ne_zeroC (n : NCode) : succC n ≠ zeroC := by
  intro h
  have hshape : (succC n).shape = zeroC.shape := congrArg WTree.shape h
  exact Bool.noConfusion hshape

/-- Structural `Prop`-induction on `NCode` (derived from `WTree` induction, zero `Nat`). -/
theorem ncode_ind {P : NCode → Prop}
    (hz : P zeroC) (hs : ∀ n : NCode, P n → P (succC n)) :
    ∀ n : NCode, P n := by
  intro t
  change P (t : WTree Bool (fun b => El (succArity b)))
  induction t with
  | sup b f ih =>
    cases b
    · have heq : (WTree.sup false f : NCode) = zeroC := sup_false_eq_zeroC f
      rw [heq]
      exact hz
    · exact hs (f ()) (ih ())

/-! ## Section 2: `Type`-valued step recursion `stepRec` and initiality (`OWE-251`) -/

/-- Total computable `Type`-valued step recursion on `NCode` by structural recursion on `WTree`
(zero relations, zero `Nat`). -/
def stepRec {C : Type} (z : C) (s : NCode → C → C) : NCode → C
  | .sup false _ => z
  | .sup true f => s (f ()) (stepRec z s (f ()))

/-- Computation law at `zeroC` (definitional). -/
theorem stepRec_zero {C : Type} (z : C) (s : NCode → C → C) :
    stepRec z s zeroC = z :=
  rfl

/-- Computation law at `succC n` (definitional). -/
theorem stepRec_succ {C : Type} (z : C) (s : NCode → C → C) (n : NCode) :
    stepRec z s (succC n) = s n (stepRec z s n) :=
  rfl

/-- Non-dependent iterator `iterRec` specialized from `stepRec`. -/
def iterRec {C : Type} (z : C) (stepF : C → C) : NCode → C :=
  stepRec z (fun _ acc => stepF acc)

theorem iterRec_zero {C : Type} (z : C) (stepF : C → C) :
    iterRec z stepF zeroC = z :=
  rfl

theorem iterRec_succ {C : Type} (z : C) (stepF : C → C) (n : NCode) :
    iterRec z stepF (succC n) = stepF (iterRec z stepF n) :=
  rfl

/-- Predecessor on `NCode` defined via `stepRec`. -/
def predC : NCode → NCode :=
  stepRec zeroC (fun k _ => k)

theorem predC_zero : predC zeroC = zeroC :=
  rfl

theorem predC_succ (n : NCode) : predC (succC n) = n :=
  rfl

/-- Step injectivity on `NCode` (empty dependency list). -/
theorem succC_inj {m n : NCode} (h : succC m = succC n) : m = n :=
  congrArg predC h

/-- Uniqueness of `stepRec`: any map `h : NCode → C` satisfying the origin and step equations
equals `stepRec z s` pointwise. -/
theorem stepRec_unique {C : Type} (z : C) (s : NCode → C → C) (h : NCode → C)
    (hz : h zeroC = z) (hs : ∀ n : NCode, h (succC n) = s n (h n)) :
    ∀ n : NCode, h n = stepRec z s n := by
  refine ncode_ind ?_ ?_
  · exact hz
  · intro n ih
    rw [hs n, ih, stepRec_succ]

/-- Initiality of `(NCode, zeroC, succC)` among pointed step algebras in `Type`: for every
`(C, c0, stepF)`, `iterRec c0 stepF` is the unique structure-preserving map `NCode → C`. -/
theorem iterRec_initial {C : Type} (c0 : C) (stepF : C → C) :
    (iterRec c0 stepF zeroC = c0 ∧
      ∀ n : NCode, iterRec c0 stepF (succC n) = stepF (iterRec c0 stepF n)) ∧
    ∀ h : NCode → C,
      h zeroC = c0 → (∀ n : NCode, h (succC n) = stepF (h n)) →
      ∀ n : NCode, h n = iterRec c0 stepF n :=
  ⟨⟨rfl, fun _ => rfl⟩, fun h hz hs => stepRec_unique c0 (fun _ acc => stepF acc) h hz hs⟩

/-- Boolean equality test on `NCode` built via `stepRec` (zero `Nat`). -/
def eqbC : NCode → NCode → Bool :=
  stepRec
    (stepRec true (fun _ _ => false))
    (fun _ eqM => stepRec false (fun k _ => eqM k))

theorem eqbC_refl : ∀ n : NCode, eqbC n n = true :=
  ncode_ind rfl (fun _ ih => ih)

theorem eqbC_eq_iff : ∀ m n : NCode, eqbC m n = true ↔ m = n := by
  refine ncode_ind ?_ ?_
  · refine ncode_ind ?_ ?_
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro n _
      exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (succC_ne_zeroC n h.symm)⟩
  · intro m ihm
    refine ncode_ind ?_ ?_
    · exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (succC_ne_zeroC m h)⟩
    · intro n _
      constructor
      · intro h
        exact congrArg succC ((ihm n).mp h)
      · intro h
        exact (ihm n).mpr (succC_inj h)

/-- Constructive `DecidableEq` on `NCode`. -/
instance instDecidableEqNCode : DecidableEq NCode := fun m n =>
  if h : eqbC m n = true then
    isTrue ((eqbC_eq_iff m n).mp h)
  else
    isFalse (fun heq => h ((eqbC_eq_iff m n).mpr heq))

/-- Over any decidable `U0` floor `Ends F` oriented at `a0 : F`, the W-code in `U F` assigning
`U.empty` to `a0` and `U.unit` to `e.swap a0` is in explicit `CodeEquiv` with `NCode`. -/
def u0TagArity {F : Type} [DecidableEq F] (a0 : F) (x : F) : U F :=
  if x = a0 then U.empty else U.unit

def SuccCodeU0 {F : Type} [DecidableEq F] (_ : Ends F) (a0 : F) : U F :=
  U.wType U.floor (fun x : F => u0TagArity a0 x)

def succCodeU0ToNCode {F : Type} [DecidableEq F] (a0 : F) :
    WTree F (fun x => El (u0TagArity a0 x)) → NCode
  | .sup x f =>
    if hx : x = a0 then
      zeroC
    else
      succC (succCodeU0ToNCode a0 (f (cast (by unfold u0TagArity; rw [if_neg hx]; rfl) ())))

def zeroU0 {F : Type} [DecidableEq F] (a0 : F) : WTree F (fun x => El (u0TagArity a0 x)) :=
  WTree.sup a0 (fun z => Empty.elim (cast (by unfold u0TagArity; rw [if_pos rfl]; rfl) z))

def succU0 {F : Type} [DecidableEq F] (e : Ends F) (a0 : F)
    (t : WTree F (fun x => El (u0TagArity a0 x))) :
    WTree F (fun x => El (u0TagArity a0 x)) :=
  WTree.sup (e.swap a0) (fun _ => t)

def ncodeToSuccCodeU0 {F : Type} [DecidableEq F] (e : Ends F) (a0 : F) :
    NCode → WTree F (fun x => El (u0TagArity a0 x)) :=
  iterRec (zeroU0 a0) (succU0 e a0)

theorem succCodeU0_right_inv {F : Type} [DecidableEq F] (e : Ends F) (a0 : F) :
    ∀ n : NCode, succCodeU0ToNCode a0 (ncodeToSuccCodeU0 e a0 n) = n := by
  refine ncode_ind ?_ ?_
  · unfold ncodeToSuccCodeU0 iterRec stepRec zeroC zeroU0 succCodeU0ToNCode
    rw [dif_pos rfl]
    rfl
  · intro n ih
    change succCodeU0ToNCode a0 (succU0 e a0 (ncodeToSuccCodeU0 e a0 n)) = succC n
    unfold succU0 succCodeU0ToNCode
    rw [dif_neg (e.free a0)]
    exact congrArg succC ih

theorem succCodeU0_left_inv {F : Type} [DecidableEq F] (e : Ends F) (a0 : F) :
    ∀ t : WTree F (fun x => El (u0TagArity a0 x)),
      ncodeToSuccCodeU0 e a0 (succCodeU0ToNCode a0 t) = t := by
  intro t
  induction t with
  | sup x f ih =>
    obtain ⟨w, hw⟩ := e.oneOrbit
    have hcover : x = a0 ∨ x = e.swap a0 := by
      rcases hw a0 with ha0 | ha0 <;> rcases hw x with hx | hx
      · exact Or.inl (hx.trans ha0.symm)
      · exact Or.inr (hx.trans (congrArg e.swap ha0.symm))
      · refine Or.inr (hx.trans ?_)
        rw [ha0, e.invol]
      · exact Or.inl (hx.trans ha0.symm)
    rcases hcover with rfl | rfl
    · unfold succCodeU0ToNCode
      rw [dif_pos rfl]
      change zeroU0 x = WTree.sup x f
      unfold zeroU0
      refine congrArg (WTree.sup x) (funext fun z => ?_)
      exact Empty.elim (cast (by unfold u0TagArity; rw [if_pos rfl]; rfl) z)
    · unfold succCodeU0ToNCode
      rw [dif_neg (e.free a0)]
      let u0 : El (u0TagArity a0 (e.swap a0)) :=
        cast (by unfold u0TagArity; rw [if_neg (e.free a0)]; rfl) ()
      change succU0 e a0 (ncodeToSuccCodeU0 e a0 (succCodeU0ToNCode a0 (f u0))) =
        WTree.sup (e.swap a0) f
      rw [ih u0]
      unfold succU0
      refine congrArg (WTree.sup (e.swap a0)) (funext fun z => ?_)
      have hz : z = u0 := by
        have h1 : El (u0TagArity a0 (e.swap a0)) = Unit := by
          unfold u0TagArity
          rw [if_neg (e.free a0)]
          rfl
        exact @CodeUniverse.atMostOne_of_floor_atMostOne Unit (fun () () => rfl)
          ⟨El (u0TagArity a0 (e.swap a0)), cast (by rw [h1]) CodeUniverse.UCode.unit⟩ z u0
      rw [hz]

/-- Explicit `CodeEquiv` between `El (SuccCodeU0 e a0)` over any decidable `U0` floor and `NCode`. -/
def equivSuccCodeU0 {F : Type} [DecidableEq F] (e : Ends F) (a0 : F) :
    CodeEquiv (El (SuccCodeU0 e a0)) NCode where
  toFun := succCodeU0ToNCode a0
  invFun := ncodeToSuccCodeU0 e a0
  left_inv := succCodeU0_left_inv e a0
  right_inv := succCodeU0_right_inv e a0

/-! ## Section 3: Functional addition `addC` and commutative cancellative monoid laws -/

/-- Total functional addition on `NCode` defined via `iterRec` / `stepRec`. -/
def addC (m n : NCode) : NCode :=
  iterRec m succC n

theorem addC_zero_right (m : NCode) : addC m zeroC = m :=
  rfl

theorem addC_succ_right (m n : NCode) : addC m (succC n) = succC (addC m n) :=
  rfl

theorem addC_zero_left : ∀ n : NCode, addC zeroC n = n := by
  refine ncode_ind rfl ?_
  intro n ih
  rw [addC_succ_right, ih]

theorem addC_succ_left (m : NCode) : ∀ n : NCode, addC (succC m) n = succC (addC m n) := by
  refine ncode_ind rfl ?_
  intro n ih
  rw [addC_succ_right, ih, addC_succ_right]

theorem addC_assoc (a b : NCode) : ∀ c : NCode, addC (addC a b) c = addC a (addC b c) := by
  refine ncode_ind rfl ?_
  intro c ih
  rw [addC_succ_right, ih, addC_succ_right, addC_succ_right]

theorem addC_comm (a : NCode) : ∀ b : NCode, addC a b = addC b a := by
  refine ncode_ind ?_ ?_
  · rw [addC_zero_right, addC_zero_left]
  · intro b ih
    rw [addC_succ_right, addC_succ_left, ih]

theorem addC_cancel_right {a b : NCode} : ∀ c : NCode, addC a c = addC b c → a = b := by
  refine ncode_ind (fun h => h) ?_
  intro c ih h
  exact ih (succC_inj h)

theorem addC_cancel_left {a b c : NCode} (h : addC c a = addC c b) : a = b := by
  apply addC_cancel_right c
  rw [addC_comm a c, addC_comm b c]
  exact h

theorem addC_eq_zeroC {a : NCode} : ∀ {b : NCode}, addC a b = zeroC → a = zeroC ∧ b = zeroC := by
  refine @ncode_ind (fun b => addC a b = zeroC → a = zeroC ∧ b = zeroC) ?_ ?_
  · intro h
    exact ⟨h, rfl⟩
  · intro b _ h
    exact False.elim (succC_ne_zeroC (addC a b) h)

/-! ## Section 4: Occurrence histories inside `U Bool` without host `List` (`OWE-250`) -/

/-- Payload code family for history nodes (`false` = empty-history unit tag, `true` = `Ω` entry). -/
def histPayload (Ω : U Bool) : Bool → U Bool
  | false => U.unit
  | true => Ω

/-- Child-arity code family for history nodes (`false` = `Empty`, `true` = `Unit`). -/
def histChildArity (Ω : U Bool) (tag : Sigma (fun b : Bool => El (histPayload Ω b))) : U Bool :=
  succArity tag.1

/-- Code in `U Bool` for finite occurrence histories with entries in `El Ω` (zero host `List`). -/
def OccHistCode (Ω : U Bool) : U Bool :=
  U.wType (U.sigma U.floor (histPayload Ω)) (histChildArity Ω)

/-- Decoded occurrence-history carrier inside `U Bool` (zero host `List`). -/
abbrev OccHist (Ω : U Bool) : Type :=
  El (OccHistCode Ω)

def nilH {Ω : U Bool} : OccHist Ω :=
  WTree.sup ⟨false, ()⟩ Empty.elim

def consH {Ω : U Bool} (x : El Ω) (h : OccHist Ω) : OccHist Ω :=
  WTree.sup ⟨true, x⟩ (fun _ : Unit => h)

/-- Computable functional recursion on `OccHist Ω` into `Type`. -/
def histRec {Ω : U Bool} {C : Type} (hnil : C) (hcons : El Ω → OccHist Ω → C → C) :
    OccHist Ω → C
  | .sup ⟨false, ()⟩ _ => hnil
  | .sup ⟨true, x⟩ f => hcons x (f ()) (histRec hnil hcons (f ()))

theorem histRec_nil {Ω : U Bool} {C : Type} (hnil : C) (hcons : El Ω → OccHist Ω → C → C) :
    histRec hnil hcons (nilH : OccHist Ω) = hnil :=
  rfl

theorem histRec_cons {Ω : U Bool} {C : Type} (hnil : C) (hcons : El Ω → OccHist Ω → C → C)
    (x : El Ω) (h : OccHist Ω) :
    histRec hnil hcons (consH x h) = hcons x h (histRec hnil hcons h) :=
  rfl

theorem occHist_ind {Ω : U Bool} {P : OccHist Ω → Prop}
    (hnil : P nilH) (hcons : ∀ (x : El Ω) (h : OccHist Ω), P h → P (consH x h)) :
    ∀ h : OccHist Ω, P h := by
  intro t
  change P (t : WTree (Sigma (fun b : Bool => El (histPayload Ω b)))
    (fun tag => El (histChildArity Ω tag)))
  induction t with
  | sup tag f ih =>
    rcases tag with ⟨b, payload⟩
    cases b
    · cases payload
      have hf : f = Empty.elim := funext fun z => Empty.elim z
      have heq : (WTree.sup ⟨false, ()⟩ f : OccHist Ω) = nilH :=
        congrArg (WTree.sup (⟨false, ()⟩ : Sigma (fun b : Bool => El (histPayload Ω b)))) hf
      rw [heq]
      exact hnil
    · exact hcons payload (f ()) (ih ())

/-- Functional history concatenation (zero host `List`). -/
def appendH {Ω : U Bool} (h1 h2 : OccHist Ω) : OccHist Ω :=
  histRec h2 (fun x _ acc => consH x acc) h1

theorem appendH_nil_left {Ω : U Bool} (h : OccHist Ω) :
    appendH nilH h = h :=
  rfl

theorem appendH_cons_left {Ω : U Bool} (x : El Ω) (h1 h2 : OccHist Ω) :
    appendH (consH x h1) h2 = consH x (appendH h1 h2) :=
  rfl

/-- Occurrence count valued in `NCode` (zero host `Nat`). -/
def countH {Ω : U Bool} : OccHist Ω → NCode :=
  histRec zeroC (fun _ _ acc => succC acc)

theorem countH_nil {Ω : U Bool} : countH (nilH : OccHist Ω) = zeroC :=
  rfl

theorem countH_cons {Ω : U Bool} (x : El Ω) (h : OccHist Ω) :
    countH (consH x h) = succC (countH h) :=
  rfl

theorem countH_append {Ω : U Bool} (h1 h2 : OccHist Ω) :
    countH (appendH h1 h2) = addC (countH h1) (countH h2) := by
  refine @occHist_ind Ω (fun a => countH (appendH a h2) = addC (countH a) (countH h2)) ?_ ?_ h1
  · change countH h2 = addC zeroC (countH h2)
    exact (addC_zero_left (countH h2)).symm
  · intro x t ih
    change succC (countH (appendH t h2)) = addC (succC (countH t)) (countH h2)
    rw [ih, addC_succ_left]

/-- `countH` is the unique `NCode`-valued map additive over `appendH` sending singletons to
`succC zeroC`. -/
theorem countH_unique {Ω : U Bool} (f : OccHist Ω → NCode)
    (hadd : ∀ a b : OccHist Ω, f (appendH a b) = addC (f a) (f b))
    (hone : ∀ x : El Ω, f (consH x nilH) = succC zeroC) :
    ∀ h : OccHist Ω, f h = countH h := by
  refine occHist_ind ?_ ?_
  · have h0 : addC (f nilH) (f nilH) = addC zeroC (f nilH) := by
      have happ : f (appendH nilH nilH) = addC (f nilH) (f nilH) := hadd nilH nilH
      rw [appendH_nil_left] at happ
      exact happ.symm.trans (addC_zero_left (f nilH)).symm
    exact addC_cancel_right (f nilH) h0
  · intro x t ih
    have hc : consH x t = appendH (consH x nilH) t := rfl
    rw [hc, hadd, hone x, ih, addC_succ_left, addC_zero_left]
    rfl

/-! ## Section 5: Cyclic and rho countermodels for `Type`-valued step recursion (`OWE-251`) -/

/-- `Type`-valued step eliminator schema on a pointed step structure `S : Pointed α`. -/
def HasTypeStepElim {α : Type} (S : Pointed α) : Prop :=
  ∀ (C : Type) (c0 : C) (stepF : C → C),
    ∃ h : α → C, h S.origin = c0 ∧ ∀ x : α, h (S.step x) = stepF (h x)

/-- `(NCode, zeroC, succC)` as a `Pointed` structure. -/
def ncodePointed : Pointed NCode :=
  ⟨zeroC, succC⟩

theorem ncodePointed_hasTypeStepElim : HasTypeStepElim ncodePointed :=
  fun _ c0 stepF => ⟨iterRec c0 stepF, rfl, fun _ => rfl⟩

/-- Finite 2-state `Z/2` cyclic succession `(Bool, false, Bool.not)`. -/
def z2SwapPointed : Pointed Bool :=
  ⟨false, Bool.not⟩

theorem z2_swap_injective_and_minimal :
    StepInjective z2SwapPointed ∧ Minimal z2SwapPointed ∧ ¬ OriginFresh z2SwapPointed := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  · intro P h0 hs b
    cases b
    · exact h0
    · exact hs false h0
  · intro hf
    exact hf true rfl

/-- Cyclic obstruction (`OWE-251`): for every target `(C, c0, stepF)` with `stepF (stepF c0) ≠ c0`,
zero step-commuting functions `Bool → C` exist out of `z2SwapPointed`. -/
theorem z2_swap_no_stepRec {C : Type} (c0 : C) (stepF : C → C)
    (hne : stepF (stepF c0) ≠ c0) :
    ¬ ∃ h : Bool → C, h false = c0 ∧ ∀ b : Bool, h (!b) = stepF (h b) := by
  rintro ⟨h, h0, hs⟩
  have h1 : h true = stepF c0 := by
    have ht := hs false
    rw [h0] at ht
    exact ht
  have h2 : h false = stepF (stepF c0) := by
    have hf := hs true
    rw [h1] at hf
    exact hf
  exact hne (h2.symm.trans h0)

/-- Specializing `z2_swap_no_stepRec` to `(NCode, zeroC, succC)` refutes `HasTypeStepElim` on
`z2SwapPointed`, separating `Prop`-`Minimal` + `StepInjective` from `HasTypeStepElim`. -/
theorem z2_swap_no_hom_to_ncode :
    ¬ (∃ h : Bool → NCode, h false = zeroC ∧ ∀ b : Bool, h (!b) = succC (h b)) ∧
    ¬ HasTypeStepElim z2SwapPointed := by
  have hno := z2_swap_no_stepRec zeroC succC (succC_ne_zeroC (succC zeroC))
  exact ⟨hno, fun helim => hno (helim NCode zeroC succC)⟩

/-- On `DER-500`'s `boolRho` (`origin = false`, `step _ = true`, where `OriginFresh` and `Minimal`
hold while `StepInjective` fails), zero step-commuting maps into `NCode` exist. -/
theorem boolRho_no_hom_to_ncode :
    ¬ ∃ h : Bool → NCode, h false = zeroC ∧ ∀ b : Bool, h true = succC (h b) := by
  rintro ⟨h, h0, hs⟩
  have h1 : h true = succC zeroC := by
    have ht := hs false
    rw [h0] at ht
    exact ht
  have h2 : succC zeroC = succC (succC zeroC) := by
    have ht := hs true
    rw [h1] at ht
    exact ht
  have hinj : zeroC = succC zeroC := succC_inj h2
  exact succC_ne_zeroC zeroC hinj.symm

/-! ## Section 6: Comparison bridge to `DER-500` and external `Nat` (`OWE-250`) -/

/-- `ncodePointed` satisfies all three `DER-500` clauses (`StepInjective`, `OriginFresh`, `Minimal`). -/
theorem ncodePointed_isSuccession : IsSuccession ncodePointed where
  inj := fun _ _ h => succC_inj h
  fresh := succC_ne_zeroC
  minimal := fun _ h0 hs => ncode_ind h0 hs

/-- Comparison map `NCode → Nat` defined via `iterRec`. -/
def ncodeToNat : NCode → Nat :=
  iterRec 0 Nat.succ

/-- Inverse comparison map `Nat → NCode` (`DER-500` `iter`). -/
def natToNCode : Nat → NCode :=
  iter ncodePointed

theorem ncodeToNat_left_inv : ∀ n : NCode, natToNCode (ncodeToNat n) = n := by
  refine ncode_ind rfl ?_
  intro n ih
  change succC (natToNCode (ncodeToNat n)) = succC n
  rw [ih]

theorem ncodeToNat_right_inv : ∀ k : Nat, ncodeToNat (natToNCode k) = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (ncodeToNat (natToNCode k)) = Nat.succ k
    rw [ih]

/-- Explicit two-sided `CodeEquiv NCode Nat` witnessing that `NCode` recovers host `Nat` up to
choice-free isomorphism. -/
def ncodeEquivNat : CodeEquiv NCode Nat where
  toFun := ncodeToNat
  invFun := natToNCode
  left_inv := ncodeToNat_left_inv
  right_inv := ncodeToNat_right_inv

theorem ncodeToNat_addC (a : NCode) :
    ∀ b : NCode, ncodeToNat (addC a b) = ncodeToNat a + ncodeToNat b := by
  refine ncode_ind ?_ ?_
  · rfl
  · intro b ih
    change Nat.succ (ncodeToNat (addC a b)) = ncodeToNat a + Nat.succ (ncodeToNat b)
    rw [ih]
    rfl

theorem addC_natToNCode_eq_stepN (a : NCode) :
    ∀ k : Nat, addC a (natToNCode k) = stepN ncodePointed k a := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change succC (addC a (natToNCode k)) = succC (stepN ncodePointed k a)
    rw [ih]

/-- Total functional `addC` coincides with `DER-500`'s relational `Plus ncodePointed`. -/
theorem addC_iff_plus (a b c : NCode) :
    addC a b = c ↔ Plus ncodePointed a b c := by
  constructor
  · intro h
    subst h
    refine @ncode_ind (fun x => Plus ncodePointed a x (addC a x)) ⟨0, rfl, rfl⟩ ?_ b
    intro n ⟨k, hk1, hk2⟩
    exact ⟨k + 1, congrArg succC hk1, congrArg succC hk2⟩
  · rintro ⟨k, hk1, hk2⟩
    rw [← hk1, ← hk2]
    exact addC_natToNCode_eq_stepN a k

end WitnessedDifference.WCodeSuccession
