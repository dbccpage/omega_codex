import Aleph.Core.«1.2.AlephIR»

/-!
# `FaithfulExpr`: the Lean kernel term language, and its exact boundary with `AbsorbedExpr`

AuthorityEffect: None.

ALEPHIR_REFACTOR_010 (TARGET 010, part 2).

`AlephCore.IR.AbsorbedExpr` (6 constructors, `Aleph/Core/1.2.AlephIR.lean`) is the
Aleph kernel's view of a Lean term.  It has no `let`, no projections, no
literals, no binder annotations, no binder names, no universe parameters and
no universe instantiation of constants.  `FaithfulExpr` below has all of them:
it is Lean's closed kernel term language (`Lean.Expr` without `fvar`, `mvar`
and `mdata`).

* `fvar`/`mvar` never occur in a declaration's type or value stored in an
  environment (closed terms only).
* `mdata` is left out on purpose: the `export-ir-v2` trees erase it and count
  the erasures (`tree_stats.mdata_erased`).  A record with an erased `mdata`
  node cannot be rebuilt exactly, so the blind replay (`AlephIR/BlindReplay.lean`)
  refuses it instead of rebuilding something else.

`toAbsorbed` is a *total* function `FaithfulExpr → Option AbsorbedExpr`.  The
boundary between the two kernels is the predicate `InFragment`, and
`toAbsorbed_isSome_iff` proves that the projection succeeds exactly on it.
`embed_toAbsorbed` proves that what the projection keeps is everything except
binder names: re-embedding the result gives back the input with binder names
erased.  So the information the 6-constructor kernel drops is, exactly:
binder names always, and the whole term whenever it leaves `InFragment`.

Constant names: `AbsorbedExpr.const` holds a `String`.  `toAbsorbed` is
parametric in an encoder/decoder pair and keeps a constant only when the
decoder gives the name back (`encodeChecked`), so the round trip holds by
construction whatever the string encoding is.  The concrete pair used by the
tooling is `FName.dotted` / `FName.ofDotted`.

Core only: no `Classical`, no `propext`-dependent tactic beyond what `simp`
and `cases` produce; the axiom report is printed at the end of the file.
-/

set_option autoImplicit false

namespace AlephIR.Faithful

open AlephCore.IR (AbsorbedExpr)

/-- Hierarchical names, as `Lean.Name`. -/
inductive FName where
  | anonymous
  | str (pre : FName) (s : String)
  | num (pre : FName) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Universe levels, as `Lean.Level` without metavariables. -/
inductive FLevel where
  | zero
  | succ (l : FLevel)
  | max (a b : FLevel)
  | imax (a b : FLevel)
  | param (n : FName)
  deriving DecidableEq, Repr, Inhabited

/-- Binder annotations, as `Lean.BinderInfo`. -/
inductive FBinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving DecidableEq, Repr, Inhabited

/-- Literals, as `Lean.Literal`. -/
inductive FLiteral where
  | natVal (n : Nat)
  | strVal (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- Closed Lean kernel terms (`Lean.Expr` without `fvar`, `mvar`, `mdata`). -/
inductive FaithfulExpr where
  | bvar (idx : Nat)
  | sort (l : FLevel)
  | const (n : FName) (ls : List FLevel)
  | app (fn arg : FaithfulExpr)
  | lam (n : FName) (ty body : FaithfulExpr) (bi : FBinderInfo)
  | forallE (n : FName) (ty body : FaithfulExpr) (bi : FBinderInfo)
  | letE (n : FName) (ty val body : FaithfulExpr) (nonDep : Bool)
  | lit (l : FLiteral)
  | proj (s : FName) (idx : Nat) (e : FaithfulExpr)
  deriving DecidableEq, Repr, Inhabited

/-! ## Levels that are numerals -/

/-- `succ^n zero`. -/
def FLevel.ofNat : Nat → FLevel
  | 0 => .zero
  | n + 1 => .succ (FLevel.ofNat n)

/-- The numeral a level spells, if it is `succ^n zero`.  `max 1 0` is *not*
read as `1`: it is a different kernel term, and identifying the two would
make the projection forget a difference. -/
def FLevel.numeral? : FLevel → Option Nat
  | .zero => some 0
  | .succ l => (FLevel.numeral? l).map (· + 1)
  | _ => none

theorem FLevel.numeral?_ofNat (n : Nat) : (FLevel.ofNat n).numeral? = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FLevel.ofNat, FLevel.numeral?, ih]

theorem FLevel.ofNat_of_numeral? : ∀ {l : FLevel} {n : Nat}, l.numeral? = some n → FLevel.ofNat n = l
  | .zero, n, h => by
    simp [FLevel.numeral?] at h
    subst h
    rfl
  | .succ l, n, h => by
    simp only [FLevel.numeral?] at h
    cases hl : l.numeral? with
    | none => simp [hl] at h
    | some m =>
      simp [hl] at h
      subst h
      simp [FLevel.ofNat, FLevel.ofNat_of_numeral? hl]
  | .max _ _, _, h => by simp [FLevel.numeral?] at h
  | .imax _ _, _, h => by simp [FLevel.numeral?] at h
  | .param _, _, h => by simp [FLevel.numeral?] at h

/-! ## Constant names -/

/-- Keep an encoded name only when the decoder gives the same name back. -/
def encodeChecked (enc : FName → Option String) (dec : String → FName) (n : FName) :
    Option String :=
  match enc n with
  | some s => if dec s = n then some s else none
  | none => none

theorem encodeChecked_sound {enc : FName → Option String} {dec : String → FName}
    {n : FName} {s : String} (h : encodeChecked enc dec n = some s) : dec s = n := by
  unfold encodeChecked at h
  cases he : enc n with
  | none => simp [he] at h
  | some t =>
    simp only [he] at h
    by_cases hd : dec t = n
    · simp [hd] at h
      subst h
      exact hd
    · simp [hd] at h

/-! ## The boundary -/

/-- The fragment that the 6-constructor kernel represents. -/
inductive InFragment (enc : FName → Option String) (dec : String → FName) : FaithfulExpr → Prop where
  | bvar (i : Nat) : InFragment enc dec (.bvar i)
  | sort (l : FLevel) (n : Nat) : l.numeral? = some n → InFragment enc dec (.sort l)
  | const (c : FName) (s : String) : encodeChecked enc dec c = some s →
      InFragment enc dec (.const c [])
  | app (f a : FaithfulExpr) : InFragment enc dec f → InFragment enc dec a →
      InFragment enc dec (.app f a)
  | lam (n : FName) (t b : FaithfulExpr) : InFragment enc dec t → InFragment enc dec b →
      InFragment enc dec (.lam n t b .default)
  | forallE (n : FName) (t b : FaithfulExpr) : InFragment enc dec t → InFragment enc dec b →
      InFragment enc dec (.forallE n t b .default)

/-- Total projection to the Aleph kernel. -/
def toAbsorbed (enc : FName → Option String) (dec : String → FName) :
    FaithfulExpr → Option AbsorbedExpr
  | .bvar i => some (.bvar i)
  | .sort l => l.numeral?.map AbsorbedExpr.sort
  | .const c [] => (encodeChecked enc dec c).map AbsorbedExpr.const
  | .const _ (_ :: _) => none
  | .app f a =>
    match toAbsorbed enc dec f, toAbsorbed enc dec a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam _ t b .default =>
    match toAbsorbed enc dec t, toAbsorbed enc dec b with
    | some t', some b' => some (.lam t' b')
    | _, _ => none
  | .forallE _ t b .default =>
    match toAbsorbed enc dec t, toAbsorbed enc dec b with
    | some t', some b' => some (.pi t' b')
    | _, _ => none
  | .lam _ _ _ _ => none
  | .forallE _ _ _ _ => none
  | .letE _ _ _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- The 6-constructor kernel inside the faithful one (anonymous binders,
default binder annotations, numeral levels, no universe instantiation). -/
def embed (dec : String → FName) : AbsorbedExpr → FaithfulExpr
  | .bvar i => .bvar i
  | .sort n => .sort (FLevel.ofNat n)
  | .const s => .const (dec s) []
  | .app f a => .app (embed dec f) (embed dec a)
  | .lam t b => .lam .anonymous (embed dec t) (embed dec b) .default
  | .pi t b => .forallE .anonymous (embed dec t) (embed dec b) .default

/-- Erase every binder name (the only thing `toAbsorbed` forgets on its domain). -/
def eraseNames : FaithfulExpr → FaithfulExpr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (eraseNames f) (eraseNames a)
  | .lam _ t b bi => .lam .anonymous (eraseNames t) (eraseNames b) bi
  | .forallE _ t b bi => .forallE .anonymous (eraseNames t) (eraseNames b) bi
  | .letE _ t v b nd => .letE .anonymous (eraseNames t) (eraseNames v) (eraseNames b) nd
  | .lit l => .lit l
  | .proj s i e => .proj s i (eraseNames e)

variable {enc : FName → Option String} {dec : String → FName}

/-- What the projection keeps: everything except binder names. -/
theorem embed_toAbsorbed : ∀ {e : FaithfulExpr} {a : AbsorbedExpr},
    toAbsorbed enc dec e = some a → embed dec a = eraseNames e
  | .bvar i, a, h => by
    simp [toAbsorbed] at h
    subst h
    rfl
  | .sort l, a, h => by
    simp only [toAbsorbed] at h
    cases hl : l.numeral? with
    | none => simp [hl] at h
    | some n =>
      simp [hl] at h
      subst h
      simp [embed, eraseNames, FLevel.ofNat_of_numeral? hl]
  | .const c [], a, h => by
    simp only [toAbsorbed] at h
    cases hc : encodeChecked enc dec c with
    | none => simp [hc] at h
    | some s =>
      simp [hc] at h
      subst h
      simp [embed, eraseNames, encodeChecked_sound hc]
  | .const _ (_ :: _), _, h => by simp [toAbsorbed] at h
  | .app f x, a, h => by
    simp only [toAbsorbed] at h
    cases hf : toAbsorbed enc dec f with
    | none => simp [hf] at h
    | some f' =>
      cases hx : toAbsorbed enc dec x with
      | none => simp [hf, hx] at h
      | some x' =>
        simp [hf, hx] at h
        subst h
        simp [embed, eraseNames, embed_toAbsorbed hf, embed_toAbsorbed hx]
  | .lam _ t b .default, a, h => by
    simp only [toAbsorbed] at h
    cases ht : toAbsorbed enc dec t with
    | none => simp [ht] at h
    | some t' =>
      cases hb : toAbsorbed enc dec b with
      | none => simp [ht, hb] at h
      | some b' =>
        simp [ht, hb] at h
        subst h
        simp [embed, eraseNames, embed_toAbsorbed ht, embed_toAbsorbed hb]
  | .forallE _ t b .default, a, h => by
    simp only [toAbsorbed] at h
    cases ht : toAbsorbed enc dec t with
    | none => simp [ht] at h
    | some t' =>
      cases hb : toAbsorbed enc dec b with
      | none => simp [ht, hb] at h
      | some b' =>
        simp [ht, hb] at h
        subst h
        simp [embed, eraseNames, embed_toAbsorbed ht, embed_toAbsorbed hb]
  | .lam _ _ _ .implicit, _, h => by simp [toAbsorbed] at h
  | .lam _ _ _ .strictImplicit, _, h => by simp [toAbsorbed] at h
  | .lam _ _ _ .instImplicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .implicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .strictImplicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .instImplicit, _, h => by simp [toAbsorbed] at h
  | .letE _ _ _ _ _, _, h => by simp [toAbsorbed] at h
  | .lit _, _, h => by simp [toAbsorbed] at h
  | .proj _ _ _, _, h => by simp [toAbsorbed] at h

/-- The projection succeeds on the fragment. -/
theorem toAbsorbed_of_inFragment : ∀ {e : FaithfulExpr}, InFragment enc dec e →
    ∃ a, toAbsorbed enc dec e = some a
  | _, .bvar i => ⟨_, rfl⟩
  | _, .sort l n h => ⟨.sort n, by simp [toAbsorbed, h]⟩
  | _, .const c s h => ⟨.const s, by simp [toAbsorbed, h]⟩
  | _, .app f x hf hx => by
    obtain ⟨f', hf'⟩ := toAbsorbed_of_inFragment hf
    obtain ⟨x', hx'⟩ := toAbsorbed_of_inFragment hx
    exact ⟨.app f' x', by simp [toAbsorbed, hf', hx']⟩
  | _, .lam n t b ht hb => by
    obtain ⟨t', ht'⟩ := toAbsorbed_of_inFragment ht
    obtain ⟨b', hb'⟩ := toAbsorbed_of_inFragment hb
    exact ⟨.lam t' b', by simp [toAbsorbed, ht', hb']⟩
  | _, .forallE n t b ht hb => by
    obtain ⟨t', ht'⟩ := toAbsorbed_of_inFragment ht
    obtain ⟨b', hb'⟩ := toAbsorbed_of_inFragment hb
    exact ⟨.pi t' b', by simp [toAbsorbed, ht', hb']⟩

/-- Only on the fragment. -/
theorem inFragment_of_toAbsorbed : ∀ {e : FaithfulExpr} {a : AbsorbedExpr},
    toAbsorbed enc dec e = some a → InFragment enc dec e
  | .bvar i, _, _ => .bvar i
  | .sort l, a, h => by
    simp only [toAbsorbed] at h
    cases hl : l.numeral? with
    | none => simp [hl] at h
    | some n => exact .sort l n hl
  | .const c [], a, h => by
    simp only [toAbsorbed] at h
    cases hc : encodeChecked enc dec c with
    | none => simp [hc] at h
    | some s => exact .const c s hc
  | .const _ (_ :: _), _, h => by simp [toAbsorbed] at h
  | .app f x, a, h => by
    simp only [toAbsorbed] at h
    cases hf : toAbsorbed enc dec f with
    | none => simp [hf] at h
    | some f' =>
      cases hx : toAbsorbed enc dec x with
      | none => simp [hf, hx] at h
      | some x' => exact .app f x (inFragment_of_toAbsorbed hf) (inFragment_of_toAbsorbed hx)
  | .lam n t b .default, a, h => by
    simp only [toAbsorbed] at h
    cases ht : toAbsorbed enc dec t with
    | none => simp [ht] at h
    | some t' =>
      cases hb : toAbsorbed enc dec b with
      | none => simp [ht, hb] at h
      | some b' => exact .lam n t b (inFragment_of_toAbsorbed ht) (inFragment_of_toAbsorbed hb)
  | .forallE n t b .default, a, h => by
    simp only [toAbsorbed] at h
    cases ht : toAbsorbed enc dec t with
    | none => simp [ht] at h
    | some t' =>
      cases hb : toAbsorbed enc dec b with
      | none => simp [ht, hb] at h
      | some b' => exact .forallE n t b (inFragment_of_toAbsorbed ht) (inFragment_of_toAbsorbed hb)
  | .lam _ _ _ .implicit, _, h => by simp [toAbsorbed] at h
  | .lam _ _ _ .strictImplicit, _, h => by simp [toAbsorbed] at h
  | .lam _ _ _ .instImplicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .implicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .strictImplicit, _, h => by simp [toAbsorbed] at h
  | .forallE _ _ _ .instImplicit, _, h => by simp [toAbsorbed] at h
  | .letE _ _ _ _ _, _, h => by simp [toAbsorbed] at h
  | .lit _, _, h => by simp [toAbsorbed] at h
  | .proj _ _ _, _, h => by simp [toAbsorbed] at h

/-- The exact boundary: the projection is defined precisely on `InFragment`. -/
theorem toAbsorbed_isSome_iff (e : FaithfulExpr) :
    (∃ a, toAbsorbed enc dec e = some a) ↔ InFragment enc dec e :=
  ⟨fun ⟨_, h⟩ => inFragment_of_toAbsorbed h, toAbsorbed_of_inFragment⟩

/-- The kernel inside the faithful language is a section of the projection
for an encoder/decoder pair under which every string survives the round trip. -/
theorem toAbsorbed_embed (h : ∀ s, encodeChecked enc dec (dec s) = some s) : ∀ (a : AbsorbedExpr),
    toAbsorbed enc dec (embed dec a) = some a
  | .bvar _ => rfl
  | .sort n => by simp [embed, toAbsorbed, FLevel.numeral?_ofNat]
  | .const s => by simp [embed, toAbsorbed, h s]
  | .app f x => by
    simp [embed, toAbsorbed, toAbsorbed_embed h f, toAbsorbed_embed h x]
  | .lam t b => by
    simp [embed, toAbsorbed, toAbsorbed_embed h t, toAbsorbed_embed h b]
  | .pi t b => by
    simp [embed, toAbsorbed, toAbsorbed_embed h t, toAbsorbed_embed h b]

/-! ## What the 6-constructor kernel cannot hold (each refused, never approximated) -/

theorem let_outside (n : FName) (t v b : FaithfulExpr) (nd : Bool) :
    toAbsorbed enc dec (.letE n t v b nd) = none := rfl
theorem proj_outside (s : FName) (i : Nat) (e : FaithfulExpr) :
    toAbsorbed enc dec (.proj s i e) = none := rfl
theorem nat_outside (k : Nat) : toAbsorbed enc dec (.lit (.natVal k)) = none := rfl
theorem str_outside (s : String) : toAbsorbed enc dec (.lit (.strVal s)) = none := rfl
theorem implicit_outside (n : FName) (t b : FaithfulExpr) :
    toAbsorbed enc dec (.forallE n t b .implicit) = none := rfl
theorem instImplicit_outside (n : FName) (t b : FaithfulExpr) :
    toAbsorbed enc dec (.forallE n t b .instImplicit) = none := rfl
theorem universe_instance_outside (c : FName) (l : FLevel) (ls : List FLevel) :
    toAbsorbed enc dec (.const c (l :: ls)) = none := rfl
theorem universe_param_outside (u : FName) :
    toAbsorbed enc dec (.sort (.param u)) = none := rfl
theorem universe_max_outside (a b : FLevel) :
    toAbsorbed enc dec (.sort (.max a b)) = none := rfl

/-- Two faithful terms that differ only in a binder annotation are distinct,
yet neither has an image in the 6-constructor kernel when the annotation is
not `default`: the kernel cannot merge them by accident. -/
theorem binderInfo_is_kept (n : FName) (t b : FaithfulExpr) :
    FaithfulExpr.forallE n t b .default ≠ .forallE n t b .implicit := by
  intro h
  cases h

/-! ## Concrete constant-name encoding used by the tooling -/

/-- Dotted rendering of a name whose components are all non-empty strings
without `.`; `none` otherwise (numeric components, empty or dotted strings). -/
def FName.dotted : FName → Option String
  | .anonymous => none
  | .str .anonymous s => if s.isEmpty || s.contains '.' then none else some s
  | .str p s =>
    if s.isEmpty || s.contains '.' then none
    else (FName.dotted p).map (· ++ "." ++ s)
  | .num _ _ => none

/-- Inverse reading of `FName.dotted`. -/
def FName.ofDotted (s : String) : FName :=
  (s.splitOn ".").foldl (fun acc c => .str acc c) .anonymous

#guard encodeChecked FName.dotted FName.ofDotted (.str (.str .anonymous "Nat") "add") == some "Nat.add"
#guard encodeChecked FName.dotted FName.ofDotted (.num (.str .anonymous "x") 1) == none
#guard encodeChecked FName.dotted FName.ofDotted (.str .anonymous "a.b") == none

end AlephIR.Faithful

#print axioms AlephIR.Faithful.embed_toAbsorbed
#print axioms AlephIR.Faithful.toAbsorbed_isSome_iff
#print axioms AlephIR.Faithful.toAbsorbed_embed
#print axioms AlephIR.Faithful.FLevel.ofNat_of_numeral?
#print axioms AlephIR.Faithful.binderInfo_is_kept
