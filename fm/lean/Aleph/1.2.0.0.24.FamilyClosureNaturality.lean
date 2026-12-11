/-!
# Aleph.«1.2.0.0.24.FamilyClosureNaturality»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/FamilyClosureNaturality.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.24.FamilyClosureNaturality` is a filing address.
-/

/-!
# Presentation-family base, and closing a declared family under words

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from
`research/closed_family/lean/ClosedFamily/Closure.lean` (the closure construction and its
laws) and `research/closed_family/CLAIM_LEDGER.md` (the item CF-18). The base definitions
of Section 1 are reconstructed from the archival source in this repository,
`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/PresentationNaturality.lean`
(with `DiffInterface.lean` and `ContactKernel.lean` beside it); that source imports a sealed
kernel which this module cannot import, so the minimal base is restated here. The module
imports nothing. It is the shared base for later modules on family embedding and on natural
section holonomy.

Layer: formal distinction. DAG parent: DER-15.

Section 1 declares: `DiffObs` (a carrier `X` with a readout `delta` into `R`, a zero
predicate and its three laws), `ZeroRel`, `NonZeroPair` (the admissible pairs), `Bij`
(explicit two-sided inverse), `PresIso` between two observers with `refl`, `symm`, `trans`,
`PresIso.mapPair` on pairs and the laws `mapPair_refl`, `mapPair_trans`, `mapPair_symm_left`,
`mapPair_symm_right`; the flat `Family` (one carrier, declared arrows with source and target
observers), `Sec`, `IsNatural`; and the heterogeneous `HFamily` (objects, `Hom a b`, an
observer per object, a `PresIso` per hom), `HSec`, `HIsNatural`. Names follow the atlas.

Section 2, the content of this module, works over a flat `Family`: words `Path D a b` of
declared arrows taken forwards or backwards, concatenation, reversal, interpretation `pathIso`
by `refl`, `symm`, `trans` only, and the family `closure D` whose arrows are the words. It
states the bundle laws on `mapPair` (empty word, concatenation, word then its reversal), that
naturality along a declared arrow gives naturality backwards along it and hence along every
word, that a section is natural for `closure D` exactly when natural for `D`, that a natural
section exists for `D` exactly when for `closure D`, and that closing twice adds nothing.
Section 3 gives fixtures: `Bool` with negation (no natural section) and `Bool` with the
identity arrow (a natural section), each before and after closing.

Admissions: chosen carriers `Type` (monomorphic, as in the atlas); the invertible per-arrow
maps are supplied (each `PresIso` is data given to the family, with explicit inverse); the
family `D` is declared, not derived; the fixture readout is `xor` with zero predicate
`v = false`. `DecidableEq` is used only through `decide` on `Bool` in fixtures.

Definitional notes, not carried as results: `Sec (closure D) = Sec D` holds by unfolding
(closing changes arrows, not objects), recorded as the helper `sec_closure_eq`. The word law
`nil_comp` (left unit) is `rfl` and is declared as a helper. The laws are on `mapPair` only, not on equality of `PresIso`
records; no theorem here says two `PresIso` records are equal.

Differences from the legacy: the base is reconstructed here instead of pinned verbatim; the
statements are the legacy ones; `closure_contains_inverse` and `closure_contains_composite`
are carried as the arrows `closureInv` and `closureComp` with their interpretation
(`mapPair_closureInv`, `mapPair_closureComp`) rather than as bare definitions.

Negative fixtures: `negFam_no_natural` shows that naturality is a real condition (the
negation arrow fixes no admissible pair); `negFam_closure_no_natural` shows that closing does
not manufacture a section; `idFam_closure_has_natural` and `idFam_has_natural` show the
statements are not vacuous. The hypothesis `IsNatural D s` of `natural_symm` is needed:
`negFam_const_not_natural_backwards` exhibits a section failing naturality forwards and backwards.

OPEN, not carried (CF-18): record-level laws on `PresIso` (equality of records), families with
relations among arrows, closure of a heterogeneous `HFamily`, and invariance of the witness
data of the fixed-point obstruction under closing. `HFamily`, `HSec`, `HIsNatural` are declared
for later modules; nothing about them is stated here. No categorical structure is claimed.
-/

namespace WitnessedDifference.FamilyClosureNaturality

variable {A B C X R X' R' X'' R'' : Type}

/-! ## 1. Base -/

/-- An observer on a carrier `X` with readout `delta` into `R`, a zero predicate on `R`,
and the three laws making the induced zero relation an equivalence. -/
structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ t, Zero (delta t t)
  zero_symm : ∀ {t k}, Zero (delta t k) → Zero (delta k t)
  zero_trans : ∀ {t k z}, Zero (delta t k) → Zero (delta k z) → Zero (delta t z)

/-- The zero relation of an observer. -/
def ZeroRel (P : DiffObs X R) (t k : X) : Prop := P.Zero (P.delta t k)

/-- The admissible pair bundle: pairs of carrier points that the observer does not
identify. -/
abbrev NonZeroPair (P : DiffObs X R) : Type := { u : X × X // ¬ ZeroRel P u.1 u.2 }

/-- A bijection given with an explicit two-sided inverse. -/
structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ j, fwd (bwd j) = j
  bwd_fwd : ∀ i, bwd (fwd i) = i

/-- The identity bijection. -/
def Bij.rfl' (A : Type) : Bij A A := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

/-- The inverse bijection. -/
def Bij.symm (e : Bij A B) : Bij B A := ⟨e.bwd, e.fwd, e.bwd_fwd, e.fwd_bwd⟩

/-- Composition of bijections, first `f` then `g`. -/
def Bij.trans (e : Bij A B) (g : Bij B C) : Bij A C :=
  ⟨fun i => g.fwd (e.fwd i), fun m => e.bwd (g.bwd m),
   fun m => by rw [e.fwd_bwd, g.fwd_bwd],
   fun i => by rw [g.bwd_fwd, e.bwd_fwd]⟩

/-- A presentation isomorphism: bijections of carriers and of readouts that transport
`delta` and the zero predicate. Supplied data (an admission). -/
structure PresIso (P : DiffObs X R) (Q : DiffObs X' R') where
  car : Bij X X'
  res : Bij R R'
  delta_transport : ∀ t k, res.fwd (P.delta t k) = Q.delta (car.fwd t) (car.fwd k)
  zero_transport : ∀ w, P.Zero w ↔ Q.Zero (res.fwd w)

/-- A presentation isomorphism carries the zero relation of one observer to the other. -/
theorem zeroRel_transport {P : DiffObs X R} {Q : DiffObs X' R'}
    (K : PresIso P Q) (t k : X) :
    ZeroRel P t k ↔ ZeroRel Q (K.car.fwd t) (K.car.fwd k) := by
  have hh := K.zero_transport (P.delta t k)
  rw [K.delta_transport t k] at hh
  exact hh

/-- The identity presentation isomorphism. -/
def PresIso.refl (P : DiffObs X R) : PresIso P P :=
  ⟨Bij.rfl' X, Bij.rfl' R, fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- The reverse presentation isomorphism. -/
def PresIso.symm {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    PresIso Q P where
  car := K.car.symm
  res := K.res.symm
  delta_transport t' k' := by
    have hh := congrArg K.res.bwd
      (K.delta_transport (K.car.bwd t') (K.car.bwd k'))
    rw [K.res.bwd_fwd, K.car.fwd_bwd, K.car.fwd_bwd] at hh
    exact hh.symm
  zero_transport w' := by
    have hh := K.zero_transport (K.res.bwd w')
    rw [K.res.fwd_bwd] at hh
    exact hh.symm

/-- Composition of presentation isomorphisms, first `F` then `G`. -/
def PresIso.trans {P : DiffObs X R} {Q : DiffObs X' R'} {W : DiffObs X'' R''}
    (K : PresIso P Q) (L : PresIso Q W) : PresIso P W where
  car := K.car.trans L.car
  res := K.res.trans L.res
  delta_transport t k :=
    (congrArg L.res.fwd (K.delta_transport t k)).trans (L.delta_transport _ _)
  zero_transport w := (K.zero_transport w).trans (L.zero_transport _)

/-- The transport of admissible pairs along a presentation isomorphism. -/
def PresIso.mapPair {P : DiffObs X R} {Q : DiffObs X' R'}
    (K : PresIso P Q) (u : NonZeroPair P) : NonZeroPair Q :=
  ⟨(K.car.fwd u.val.1, K.car.fwd u.val.2),
   fun hh => u.property ((zeroRel_transport K _ _).mpr hh)⟩

/-- Identity law on pairs. -/
theorem mapPair_refl (P : DiffObs X R) (u : NonZeroPair P) :
    (PresIso.refl P).mapPair u = u :=
  Subtype.ext rfl

/-- Composition law on pairs. -/
theorem mapPair_trans {P : DiffObs X R} {Q : DiffObs X' R'} {W : DiffObs X'' R''}
    (K : PresIso P Q) (L : PresIso Q W) (u : NonZeroPair P) :
    (K.trans L).mapPair u = L.mapPair (K.mapPair u) :=
  Subtype.ext rfl

/-- Reverse after forward returns the pair. -/
theorem mapPair_symm_left {P : DiffObs X R} {Q : DiffObs X' R'}
    (K : PresIso P Q) (u : NonZeroPair P) :
    K.symm.mapPair (K.mapPair u) = u :=
  Subtype.ext (by
    show (K.car.bwd (K.car.fwd u.val.1), K.car.bwd (K.car.fwd u.val.2)) = u.val
    rw [K.car.bwd_fwd, K.car.bwd_fwd])

/-- Forward after reverse returns the pair. -/
theorem mapPair_symm_right {P : DiffObs X R} {Q : DiffObs X' R'}
    (K : PresIso P Q) (v : NonZeroPair Q) :
    K.mapPair (K.symm.mapPair v) = v :=
  Subtype.ext (by
    show (K.car.fwd (K.car.bwd v.val.1), K.car.fwd (K.car.bwd v.val.2)) = v.val
    rw [K.car.fwd_bwd, K.car.fwd_bwd])

/-- A declared flat family: one carrier, observers indexed by `Obj`, declared arrows with
source and target observers. No closure under composition or inverses is assumed. -/
structure Family (X R : Type) where
  Obj : Type
  obs : Obj → DiffObs X R
  Arr : Type
  src : Arr → Obj
  tgt : Arr → Obj
  iso : (e : Arr) → PresIso (obs (src e)) (obs (tgt e))

/-- A section of the admissible-pair bundle over a flat family. -/
def Sec (E : Family X R) : Type := ∀ i : E.Obj, NonZeroPair (E.obs i)

/-- A section is natural when every declared arrow carries its value at the source to its
value at the target. Stated one way round only. -/
def IsNatural (E : Family X R) (σ : Sec E) : Prop :=
  ∀ e : E.Arr, (E.iso e).mapPair (σ (E.src e)) = σ (E.tgt e)

/-- A heterogeneous family: carrier and readout type vary with the object, arrows are
`Hom a b`. Declared here for later modules; nothing about it is stated in this module. -/
structure HFamily where
  Obj : Type
  car : Obj → Type
  res : Obj → Type
  obs : (i : Obj) → DiffObs (car i) (res i)
  Hom : Obj → Obj → Type
  iso : (i j : Obj) → Hom i j → PresIso (obs i) (obs j)

/-- Sections over a heterogeneous family. -/
def HSec (E : HFamily) : Type := ∀ i : E.Obj, NonZeroPair (E.obs i)

/-- Naturality over a heterogeneous family. -/
def HIsNatural (E : HFamily) (σ : HSec E) : Prop :=
  ∀ (i j : E.Obj) (hh : E.Hom i j), (E.iso i j hh).mapPair (σ i) = σ j

/-! ## 2. Words and the closure of a declared family -/

/-- Words from `a` to `b` in the declared arrows, each taken forwards or backwards. -/
inductive Path (E : Family X R) : E.Obj → E.Obj → Type where
  | nil (i : E.Obj) : Path E i i
  | cons (e : E.Arr) {m : E.Obj} (u : Path E (E.tgt e) m) : Path E (E.src e) m
  | consInv (e : E.Arr) {m : E.Obj} (u : Path E (E.src e) m) : Path E (E.tgt e) m

section Words

variable {E : Family X R}

/-- Concatenation of words. -/
def Path.comp : {i j m : E.Obj} → Path E i j → Path E j m → Path E i m
  | _, _, _, .nil _, v => v
  | _, _, _, .cons e u, v => .cons e (u.comp v)
  | _, _, _, .consInv e u, v => .consInv e (u.comp v)

/-- The one-step word on a declared arrow, forwards. -/
def Path.one (e : E.Arr) : Path E (E.src e) (E.tgt e) := .cons e (.nil _)

/-- The one-step word on a declared arrow, backwards. -/
def Path.oneInv (e : E.Arr) : Path E (E.tgt e) (E.src e) := .consInv e (.nil _)

/-- Reversal of a word: the steps in the opposite order, each flipped. -/
def Path.inv : {i j : E.Obj} → Path E i j → Path E j i
  | _, _, .nil i => .nil i
  | _, _, .cons e u => u.inv.comp (Path.oneInv e)
  | _, _, .consInv e u => u.inv.comp (Path.one e)

end Words

/-- Interpretation of a word by `refl`, `symm` and `trans` only. -/
def pathIso (E : Family X R) :
    {i j : E.Obj} → Path E i j → PresIso (E.obs i) (E.obs j)
  | _, _, .nil i => PresIso.refl (E.obs i)
  | _, _, .cons e u => (E.iso e).trans (pathIso E u)
  | _, _, .consInv e u => (E.iso e).symm.trans (pathIso E u)

/-- The closure: same objects and observers, every word is an arrow. -/
def closure (E : Family X R) : Family X R where
  Obj := E.Obj
  obs := E.obs
  Arr := (i : E.Obj) × (j : E.Obj) × Path E i j
  src t := t.1
  tgt t := t.2.1
  iso t := pathIso E t.2.2

/-- Definitional helper: closing changes arrows and not objects, so the section types are
equal by unfolding. Not carried as a result. -/
theorem sec_closure_eq (E : Family X R) : Sec (closure E) = Sec E := rfl

/-- The arrow of the closure given by a declared arrow. -/
def declared {E : Family X R} (e : E.Arr) : (closure E).Arr :=
  ⟨E.src e, E.tgt e, Path.one e⟩

/-- The arrow of the closure given by the formal inverse of a declared arrow. -/
def closureInv {E : Family X R} (e : E.Arr) : (closure E).Arr :=
  ⟨E.tgt e, E.src e, Path.oneInv e⟩

/-- The arrow of the closure given by two composable words. -/
def closureComp {E : Family X R} {i j m : E.Obj} (u : Path E i j) (v : Path E j m) :
    (closure E).Arr :=
  ⟨i, m, u.comp v⟩

/-- The empty word acts as the identity on pairs. -/
theorem mapPair_nil (E : Family X R) (i : E.Obj) (t : NonZeroPair (E.obs i)) :
    (pathIso E (Path.nil i)).mapPair t = t :=
  mapPair_refl (E.obs i) t

/-- A word followed by a word acts as the composite on pairs. -/
theorem mapPair_comp (E : Family X R) :
    ∀ {i j m : E.Obj} (u : Path E i j) (v : Path E j m) (t : NonZeroPair (E.obs i)),
      (pathIso E (u.comp v)).mapPair t = (pathIso E v).mapPair ((pathIso E u).mapPair t)
  | _, _, _, .nil _, v, t => by
      rw [mapPair_nil E _ t]
      rfl
  | _, _, _, .cons e u, v, t => by
      show ((E.iso e).trans (pathIso E (u.comp v))).mapPair t
        = (pathIso E v).mapPair (((E.iso e).trans (pathIso E u)).mapPair t)
      rw [mapPair_trans, mapPair_trans, mapPair_comp E u v]
  | _, _, _, .consInv e u, v, t => by
      show ((E.iso e).symm.trans (pathIso E (u.comp v))).mapPair t
        = (pathIso E v).mapPair (((E.iso e).symm.trans (pathIso E u)).mapPair t)
      rw [mapPair_trans, mapPair_trans, mapPair_comp E u v]

/-- The forward one-step word acts as the declared arrow. -/
theorem mapPair_one (E : Family X R) (e : E.Arr) (t : NonZeroPair (E.obs (E.src e))) :
    (pathIso E (Path.one e)).mapPair t = (E.iso e).mapPair t := by
  show ((E.iso e).trans (pathIso E (Path.nil _))).mapPair t = _
  rw [mapPair_trans, mapPair_nil]

/-- The backward one-step word acts as the reverse of the declared arrow. -/
theorem mapPair_oneInv (E : Family X R) (e : E.Arr) (k : NonZeroPair (E.obs (E.tgt e))) :
    (pathIso E (Path.oneInv e)).mapPair k = (E.iso e).symm.mapPair k := by
  show ((E.iso e).symm.trans (pathIso E (Path.nil _))).mapPair k = _
  rw [mapPair_trans, mapPair_nil]

/-- A word followed by its reversal returns the pair. -/
theorem mapPair_inv (E : Family X R) :
    ∀ {i j : E.Obj} (u : Path E i j) (t : NonZeroPair (E.obs i)),
      (pathIso E u.inv).mapPair ((pathIso E u).mapPair t) = t
  | _, _, .nil i, t => by
      rw [mapPair_nil E i t]
      exact mapPair_nil E i t
  | _, _, .cons e u, t => by
      show (pathIso E (u.inv.comp (Path.oneInv e))).mapPair
        (((E.iso e).trans (pathIso E u)).mapPair t) = t
      rw [mapPair_comp, mapPair_trans, mapPair_inv E u, mapPair_oneInv,
        mapPair_symm_left]
  | _, _, .consInv e u, t => by
      show (pathIso E (u.inv.comp (Path.one e))).mapPair
        (((E.iso e).symm.trans (pathIso E u)).mapPair t) = t
      rw [mapPair_comp, mapPair_trans, mapPair_inv E u, mapPair_one,
        mapPair_symm_right]

/-- The closure arrow of a formal inverse acts as the reverse of the declared arrow. -/
theorem mapPair_closureInv (E : Family X R) (e : E.Arr)
    (k : NonZeroPair (E.obs (E.tgt e))) :
    ((closure E).iso (closureInv e)).mapPair k = (E.iso e).symm.mapPair k :=
  mapPair_oneInv E e k

/-- The closure arrow of two composable words acts as one word then the other. -/
theorem mapPair_closureComp (E : Family X R) {i j m : E.Obj} (u : Path E i j)
    (v : Path E j m) (t : NonZeroPair (E.obs i)) :
    ((closure E).iso (closureComp u v)).mapPair t
      = (pathIso E v).mapPair ((pathIso E u).mapPair t) :=
  mapPair_comp E u v t

/-- Concatenation of words is associative. -/
theorem comp_assoc {E : Family X R} :
    ∀ {i j m n : E.Obj} (u : Path E i j) (v : Path E j m) (w : Path E m n),
      (u.comp v).comp w = u.comp (v.comp w)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons e u, v, w => congrArg (Path.cons e) (comp_assoc u v w)
  | _, _, _, _, .consInv e u, v, w => congrArg (Path.consInv e) (comp_assoc u v w)

/-- The empty word is a left unit for concatenation, by unfolding. Helper, not a result. -/
theorem nil_comp {E : Family X R} {i j : E.Obj} (u : Path E i j) :
    (Path.nil i).comp u = u := rfl

/-- The empty word is a right unit for concatenation. -/
theorem comp_nil {E : Family X R} :
    ∀ {i j : E.Obj} (u : Path E i j), u.comp (Path.nil j) = u
  | _, _, .nil _ => rfl
  | _, _, .cons e u => congrArg (Path.cons e) (comp_nil u)
  | _, _, .consInv e u => congrArg (Path.consInv e) (comp_nil u)

/-! ### Naturality and the closure -/

/-- Naturality along a declared arrow gives naturality backwards along it. -/
theorem natural_symm (E : Family X R) (σ : Sec E) (hσ : IsNatural E σ) (e : E.Arr) :
    (E.iso e).symm.mapPair (σ (E.tgt e)) = σ (E.src e) := by
  rw [← hσ e, mapPair_symm_left]

/-- Naturality along every word, from naturality along the declared arrows. -/
theorem natural_on_path (E : Family X R) (σ : Sec E) (hσ : IsNatural E σ) :
    ∀ {i j : E.Obj} (u : Path E i j), (pathIso E u).mapPair (σ i) = σ j
  | _, _, .nil i => mapPair_nil E i (σ i)
  | _, _, .cons e u => by
      show ((E.iso e).trans (pathIso E u)).mapPair (σ (E.src e)) = _
      rw [mapPair_trans, hσ e]
      exact natural_on_path E σ hσ u
  | _, _, .consInv e u => by
      show ((E.iso e).symm.trans (pathIso E u)).mapPair (σ (E.tgt e)) = _
      rw [mapPair_trans, natural_symm E σ hσ e]
      exact natural_on_path E σ hσ u

/-- A section is natural for the closure exactly when it is natural for the declared
family. -/
theorem natural_iff_natural_closure (E : Family X R) (σ : Sec E) :
    IsNatural E σ ↔ IsNatural (closure E) σ :=
  ⟨fun hσ t => natural_on_path E σ hσ t.2.2,
   fun hσ e => (mapPair_one E e (σ (E.src e))).symm.trans (hσ (declared e))⟩

/-- A natural section exists for a declared family exactly when it exists for its closure. -/
theorem has_natural_section_iff (E : Family X R) :
    (∃ σ : Sec E, IsNatural E σ) ↔ (∃ σ : Sec (closure E), IsNatural (closure E) σ) :=
  ⟨fun ⟨σ, hσ⟩ => ⟨σ, (natural_iff_natural_closure E σ).mp hσ⟩,
   fun ⟨σ, hσ⟩ => ⟨σ, (natural_iff_natural_closure E σ).mpr hσ⟩⟩

/-- Closing twice imposes no further naturality obligation on a section. -/
theorem natural_closure_closure (E : Family X R) (σ : Sec E) :
    IsNatural (closure E) σ ↔ IsNatural (closure (closure E)) σ :=
  natural_iff_natural_closure (closure E) σ

/-! ## 3. Fixtures: `Bool`, negation and identity, before and after closing -/

/-- Readout `xor`, zero predicate `v = false`. -/
def boolEqObs : DiffObs Bool Bool where
  delta t k := xor t k
  Zero v := v = false
  zero_refl := by decide
  zero_symm := by decide
  zero_trans := by decide

/-- Negation of the carrier, readout unchanged. -/
def negIso : PresIso boolEqObs boolEqObs where
  car := ⟨not, not, by decide, by decide⟩
  res := Bij.rfl' Bool
  delta_transport := by decide
  zero_transport _ := Iff.rfl

/-- One object, one declared arrow: negation. -/
def negFam : Family Bool Bool := ⟨Unit, fun _ => boolEqObs, Unit, fun _ => (), fun _ => (),
  fun _ => negIso⟩

/-- One object, one declared arrow: the identity. -/
def idFam : Family Bool Bool := ⟨Unit, fun _ => boolEqObs, Unit, fun _ => (), fun _ => (),
  fun _ => PresIso.refl boolEqObs⟩

/-- An admissible pair of `boolEqObs`. -/
def boolPair : NonZeroPair boolEqObs :=
  ⟨(false, true), fun hh => Bool.noConfusion (hh : (true : Bool) = false)⟩

/-- Negation moves every admissible pair. -/
theorem negIso_moves (u : NonZeroPair boolEqObs) : negIso.mapPair u ≠ u := by
  intro hh
  have h1 : (!u.val.1) = u.val.1 := congrArg Prod.fst (congrArg Subtype.val hh)
  revert h1
  generalize u.val.1 = j
  revert j
  decide

/-- Before closing: no natural section for the negation family. -/
theorem negFam_no_natural : ¬ ∃ σ : Sec negFam, IsNatural negFam σ :=
  fun ⟨σ, hσ⟩ => negIso_moves (σ ()) (hσ ())

/-- After closing: still none. -/
theorem negFam_closure_no_natural : ¬ ∃ σ : Sec (closure negFam), IsNatural (closure negFam) σ :=
  fun hh => negFam_no_natural ((has_natural_section_iff negFam).mpr hh)

/-- A section failing naturality forwards also fails it backwards along the same arrow,
so the hypothesis of `natural_symm` is needed. -/
theorem negFam_const_not_natural_backwards :
    (negIso.symm.mapPair boolPair ≠ boolPair) ∧ ¬ IsNatural negFam (fun _ => boolPair) :=
  ⟨negIso_moves boolPair, fun hh => negIso_moves boolPair (hh ())⟩

/-- Before closing: the identity family has a natural section. -/
theorem idFam_has_natural : ∃ σ : Sec idFam, IsNatural idFam σ :=
  ⟨fun _ => boolPair, fun _ => mapPair_refl boolEqObs boolPair⟩

/-- After closing: it has one, namely the same section, natural along every word. -/
theorem idFam_closure_has_natural : ∃ σ : Sec (closure idFam), IsNatural (closure idFam) σ :=
  (has_natural_section_iff idFam).mp idFam_has_natural

/-- The one-step forward word on the negation family. -/
def negWord : Path negFam () () := Path.one ()

/-- A word on the negation family followed by its reversal returns the pair, while the
forward step alone moves it. -/
theorem negFam_word_returns :
    (pathIso negFam negWord).mapPair boolPair ≠ boolPair ∧
    (pathIso negFam negWord.inv).mapPair ((pathIso negFam negWord).mapPair boolPair)
      = boolPair :=
  ⟨fun hh => negIso_moves boolPair ((mapPair_one negFam () boolPair).symm.trans hh),
   mapPair_inv negFam negWord boolPair⟩

end WitnessedDifference.FamilyClosureNaturality
