/- OWE-350 bounded advance: the identification price trichotomy.
   Lean core only. No Mathlib, sorry, admit, axiom, native_decide, Float.
   AuthorityEffect: None. Does NOT discharge OWE-350: whether R7 syntax/checker
   yield such an identification remains open (see derivation.md). -/

namespace Owe350

/-- Explicit two-sided bijection (the witnessed carrier of identity data). -/
structure Bij (α β : Type) where
  fwd : α → β
  bwd : β → α
  left : ∀ a, bwd (fwd a) = a
  right : ∀ b, fwd (bwd b) = b

def Bij.refl (α : Type) : Bij α α where
  fwd := id; bwd := id; left := fun _ => rfl; right := fun _ => rfl

def Bij.comp {α β γ : Type} (g : Bij β γ) (f : Bij α β) : Bij α γ where
  fwd := g.fwd ∘ f.fwd
  bwd := f.bwd ∘ g.bwd
  left := by intro a; simp [Function.comp, g.left, f.left]
  right := by intro c; simp [Function.comp, f.right, g.right]

def Bij.inv {α β : Type} (f : Bij α β) : Bij β α where
  fwd := f.bwd; bwd := f.fwd; left := f.right; right := f.left

/-- Observer presentation on fixed sorts: binary difference, zero predicate,
    and the zero-relation laws carried by the Agda owner record. -/
structure Obs (X R : Type) where
  diff : X → X → R
  zero : R → Prop
  zero_refl : ∀ x, zero (diff x x)
  zero_symm : ∀ x y, zero (diff x y) → zero (diff y x)
  zero_trans : ∀ x y z, zero (diff x y) → zero (diff y z) → zero (diff x z)

/-- Bundled presentation: sorts vary. -/
structure Pres where
  X : Type
  R : Type
  obs : Obs X R

/-- Explicit presentation isomorphism: both maps, both preservation laws. -/
structure PresIso (P Q : Pres) where
  car : Bij P.X Q.X
  res : Bij P.R Q.R
  diff_pres : ∀ x y, res.fwd (P.obs.diff x y) = Q.obs.diff (car.fwd x) (car.fwd y)
  zero_pres : ∀ r, P.obs.zero r ↔ Q.obs.zero (res.fwd r)

def PresIso.refl (P : Pres) : PresIso P P where
  car := Bij.refl P.X; res := Bij.refl P.R
  diff_pres := fun _ _ => rfl
  zero_pres := fun _ => Iff.rfl

def PresIso.comp {P Q S : Pres} (K : PresIso Q S) (J : PresIso P Q) : PresIso P S where
  car := Bij.comp K.car J.car
  res := Bij.comp K.res J.res
  diff_pres := by
    intro x y
    show K.res.fwd (J.res.fwd (P.obs.diff x y))
        = S.obs.diff (K.car.fwd (J.car.fwd x)) (K.car.fwd (J.car.fwd y))
    rw [J.diff_pres, K.diff_pres]
  zero_pres := fun r => (J.zero_pres r).trans (K.zero_pres _)

def PresIso.inv {P Q : Pres} (K : PresIso P Q) : PresIso Q P where
  car := Bij.inv K.car
  res := Bij.inv K.res
  diff_pres := by
    intro x y
    have h := K.diff_pres (K.car.bwd x) (K.car.bwd y)
    rw [K.car.right, K.car.right] at h
    show K.res.bwd (Q.obs.diff x y) = P.obs.diff (K.car.bwd x) (K.car.bwd y)
    rw [← h, K.res.left]
  zero_pres := by
    intro r
    constructor
    · intro hr
      have := (K.zero_pres (K.res.bwd r)).mpr (by rw [K.res.right]; exact hr)
      exact this
    · intro hr
      have h2 := (K.zero_pres (K.res.bwd r)).mp hr
      rwa [K.res.right] at h2

/-- Groupoid laws, stated pointwise on forward actions (no funext needed). -/
theorem comp_id_car {P Q : Pres} (K : PresIso P Q) (x : P.X) :
    (PresIso.comp K (PresIso.refl P)).car.fwd x = K.car.fwd x := rfl

theorem id_comp_car {P Q : Pres} (K : PresIso P Q) (x : P.X) :
    (PresIso.comp (PresIso.refl Q) K).car.fwd x = K.car.fwd x := rfl

theorem comp_assoc_car {P Q S T : Pres} (L : PresIso S T) (K : PresIso Q S)
    (J : PresIso P Q) (x : P.X) :
    (PresIso.comp (PresIso.comp L K) J).car.fwd x
      = (PresIso.comp L (PresIso.comp K J)).car.fwd x := rfl

theorem comp_inv_car {P Q : Pres} (K : PresIso P Q) (x : P.X) :
    (PresIso.comp (PresIso.inv K) K).car.fwd x = x := K.car.left x

theorem inv_comp_car {P Q : Pres} (K : PresIso P Q) (y : Q.X) :
    (PresIso.comp K (PresIso.inv K)).car.fwd y = y := K.car.right y

/-! ## The XOR presentation and its two loops -/

def xorObs : Obs Bool Bool where
  diff := fun x y => xor x y
  zero := fun r => r = false
  zero_refl := by intro x; cases x <;> rfl
  zero_symm := by intro x y h; cases x <;> cases y <;> simp_all
  zero_trans := by intro x y z h₁ h₂; cases x <;> cases y <;> cases z <;> simp_all

def xorPres : Pres where X := Bool; R := Bool; obs := xorObs

def negBij : Bij Bool Bool where
  fwd := fun b => !b; bwd := fun b => !b
  left := by intro b; cases b <;> rfl
  right := by intro b; cases b <;> rfl

/-- The carrier-negating XOR loop; readout map is identity. -/
def xorFlip : PresIso xorPres xorPres where
  car := negBij
  res := Bij.refl Bool
  diff_pres := by intro x y; cases x <;> cases y <;> rfl
  zero_pres := fun _ => Iff.rfl

theorem xor_loops_distinct : PresIso.refl xorPres ≠ xorFlip := by
  intro h
  have := congrArg (fun K : PresIso xorPres xorPres => K.car.fwd false) h
  simp only [PresIso.refl, xorFlip, negBij, Bij.refl] at this
  cases this

/-- Pointwise classification: every XOR automorphism acts as identity or as
    negation on the carrier, and as identity on the readout. -/
theorem xor_aut_classify (K : PresIso xorPres xorPres) :
    (∀ x, K.car.fwd x = x) ∨ (∀ x, K.car.fwd x = !x) := by
  have hres : ∀ r, K.res.fwd r = r := by
    intro r
    have hz := K.zero_pres r
    cases r with
    | false =>
      have : xorPres.obs.zero (K.res.fwd false) := hz.mp rfl
      exact this
    | true =>
      cases h : K.res.fwd true with
      | true => rfl
      | false =>
        have h0 : K.res.fwd false = false := by
          have hz0 := K.zero_pres false
          exact hz0.mp rfl
        have hinj : K.res.fwd true = K.res.fwd false := by rw [h, h0]
        have h2 := congrArg K.res.bwd hinj
        rw [K.res.left true, K.res.left false] at h2
        cases h2
  have key : ∀ x y, xor x y = xor (K.car.fwd x) (K.car.fwd y) := by
    intro x y
    have h := K.diff_pres x y
    rw [hres] at h
    exact h
  cases hf : K.car.fwd false with
  | false =>
    left; intro x; cases x
    · exact hf
    · have h := key false true
      rw [hf] at h
      cases ht : K.car.fwd true with
      | true => rfl
      | false => rw [ht] at h; cases h
  | true =>
    right; intro x; cases x
    · exact hf
    · have h := key false true
      rw [hf] at h
      cases ht : K.car.fwd true with
      | false => rfl
      | true => rw [ht] at h; cases h

/-! ## Price trichotomy for an abstract identification family

`Id P Q` is any candidate internal identity type with a decoder to explicit
isomorphisms. Three regimes are separated exactly. -/

/-- (1) Subsingleton-valued identity cannot decode surjectively onto a
    presentation with two distinct automorphisms. -/
theorem no_surj_of_subsingleton.{u} {P : Pres} {Id : Sort u}
    (decode : Id → PresIso P P) (hsub : ∀ a b : Id, a = b)
    {J K : PresIso P P} (hJK : J ≠ K) :
    ¬ ∀ L : PresIso P P, ∃ a, decode a = L := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj J
  obtain ⟨b, hb⟩ := hsurj K
  exact hJK (by rw [← ha, ← hb, hsub a b])

/-- (1a) Prop-valued identity (Lean `Eq`, quotient equality, a verdict
    proposition) is subsingleton by proof irrelevance: never surjective
    at XOR. This is the host price, stated for every such host at once. -/
theorem no_surj_prop_valued {Id : Prop} (decode : Id → PresIso xorPres xorPres) :
    ¬ ∀ L : PresIso xorPres xorPres, ∃ a, decode a = L :=
  no_surj_of_subsingleton decode (fun a b => proof_irrel a b) xor_loops_distinct

/-- (1b) Lean's built-in equality specifically: a decoder exists
    (`isoOfEq`) but is not surjective at XOR. -/
def isoOfEq {P Q : Pres} (h : P = Q) : PresIso P Q := h ▸ PresIso.refl P

theorem isoOfEq_rfl (P : Pres) : isoOfEq (rfl : P = P) = PresIso.refl P := rfl

theorem eq_not_surj_xor :
    ¬ ∀ L : PresIso xorPres xorPres, ∃ h : xorPres = xorPres, isoOfEq h = L :=
  no_surj_prop_valued isoOfEq

/-- (2) Factorization through a subsingleton (e.g. retaining only a Boolean
    verdict / acceptance bit, up to its proof) cannot decode surjectively. -/
theorem no_surj_factor_subsingleton {P : Pres} {Id S : Type}
    (f : Id → S) (g : S → PresIso P P) (hsub : ∀ a b : S, a = b)
    {J K : PresIso P P} (hJK : J ≠ K) :
    ¬ ∀ L : PresIso P P, ∃ a, g (f a) = L := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj J
  obtain ⟨b, hb⟩ := hsurj K
  exact hJK (by rw [← ha, ← hb, hsub (f a) (f b)])

/-- (3) Conversely, a bijective decoder is exactly an explicit bijection
    `Id P Q ≃ PresIso P Q` (witnessed `Bij`), with both inverse laws.
    The witnessed carrier `Id := PresIso` itself realizes this at zero
    extra host terms; a univalent host realizes it with `Id := (P ≡ Q)`
    at the price of the host term (supplied: Cubical Agda owner). -/
def bijOfBijectiveDecode {P Q : Pres} {Id : Type}
    (decode : Id → PresIso P Q) (encode : PresIso P Q → Id)
    (hleft : ∀ a, encode (decode a) = a)
    (hright : ∀ K, decode (encode K) = K) :
    Bij Id (PresIso P Q) where
  fwd := decode; bwd := encode; left := hleft; right := hright

/-- The witnessed carrier: identity data is the explicit isomorphism.
    Both round trips are definitional; loops stay distinct. -/
def witnessedBij (P Q : Pres) : Bij (PresIso P Q) (PresIso P Q) := Bij.refl _

theorem witnessed_loops_distinct :
    (witnessedBij xorPres xorPres).fwd (PresIso.refl xorPres)
      ≠ (witnessedBij xorPres xorPres).fwd xorFlip := by
  show PresIso.refl xorPres ≠ xorFlip
  exact xor_loops_distinct

/-- Sharp boundary: surjectivity at XOR forces the identity type itself
    to carry at least the two loops distinctly — no collapse is possible
    in any host, R7 included, whatever its syntax. -/
theorem surj_forces_two_loops {Id : Type}
    (decode : Id → PresIso xorPres xorPres)
    (hsurj : ∀ L : PresIso xorPres xorPres, ∃ a, decode a = L) :
    ∃ a b : Id, a ≠ b ∧ decode a = PresIso.refl xorPres ∧ decode b = xorFlip := by
  obtain ⟨a, ha⟩ := hsurj (PresIso.refl xorPres)
  obtain ⟨b, hb⟩ := hsurj xorFlip
  refine ⟨a, b, ?_, ha, hb⟩
  intro hab
  exact xor_loops_distinct (by rw [← ha, ← hb, hab])

#print axioms xor_loops_distinct
#print axioms xor_aut_classify
#print axioms no_surj_prop_valued
#print axioms eq_not_surj_xor
#print axioms no_surj_factor_subsingleton
#print axioms bijOfBijectiveDecode
#print axioms surj_forces_two_loops
#print axioms comp_inv_car

end Owe350
