/- RETIRED (PR #1285 remediation): superseded by Engine.lean / MetaSynthesis.lean. collision_blocks_uf = MetaSynthesis.collision_no_unique_inverse; fibre-type Residual/pack/unpack have no Engine equivalent and are preserved here verbatim. Orientation note: Edge A B has F : B -> A (forget), U : A -> B (lift); notOnto is the flipped-orientation example. See MIGRATION_LEDGER.md. Retained compiled until Jeremy deletes this file. -/

/- Typed F/U: U is supplied, not inferred. No Monster selection is assumed. -/
namespace AlephMonster.RoundTrip

structure Edge (A B : Type) where
  F : B → A
  U : A → B

def FU {A B : Type} (e : Edge A B) : Prop :=
  ∀ a, e.F (e.U a) = a

def UF {A B : Type} (e : Edge A B) : Prop :=
  ∀ b, e.U (e.F b) = b

def compose {A B C : Type} (e : Edge A B) (d : Edge B C) : Edge A C :=
  ⟨fun c => e.F (d.F c), fun a => d.U (e.U a)⟩

theorem fu_compose {A B C : Type} (e : Edge A B) (d : Edge B C)
    (he : FU e) (hd : FU d) : FU (compose e d) := by
  intro a
  change e.F (d.F (d.U (e.U a))) = a
  rw [hd (e.U a), he a]

theorem uf_compose {A B C : Type} (e : Edge A B) (d : Edge B C)
    (he : UF e) (hd : UF d) : UF (compose e d) := by
  intro c
  change d.U (e.U (e.F (d.F c))) = c
  rw [he (d.F c), hd c]

/-- A later section cannot hide an earlier failure of upper recovery. -/
theorem uf_compose_iff {A B C : Type} (e : Edge A B) (d : Edge B C)
    (hd : FU d) : UF (compose e d) ↔ UF e ∧ UF d := by
  constructor
  · intro h
    have he : UF e := by
      intro b
      have hh := congrArg d.F (h (d.U b))
      change d.F (d.U (e.U (e.F (d.F (d.U b))))) = d.F (d.U b) at hh
      rw [hd b, hd (e.U (e.F b))] at hh
      exact hh
    refine ⟨he, ?_⟩
    intro c
    have hc := h c
    change d.U (e.U (e.F (d.F c))) = c at hc
    rw [he (d.F c)] at hc
    exact hc
  · intro h
    exact uf_compose e d h.1 h.2

theorem uf_iff_injective {A B : Type} (e : Edge A B) (h : FU e) :
    UF e ↔ Function.Injective e.F := by
  constructor
  · intro hu b c hbc
    calc
      b = e.U (e.F b) := (hu b).symm
      _ = e.U (e.F c) := congrArg e.U hbc
      _ = c := hu c
  · intro hi b
    exact hi (h (e.F b))

def FiberConstant {A B Q : Type} (F : B → A) (D : B → Q) : Prop :=
  ∀ b c, F b = F c → D b = D c

def Factors {A B Q : Type} (F : B → A) (D : B → Q) : Prop :=
  ∃ read : A → Q, ∀ b, read (F b) = D b

theorem factors_iff_fiberConstant {A B Q : Type} (e : Edge A B)
    (h : FU e) (D : B → Q) : Factors e.F D ↔ FiberConstant e.F D := by
  constructor
  · rintro ⟨read, hr⟩ b c hbc
    calc
      D b = read (e.F b) := (hr b).symm
      _ = read (e.F c) := congrArg read hbc
      _ = D c := hr c
  · intro hc
    exact ⟨fun a => D (e.U a), fun b => hc _ _ (h (e.F b))⟩

theorem collision_blocks_factors {A B Q : Type} (F : B → A) (D : B → Q)
    (b c : B) (hf : F b = F c) (hn : D b ≠ D c) : ¬ Factors F D := by
  rintro ⟨read, hr⟩
  apply hn
  calc
    D b = read (F b) := (hr b).symm
    _ = read (F c) := congrArg read hf
    _ = D c := hr c

theorem collision_blocks_uf {A B : Type} (F : B → A) (b c : B)
    (hf : F b = F c) (hn : b ≠ c) :
    ¬ ∃ U : A → B, ∀ x, U (F x) = x := by
  rintro ⟨U, hu⟩
  apply hn
  calc
    b = U (F b) := (hu b).symm
    _ = U (F c) := congrArg U hf
    _ = c := hu c

def HasLift {A B : Type} (F : B → A) (a : A) : Prop :=
  ∃ b, F b = a

def UniqueLift {A B : Type} (F : B → A) (a : A) : Prop :=
  ∃ b, F b = a ∧ ∀ c, F c = a → c = b

theorem uniqueLift_of_inverse {A B : Type} (e : Edge A B)
    (hf : FU e) (hu : UF e) (a : A) : UniqueLift e.F a := by
  refine ⟨e.U a, hf a, ?_⟩
  intro c hc
  calc
    c = e.U (e.F c) := (hu c).symm
    _ = e.U a := congrArg e.U hc

/-- Complete fibre witness: exact repair, not compression. -/
def Residual {A B : Type} (F : B → A) :=
  Sigma fun a : A => {b : B // F b = a}

def pack {A B : Type} (F : B → A) (b : B) : Residual F :=
  ⟨F b, ⟨b, rfl⟩⟩

def unpack {A B : Type} {F : B → A} (p : Residual F) : B :=
  p.2.val

theorem unpack_pack {A B : Type} (F : B → A) (b : B) :
    unpack (pack F b) = b := rfl

theorem pack_unpack {A B : Type} (F : B → A) (p : Residual F) :
    pack F (unpack p) = p := by
  rcases p with ⟨a, b, h⟩
  cases h
  rfl

def notOnto : Edge Bool Unit := ⟨fun _ => false, fun _ => ()⟩

theorem notOnto_uf : UF notOnto := by
  intro b
  cases b
  rfl

theorem notOnto_not_fu : ¬ FU notOnto := by
  intro h
  have hh := h true
  change false = true at hh
  exact Bool.false_ne_true hh

#print axioms fu_compose
#print axioms uf_compose
#print axioms uf_compose_iff
#print axioms uf_iff_injective
#print axioms factors_iff_fiberConstant
#print axioms collision_blocks_factors
#print axioms collision_blocks_uf
#print axioms uniqueLift_of_inverse
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms notOnto_uf
#print axioms notOnto_not_fu

end AlephMonster.RoundTrip
