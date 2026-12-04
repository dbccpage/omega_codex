/-
  PCC packet — Setting C: returning projection obstruction.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  The witness type `RPWitness` below is the estate's CRITICAL CONTEXT WITNESS
  (Primitive Axiomatics v2.6 §1.8, owned as ENC-0209; imported by PO-000 §4.6
  as the lift trigger). "Returning projection-obstruction witness" /
  `RPWitness` is this run's packet-local alias for the same tuple shape
  (x, y, c) with p x = p y and p (c • x) ≠ p (c • y) — a citation, not a
  rebrand. Witness fork declaration: this packet works with STATE-LEVEL
  witnesses (WD fork W1), not presentation-level witnesses (W2).

  C1  `descends_iff_no_witness` — exact descent ⟺ no witness (surjective p).
  C2  `witness_no_reduced`      — a witness defeats EVERY memoryless reduced
                                  family; also `invariant_no_witness`.
  C3  `coreProj_*`              — quotient by Core_C(ker p): refines p,
                                  descends canonically, kernel exactly the
                                  core — the coarsest exact refinement.
  C4  `refinement_ker_sub_core`,
      `invariant_refinement_factors` — every invariant refinement of p factors
                                  uniquely through the core quotient.
  C5  (fence, no code)          — the witness stays native and proof-relevant.
      No norm, no cochain, no d₁d₀ = 0, no H¹ class, no authority token is
      derived here; any such move needs a separately declared adapter
      (Cat_Res morphism contract with loss ledger) outside this packet.
      A witness is a trigger for consideration, not authority to lift
      (lift trigger ≠ lift license, GTOC-3).

  AuthorityEffect: None.
-/
import «004_pcc_adequacy»

namespace PCC

universe u v w y z

variable {C : Type u} {X : Type v} {Y : Type y}

/-- **Native returning projection-obstruction witness** (estate name:
critical context witness, ENC-0209): a merged pair that some admitted
context later separates. Proof-relevant structure, deliberately NOT a
real-valued norm, cochain, coboundary, H¹ class, or authority token. -/
structure RPWitness (M : MAction C X) (p : X → Y) where
  x : X
  y : X
  c : C
  base_eq : p x = p y
  ret_ne : p (M.act c x) ≠ p (M.act c y)

/-- **C2.** If a witness exists, NO memoryless reduced family `T` makes the
projection square commute exactly: the witness defeats every candidate. -/
theorem witness_no_reduced (M : MAction C X) {p : X → Y}
    (w : RPWitness M p) (T : C → Y → Y) :
    ¬ (∀ c x, T c (p x) = p (M.act c x)) := by
  intro hT
  apply w.ret_ne
  rw [← hT w.c w.x, ← hT w.c w.y, w.base_eq]

/-- A `C`-invariant kernel admits no witness (used by F6/CE dossiers). -/
theorem invariant_no_witness (M : MAction C X) {p : X → Y}
    (hinv : Invariant M (kerF p)) (w : RPWitness M p) : False :=
  w.ret_ne (hinv w.c w.x w.y w.base_eq)

/-- **C1.** For surjective `p`: the action descends through `p` iff no
returning witness exists. The ⟸ direction is classical (builds the reduced
family from the invariant kernel). -/
theorem descends_iff_no_witness (M : MAction C X) {p : X → Y}
    (hp : Surj p) :
    Descends M p ↔ (RPWitness M p → False) := by
  constructor
  · intro hd w
    match hd with
    | ⟨T, hT⟩ => exact witness_no_reduced M w T hT
  · intro hnw
    apply invariant_descends M hp
    intro c x y hxy
    apply Classical.byContradiction
    intro hne
    exact hnw ⟨x, y, c, hxy, hne⟩

/-! ## C3/C4 — the core quotient of a candidate projection -/

/-- The coarsest exact refinement of `p`: quotient `X` by `Core_C(ker p)`. -/
abbrev CoreQ (M : MAction C X) (p : X → Y) : Type v :=
  CQ M (kerF p) (kerF_equivalence p)

/-- Class map of the core quotient. -/
abbrev coreProj (M : MAction C X) (p : X → Y) (x : X) : CoreQ M p :=
  cmk M (kerF p) (kerF_equivalence p) x

theorem coreProj_surjective (M : MAction C X) (p : X → Y)
    (q : CoreQ M p) : ∃ x, coreProj M p x = q :=
  Quotient.exists_rep q

/-- **C3 (refines `p`).** `p` factors through the core quotient, so
`coreProj` only refines — it never merges anything `p` separates. -/
theorem coreProj_refines (M : MAction C X) (p : X → Y) :
    ∃ h : CoreQ M p → Y, ∀ x, h (coreProj M p x) = p x :=
  ⟨Quotient.lift p (fun x y hxy => core_sub M (kerF p) x y hxy),
   fun _ => rfl⟩

/-- **C3 (exact descent, canonically).** The action descends through the core
quotient with the canonical induced action — no choice principle needed. -/
theorem coreProj_descends (M : MAction C X) (p : X → Y) :
    Descends M (coreProj M p) :=
  ⟨(qMAction M (kerF p) (kerF_equivalence p)).act, fun _ _ => rfl⟩

/-- **C3 (kernel).** The kernel of the core quotient is exactly
`Core_C(ker p)`. -/
theorem coreProj_ker (M : MAction C X) (p : X → Y) (x y : X) :
    coreProj M p x = coreProj M p y ↔ core M (kerF p) x y :=
  cmk_eq_iff M (kerF p) (kerF_equivalence p) x y

/-- **C3/C4 (coarsest).** Any invariant refinement of `p` has kernel inside
`Core_C(ker p)` — verbatim A4. This is the sense in which the core quotient
is the COARSEST refinement of `p` with exact descent. -/
theorem refinement_ker_sub_core {Z : Type z} (M : MAction C X) (p : X → Y)
    {q : X → Z} (hinv : Invariant M (kerF q)) (hsub : Sub (kerF q) (kerF p)) :
    Sub (kerF q) (core M (kerF p)) :=
  sub_core_of_invariant M hinv hsub

/-- **C4.** Every surjective invariant refinement `q` of `p` factors uniquely
through the core quotient: there is a unique `h : Z → CoreQ` with
`h ∘ q = coreProj`. -/
theorem invariant_refinement_factors {Z : Type z} (M : MAction C X)
    (p : X → Y) {q : X → Z} (hq : Surj q)
    (hinv : Invariant M (kerF q)) (hsub : Sub (kerF q) (kerF p)) :
    ∃ h : Z → CoreQ M p,
      (∀ x, h (q x) = coreProj M p x) ∧
      (∀ h' : Z → CoreQ M p,
        (∀ x, h' (q x) = coreProj M p x) → ∀ z, h' z = h z) := by
  have hker : Sub (kerF q) (core M (kerF p)) :=
    refinement_ker_sub_core M p hinv hsub
  refine ⟨fun z => coreProj M p (Classical.choose (hq z)), fun x => ?_,
    fun h' hh' z => ?_⟩
  · exact Quotient.sound (hker _ _ (Classical.choose_spec (hq (q x))))
  · have hz : q (Classical.choose (hq z)) = z := Classical.choose_spec (hq z)
    calc h' z = h' (q (Classical.choose (hq z))) := by rw [hz]
      _ = coreProj M p (Classical.choose (hq z)) := hh' _

end PCC
