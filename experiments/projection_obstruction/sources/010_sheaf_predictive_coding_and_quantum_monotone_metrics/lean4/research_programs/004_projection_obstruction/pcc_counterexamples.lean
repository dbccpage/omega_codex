/-
  PCC packet — required counterexamples.

  Packet: PCC-20260730. Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  CE1 `const_obs_subsingleton` (+ `qo_nonempty`, `CE1Swap`) — constant
      protected profile ⇒ SUBSINGLETON behavioral quotient, for EVERY hidden
      dynamics. It is a one-POINT quotient (exactly one class) only when the
      carrier is inhabited (`Nonempty X` ⇒ `qo_nonempty`); on an empty
      carrier the quotient is empty, not a singleton. `CE1Swap` is the
      inhabited (Bool) instance, so "one point" holds there.
  CE2 `CE2Observer`                             — same finite system, constant
      vs separating profile ⇒ non-isomorphic minimal quotients (no surjection
      exists from the collapsed one onto the separating one).
  CE3 `no_witness_on_two` + `Clamp3.witness`    — a returning hidden
      distinction is impossible on ≤ 2 states and realized on 3 states:
      the 3-state clamp chain is the smallest witness carrier.
  CE4 = F6 (`FiberFlip`, bridge module) — fiber motion without projected
      relevance; PO-000's Banach counterexample cited in prose only.
  CE5 (fence): `FiberFlip` also shows a "projection residual" (motion the
      projection discards) implies neither non-exactness nor importance nor
      physical reality nor authority. Prose + ledger; AuthorityEffect: None.

  D3 sharpness (`Chain4`): on the 4-state peeling chain the refinement
  sequence first stabilizes at index EXACTLY 2 = |X| − 2:
  `¬(R₁ = R₂)` and `R₂ = R₃ = core`. Together with
  `rseq_stab_card_sub_two` (index ≤ |X| − 2 whenever |X| ≥ 2) this refutes
  sharpness of the proposed bound |X| − 1 and certifies the replacement
  bound max(|X| − 2, 0) as sharp AT THE MECHANIZED INSTANCE m = 4 (general
  m by the prose peeling-family argument, packet paper proof §D3).

  Executable cross-checks: `partitionAt` values at levels 1 and 2 are decided
  in-kernel below and mirrored by the packet's Python replay receipts.

  AuthorityEffect: None.
-/
import «004_pcc_finite_refine»
import «004_pcc_bridge»
import «004_pcc_causal_effect»

namespace PCC

universe u v w y

/-! ## CE1 — constant protected observation -/

/-- **CE1 (general).** A constant protected profile collapses the behavioral
quotient to a SUBSINGLETON — REGARDLESS of the hidden dynamics `M`. (This is
"at most one class"; it is exactly one class only for an inhabited carrier,
see `qo_nonempty`. On an empty carrier `Qo M o` is empty.) -/
theorem const_obs_subsingleton {C : Type u} {X : Type v} {O : Type w}
    (M : MAction C X) (o : X → O) (hconst : ∀ x y, o x = o y) :
    ∀ q q' : Qo M o, q = q' := by
  intro q q'
  refine Quotient.inductionOn₂ q q' (fun x y => ?_)
  exact Quotient.sound (fun _ => hconst _ _)

/-- The behavioral quotient is inhabited exactly when the carrier is: with
`Nonempty X`, `Qo M o` is nonempty. Combined with `const_obs_subsingleton`
this upgrades "subsingleton" to "exactly one class" for a constant profile on
an inhabited carrier — and pins down where the "one-point" reading is valid. -/
theorem qo_nonempty {C : Type u} {X : Type v} {O : Type w} [hX : Nonempty X]
    (M : MAction C X) (o : X → O) : Nonempty (Qo M o) :=
  ⟨qmk M o (Classical.choice hX)⟩

namespace CE1Swap

/-- Genuinely moving hidden dynamics: bit flip under `(ℕ, +)`. -/
theorem motion : (natAct Bool.not).act 1 false ≠ false := by decide

/-- Constant profile ⇒ one-point quotient, despite the motion. -/
theorem collapsed :
    ∀ q q' : Qo (natAct Bool.not) (fun _ : Bool => Unit.unit), q = q' :=
  const_obs_subsingleton _ _ (fun _ _ => rfl)

end CE1Swap

/-! ## CE2 — observer dependence on one and the same system -/

theorem no_surj_of_subsingleton {Q₁ : Type u} {Q₂ : Type v}
    (hs : ∀ a b : Q₁, a = b) {z z' : Q₂} (hzz' : z ≠ z') :
    ¬ ∃ f : Q₁ → Q₂, ∀ w : Q₂, ∃ q, f q = w := by
  intro h
  match h with
  | ⟨f, hf⟩ =>
    match hf z, hf z' with
    | ⟨qz, hqz⟩, ⟨qz', hqz'⟩ =>
      apply hzz'
      rw [← hqz, ← hqz', hs qz qz']

namespace CE2Observer

/-- The separating profile keeps two distinct behavioral classes (already at
the identity context). -/
theorem two_classes :
    qmk (natAct Bool.not) (id : Bool → Bool) false ≠
      qmk (natAct Bool.not) (id : Bool → Bool) true := by
  intro h
  have h1 := (qo_eq_iff (natAct Bool.not) (id : Bool → Bool) false true).mp h
    (natAct Bool.not).one
  rw [(natAct Bool.not).act_one, (natAct Bool.not).act_one] at h1
  exact Bool.noConfusion h1

/-- **CE2.** Same carrier, same dynamics; the constant-profile quotient
cannot even surject onto the separating-profile quotient: the two minimal
adequate representations are non-isomorphic. Minimality is observer-relative. -/
theorem not_isomorphic :
    ¬ ∃ f : Qo (natAct Bool.not) (fun _ : Bool => Unit.unit) →
          Qo (natAct Bool.not) (id : Bool → Bool),
        ∀ w, ∃ q, f q = w :=
  no_surj_of_subsingleton CE1Swap.collapsed two_classes

end CE2Observer

/-! ## CE3 — smallest returning hidden distinction -/

/-- **CE3 (impossibility half).** On a carrier where any three elements
collide (so on every 1- or 2-element carrier), no returning
projection-obstruction witness exists, for ANY action and ANY projection. -/
theorem no_witness_on_two {C : Type u} {X : Type v} {Y : Type y}
    (M : MAction C X) (p : X → Y)
    (h2 : ∀ a b c : X, a = b ∨ a = c ∨ b = c)
    (w : RPWitness M p) : False := by
  have hxy : w.x ≠ w.y := fun h => w.ret_ne (by rw [h])
  have huv : M.act w.c w.x ≠ M.act w.c w.y := fun h => w.ret_ne (by rw [h])
  cases h2 (M.act w.c w.x) w.x w.y with
  | inl hux =>
    cases h2 (M.act w.c w.y) w.x w.y with
    | inl hvx => exact huv (by rw [hux, hvx])
    | inr hv =>
      cases hv with
      | inl hvy => exact w.ret_ne (by rw [hux, hvy]; exact w.base_eq)
      | inr hxy' => exact hxy hxy'
  | inr hu =>
    cases hu with
    | inl huy =>
      cases h2 (M.act w.c w.y) w.x w.y with
      | inl hvx => exact w.ret_ne (by rw [huy, hvx]; exact w.base_eq.symm)
      | inr hv =>
        cases hv with
        | inl hvy => exact huv (by rw [huy, hvy])
        | inr hxy' => exact hxy hxy'
    | inr hxy' => exact hxy hxy'

/-- Any `Bool`-carried system has the three-collision property. -/
theorem no_witness_bool {C : Type u} {Y : Type y}
    (M : MAction C Bool) (p : Bool → Y) (w : RPWitness M p) : False :=
  no_witness_on_two M p (by decide) w

/-- **CE3 (realization half).** The 3-state clamp chain carries a witness
(`Clamp3.witness`, bridge module): 3 states are necessary AND sufficient. -/
theorem three_state_witness_exists :
    Nonempty (RPWitness (natAct Clamp3.step) Clamp3.proj) :=
  ⟨Clamp3.witness⟩

/-! ## D3 sharpness — the 4-state peeling chain -/

namespace Chain4

/-- Peeling chain on 4 states: `3 ↦ 2 ↦ 1 ↦ 0 ↦ 0`, single-letter alphabet. -/
def step : Fin 4 → Unit → Fin 4 :=
  fun i _ => ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Protected profile: "am I at the absorbing state?" -/
def obs : Fin 4 → Bool :=
  fun i => decide (i.val = 0)

/-- Seed equivalence: the kernel of the profile (two classes). -/
def R4 : Fin 4 → Fin 4 → Prop := kerF obs

instance : DecidableRel R4 :=
  fun i j => inferInstanceAs (Decidable (obs i = obs j))

def unitList : List Unit := [Unit.unit]

theorem unitList_complete : ∀ a : Unit, a ∈ unitList := by
  intro a
  cases a
  exact List.mem_cons_self ..

instance (n : Nat) : DecidableRel (Rseq step R4 n) :=
  rseqDec step R4 unitList unitList_complete n

def xs4 : List (Fin 4) := [0, 1, 2, 3]

theorem xs4_complete : ∀ x : Fin 4, x ∈ xs4 := by decide

/-- Level 1 still merges the pair (2, 3)… -/
theorem level1_merges : Rseq step R4 1 2 3 := by decide

/-- …level 2 separates it: the chain is strictly refining at step 2. -/
theorem level2_separates : ¬ Rseq step R4 2 2 3 := by decide

/-- The chain is NOT yet stable at index 1. -/
theorem not_stable_at_one : ¬ RelEq (Rseq step R4 1) (Rseq step R4 2) :=
  fun h => level2_separates ((h 2 3).mp level1_merges)

/-- The chain IS stable at index 2 (finite `decide` receipt promoted to a
full `RelEq` over the complete listing). -/
theorem stable_at_two : RelEq (Rseq step R4 2) (Rseq step R4 3) :=
  relEq_of_ball xs4 xs4_complete (by decide)

/-- Index 2 lands on the core. -/
theorem core_at_two : RelEq (Rseq step R4 2) (coreW step R4) :=
  rseq_stable_eq_coreW step R4 stable_at_two

/-- Index 1 does NOT land on the core: with `stable_at_two` and
`not_stable_at_one`, the first stabilization index of this system is
EXACTLY 2 = |X| − 2 — so the proposed bound |X| − 1 = 3 is not attained,
and the replacement bound |X| − 2 (theorem `rseq_stab_card_sub_two`) is
attained, i.e. sharp. -/
theorem not_core_at_one : ¬ RelEq (Rseq step R4 1) (coreW step R4) := by
  intro h
  have hcw : coreW step R4 2 3 := (h 2 3).mp level1_merges
  exact level2_separates (coreW_sub_rseq step R4 2 2 3 hcw)

/-- Executable partition receipts (mirrored by the Python replay). -/
example : partitionAt step R4 unitList unitList_complete xs4 0 =
    [[0], [1, 2, 3]] := by decide

example : partitionAt step R4 unitList unitList_complete xs4 1 =
    [[0], [1], [2, 3]] := by decide

example : partitionAt step R4 unitList unitList_complete xs4 2 =
    [[0], [1], [2], [3]] := by decide

end Chain4

/-- **D3 (two-state corollary).** On ANY completely-listed two-state carrier
the chain is already stable at index 0 (`R = core`): the bound |X| − 1 = 1 is
never needed there, closing the last gap in the sharpness audit. -/
theorem two_carrier_stab {X : Type v} {A : Type w} (δ : X → A → X)
    {R : X → X → Prop} [DecidableRel R] (hR : Equivalence R)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (h2 : xs.length = 2) :
    RelEq R (coreW δ R) := by
  have h := rseq_stab_card_sub_two δ hR xs hxs (by omega)
  rw [show xs.length - 2 = 0 from by omega] at h
  exact h

end PCC
