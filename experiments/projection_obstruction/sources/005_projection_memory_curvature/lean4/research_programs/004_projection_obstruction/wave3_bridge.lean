/-
  WAVE3 — WGOC ↔ QM bridge on the **admitted Fin-3 FinL1World instance**.

  Programme status: MECH_ON_ADMITTED_INSTANCE (2026-07-31 legal closeout).
  Freeze: v0.1 ack RECORDED; R-FIN3-CONFIG-ADMITTED-INSTANCE; R-MONOID-TRIVIAL-BRIDGE.
  Receipt: proof_packets/wave3_wgoc_qm_bridge_20260731/instance_exit_receipt.md

  On THIS instance only:
    W3.1  Typed residual sector probes (O_i = Nat populations)
    W3.2  samePop ↔ bI Mtriv dPop  (phase-blind = B_I)
    W3.3  Single-sector observer incomparability (template)
    W3.4  Mass under swap; trivial monoid admitted for bridge stage

  W3.5 deferred. No Rung 5/6, no Hilbert non-uniqueness, no ℂ in outcomes.
  General E requires re-instance. Not estate-wide "bases = observer change".

  AuthorityEffect: None. Mathlib-free.
-/
import «004_wgoc_observer»

namespace Wave3

open PCC WGOC

/-! ## Carrier: population + discrete phase tags (Fin-3 toy) -/

/-- A configuration: residual weights on three sectors plus a discrete
phase tag per sector (Bool stand-in for a 2-point phase fiber — **not** U(1)). -/
structure Config where
  w : Fin 3 → Nat
  φ : Fin 3 → Bool

/-- Freeze-toy population vector (4,1,3). -/
def toyW : Fin 3 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3

/-- Two configs that share the freeze weights but differ in phase tags. -/
def cfgA : Config := ⟨toyW, fun _ => false⟩
def cfgB : Config := ⟨toyW, fun i => i = 0⟩  -- phase true only on sector 0

/-- Population (modulus) equality — the phase-blind sheet congruence. -/
def samePop (x y : Config) : Prop :=
  ∀ i : Fin 3, x.w i = y.w i

theorem samePop_cfgA_cfgB : samePop cfgA cfgB := by
  intro i
  rfl

theorem cfgA_ne_cfgB : cfgA ≠ cfgB := by
  intro h
  have h0 : cfgA.φ 0 = cfgB.φ 0 := by rw [h]
  -- false = true
  simp [cfgA, cfgB] at h0

/-! ## W3.1 — typed residual sector probes (population / phase-blind) -/

/-- Probe index = sector. Outcome = residual weight (Nat). -/
abbrev Sector := Fin 3

/-- **W3.1.** Phase-blind residual probes: read weight of sector `i` only. -/
def dPop : (i : Sector) → Config → Nat :=
  fun i x => x.w i

/-- Joint population signature (immediate joint probe). -/
def popSig (x : Config) : Sector → Nat :=
  jointProbe dPop x

theorem popSig_eq_w (x : Config) : popSig x = x.w := by
  funext i
  rfl

/-! ## Trivial context monoid (no nontrivial transport yet) -/

/-- Trivial monoid action: contexts do not move the carrier.
Used to isolate the pure probe-kernel face of `B_I`.

**Fence (Wave-3 exit hold):** `Mtriv` is **not** a silent discharge of freeze
“admitted transports” / W0.5. Estate-wide W3.2 exit requires either (a) rebind
to a nontrivial monoid with W0.5 adequacy, or (b) an explicit freeze ruling that
the **trivial monoid is the admitted case** for this bridge stage. -/
def Mtriv : MAction Unit Config where
  one := ()
  mul _ _ := ()
  one_mul := by intro; rfl
  mul_one := by intro; rfl
  mul_assoc := by intros; rfl
  act _ x := x
  act_one := by intro; rfl
  act_mul := by intros; rfl

/-! ## W3.2 — phase-blind congruence IS `B_I` (bridge lemma) -/

/-- Unfolded `B_I` for population probes under the trivial action. -/
theorem bI_pop_triv (x y : Config) :
    bI Mtriv dPop x y ↔ samePop x y := by
  constructor
  · intro h i
    -- only context is ()
    exact h i ()
  · intro h i c
    cases c
    exact h i

/-- **W3.2 (admitted Fin-3 instance).** Population equality coincides with
WGOC `bI` for `(Mtriv, dPop)` on `Config` under freeze rulings
R-FIN3-CONFIG-ADMITTED-INSTANCE and R-MONOID-TRIVIAL-BRIDGE.

Constructed instance (probes from weights), not a rename of abstract WGOC.
Load-bearing for Wave 4 **on this instance only**; re-instance for other $E$. -/
theorem phase_blind_eq_bI :
    RelEq samePop (bI Mtriv dPop) := by
  intro x y
  exact (bI_pop_triv x y).symm

/-- Observer class map identifies phase-variants with the same population. -/
theorem qI_identifies_phase_variants :
    qI Mtriv dPop cfgA = qI Mtriv dPop cfgB := by
  exact (qI_eq_iff Mtriv dPop cfgA cfgB).mpr
    ((phase_blind_eq_bI cfgA cfgB).mp samePop_cfgA_cfgB)

/-- Fence: configs remain distinct as raw carrier points (phase is real data
on the lift; only the observer collapses it). -/
theorem phase_data_survives_on_carrier : cfgA ≠ cfgB :=
  cfgA_ne_cfgB

/-! ## W3.3 — basis relativity as observer incomparability -/

/-- Single-sector probe family: only sector `j` is admitted. -/
def dSingle (j : Sector) : (i : Unit) → Config → Nat :=
  fun _ x => x.w j

/-- Configs differing only in sector 0 weight. -/
def cfgW0a : Config := ⟨toyW, fun _ => false⟩
def cfgW0b : Config :=
  ⟨fun
    | ⟨0, _⟩ => 5
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3, fun _ => false⟩

/-- Configs differing only in sector 1 weight. -/
def cfgW1a : Config := ⟨toyW, fun _ => false⟩
def cfgW1b : Config :=
  ⟨fun
    | ⟨0, _⟩ => 4
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3, fun _ => false⟩

theorem bI_sector0_identifies_sector1_diff :
    bI Mtriv (dSingle 0) cfgW1a cfgW1b := by
  intro i c
  cases i; cases c
  -- both have w 0 = 4
  rfl

theorem bI_sector0_separates_sector0_diff :
    ¬ bI Mtriv (dSingle 0) cfgW0a cfgW0b := by
  intro h
  have := h () ()
  -- 4 ≠ 5
  simp [dSingle, cfgW0a, cfgW0b, toyW, Mtriv] at this

theorem bI_sector1_identifies_sector0_diff :
    bI Mtriv (dSingle 1) cfgW0a cfgW0b := by
  intro i c
  cases i; cases c
  rfl

theorem bI_sector1_separates_sector1_diff :
    ¬ bI Mtriv (dSingle 1) cfgW1a cfgW1b := by
  intro h
  have := h () ()
  simp [dSingle, cfgW1a, cfgW1b, toyW, Mtriv] at this

/-- **W3.3.** Sector-0-only and sector-1-only observers are incomparable:
neither congruence is contained in the other (PCC / basis-relativity template). -/
theorem basis_relativity_incomparable :
    ¬ Sub (bI Mtriv (dSingle 0)) (bI Mtriv (dSingle 1)) ∧
    ¬ Sub (bI Mtriv (dSingle 1)) (bI Mtriv (dSingle 0)) := by
  constructor
  · intro h
    -- bI_0 holds for cfgW1a~cfgW1b but bI_1 does not
    exact bI_sector1_separates_sector1_diff
      (h cfgW1a cfgW1b bI_sector0_identifies_sector1_diff)
  · intro h
    exact bI_sector0_separates_sector0_diff
      (h cfgW0a cfgW0b bI_sector1_identifies_sector0_diff)

/-! ## W3.4 — closure under admitted monoid transports -/

/-- Sector swap 0 ↔ 1: admitted population-preserving transport. -/
def swap01 (x : Config) : Config where
  w := fun
    | ⟨0, _⟩ => x.w 1
    | ⟨1, _⟩ => x.w 0
    | ⟨2, _⟩ => x.w 2
  φ := fun
    | ⟨0, _⟩ => x.φ 1
    | ⟨1, _⟩ => x.φ 0
    | ⟨2, _⟩ => x.φ 2

/-- Admitted transport family indexed by Bool: `false` = id, `true` = `swap01`.
(Monoid packaging: Bool with XOR acts; we record the action as a plain map
and prove mass closure — the load-bearing W3.4 content.) -/
def actPerm : Bool → Config → Config
  | false, x => x
  | true, x => swap01 x

/-- Total residual mass. -/
def mass (x : Config) : Nat := x.w 0 + x.w 1 + x.w 2

theorem mass_swap01 (x : Config) : mass (swap01 x) = mass x := by
  simp only [mass, swap01]
  rw [Nat.add_comm (x.w 1) (x.w 0)]

/-- **W3.4.** Admitted transports stay on the carrier and preserve total mass
(the ℓ¹ world is closed under the declared transport family). -/
theorem transport_preserves_mass (c : Bool) (x : Config) :
    mass (actPerm c x) = mass x := by
  match c with
  | false => rfl
  | true => exact mass_swap01 x

/-- Population probes remain Nat-valued after transport (typed closure). -/
theorem transport_pop_is_nat (c : Bool) (x : Config) (i : Sector) :
    dPop i (actPerm c x) = (actPerm c x).w i :=
  rfl

/-- Identity transport is a monoid unit for `actPerm`. -/
theorem actPerm_one (x : Config) : actPerm false x = x := rfl

/-- Swap is an involution on weights (population sheet). -/
theorem swap01_swap01_w (x : Config) (i : Sector) :
    (swap01 (swap01 x)).w i = x.w i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- `B_I` for population probes is invariant under the trivial action
(WGOC W0a instantiated). Transport monoid unit = `actPerm_one`;
mass closure = `transport_preserves_mass`. -/
theorem bI_pop_triv_invariant :
    Invariant Mtriv (bI Mtriv dPop) :=
  bI_invariant Mtriv dPop

/-! ## Exhaustiveness fence -/

/-- Wave-3 checklist: W3.1–W3.4 discharged on the Fin-3 toy; W3.5 deferred;
Rung 5/6 and imports not claimed. -/
theorem wave3_targets :
    (samePop cfgA cfgB) ∧
    (qI Mtriv dPop cfgA = qI Mtriv dPop cfgB) ∧
    (¬ Sub (bI Mtriv (dSingle 0)) (bI Mtriv (dSingle 1))) ∧
    (∀ c x, mass (actPerm c x) = mass x) := by
  refine ⟨samePop_cfgA_cfgB, qI_identifies_phase_variants, ?_, transport_preserves_mass⟩
  exact basis_relativity_incomparable.1

def wave3_does_not_claim_rung5_or_imports : True := True.intro

end Wave3
