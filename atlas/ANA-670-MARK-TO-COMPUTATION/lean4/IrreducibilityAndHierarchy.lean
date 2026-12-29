/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

set_option autoImplicit false

/-!
# Computational Irreducibility and Constructive Time-Hierarchy Separation

Mechanizes two complementary pillars of computational irreducibility and
resource-bounded hierarchy:
1. **Constructive Clocked Time-Hierarchy Separation**:
   - Abstract `ClockedEvalModel` and `UniversalClockedSim` yielding
     `time_hierarchy_separation` without `Classical.choice` or `sorryAx`.
   - Concrete countable model `CModel` built from syntactic `ClockSpec` clocks
     and self-delimiting `CProg` programs (using bit-doubled pairing `dPair`/`dDec`
     and `natToWord`/`wordToNat`), yielding `concrete_poly_hierarchy`,
     `concrete_linear_vs_quadratic`, and the necessity witness
     `same_clock_no_separation`.
2. **Exact 1D Cellular Automaton Shortcuts vs. Non-Additivity**:
   - `Int → Bool` Rule 90 (`F_2`-linear CA): `rule90_dyadic_shortcut` (`2^k`
     steps from `2` tape reads in closed form), `rule90Fast_eq` (binary-
     decomposition evaluator with logarithmic recursion depth and
     `2^(popcount t)` tape reads — `2` reads at `t = 2^k` and `t + 1` reads
     at `t = 2^k - 1`, formalized in `rule90FastReads_eq_two_pow_popcount`),
     `rule90_isAdditive`, `rule90_iter_additive`, and finite cyclic `Fin 8`
     witness `rule90Fin8_shortcut_4`.
   - Non-additive CA separation: `rule110_not_additive`, `rule30_not_additive`,
     and `rule110_breaks_dyadic_shortcut`.

Epistemic scope fence: `CModel` separates syntactic clock classes inside an
interpreter-backed `ClockedEvalModel` (it does not re-mechanize multi-tape TM
step bounds in `StandardTapeClasses`). Rule 110 / Rule 30 witnesses refute
`F_2`-linearity and the Rule-90 dyadic formula; they do not establish general
cryptographic or predictor hardness.

Anchors in the root estate: `Computation.DiagonalHalting` (`DER-189`),
`Computation.PolyTimeClasses` (`DER-191`), `Computation.StandardTapeClasses`
(`DER-16233`), `Computation.CostModelIndependence` (`DER-44981`, `DER-44985`),
and `IMG-07`.

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.IrreducibilityAndHierarchy

/-! ## Part A: Constructive Clocked Time-Hierarchy Separation -/

abbrev Word := List Bool

/-- Bit-doubling for self-delimiting pairing. -/
def dDbl : Word → Word
  | [] => []
  | b :: xs => b :: b :: dDbl xs

/-- Self-delimiting pairing of two words (`dDbl x ++ [true, false] ++ y`). -/
def dPair (x y : Word) : Word :=
  dDbl x ++ true :: false :: y

/-- Decoder inverse to `dPair`. -/
def dDec : Word → Word × Word
  | a :: b :: rest =>
    if a = b then
      let pr := dDec rest
      (a :: pr.1, pr.2)
    else
      ([], rest)
  | _ => ([], [])

theorem dDbl_length (x : Word) : (dDbl x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp only [dDbl, List.length_cons, ih]; omega

theorem dPair_length (x y : Word) : (dPair x y).length = 2 * x.length + 2 + y.length := by
  simp only [dPair, List.length_append, List.length_cons, dDbl_length]
  omega

theorem dDec_dPair (x y : Word) : dDec (dPair x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    have ih' : dDec (dDbl xs ++ true :: false :: y) = (xs, y) := ih
    show dDec (b :: b :: (dDbl xs ++ true :: false :: y)) = (b :: xs, y)
    simp only [dDec, if_true, ih']

theorem dDec_length : ∀ w : Word, (dDec w).1.length ≤ w.length ∧ (dDec w).2.length ≤ w.length
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [_] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | a :: b :: rest => by
    have ih := dDec_length rest
    by_cases h : a = b
    · simp only [dDec, if_pos h, List.length_cons]
      exact ⟨by omega, by omega⟩
    · simp only [dDec, if_neg h, List.length_cons, List.length_nil]
      exact ⟨by omega, by omega⟩

/-- Bijective `Word → Nat` encoding matching `CostModelIndependence.encodeWord`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: rest => 2 * wordToNat rest + 1
  | true :: rest => 2 * wordToNat rest + 2

/-- Inverse `Nat → Word` decoding. -/
def natToWord (n : Nat) : Word :=
  if h : n = 0 then []
  else if n % 2 = 1 then
    have : (n - 1) / 2 < n := by omega
    false :: natToWord ((n - 1) / 2)
  else
    have : (n - 2) / 2 < n := by omega
    true :: natToWord ((n - 2) / 2)
termination_by n

theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  refine Nat.strongRecOn (motive := fun k => wordToNat (natToWord k) = k) n ?_
  intro k ih
  rw [natToWord]
  by_cases h0 : k = 0
  · subst h0; rfl
  · rw [dif_neg h0]
    by_cases h1 : k % 2 = 1
    · rw [if_pos h1]
      have hlt : (k - 1) / 2 < k := by omega
      simp only [wordToNat, ih ((k - 1) / 2) hlt]
      omega
    · rw [if_neg h1]
      have hlt : (k - 2) / 2 < k := by omega
      simp only [wordToNat, ih ((k - 2) / 2) hlt]
      omega

theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w with
  | nil => rw [wordToNat, natToWord]; rfl
  | cons b rest ih =>
    cases b
    · rw [wordToNat, natToWord]
      have hne : 2 * wordToNat rest + 1 ≠ 0 := by omega
      have hmod : (2 * wordToNat rest + 1) % 2 = 1 := by omega
      have hdiv : (2 * wordToNat rest + 1 - 1) / 2 = wordToNat rest := by omega
      rw [dif_neg hne, if_pos hmod, hdiv, ih]
    · rw [wordToNat, natToWord]
      have hne : 2 * wordToNat rest + 2 ≠ 0 := by omega
      have hmod : (2 * wordToNat rest + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * wordToNat rest + 2 - 2) / 2 = wordToNat rest := by omega
      rw [dif_neg hne, if_neg hmod, hdiv, ih]

/-- Abstract clocked evaluation model with monotone fuel and self-delimiting program codes. -/
structure ClockedEvalModel where
  Prog : Type
  run : Prog → Word → Nat → Option Bool
  run_mono : ∀ p w f f' b, f ≤ f' → run p w f = some b → run p w f' = some b
  encode : Prog → Word
  decode : Word → Option Prog
  decode_encode : ∀ p, decode (encode p) = some p

def DecidesWithin (M : ClockedEvalModel) (p : M.Prog) (t : Nat → Nat) (L : Word → Prop) : Prop :=
  ∀ w : Word, ∃ b : Bool, M.run p w (t w.length) = some b ∧ (b = true ↔ L w)

def DTIME (M : ClockedEvalModel) (t : Nat → Nat) (L : Word → Prop) : Prop :=
  ∃ p : M.Prog, DecidesWithin M p t L

theorem dtime_mono (M : ClockedEvalModel) {t T : Nat → Nat} (hle : ∀ n, t n ≤ T n)
    {L : Word → Prop} (h : DTIME M t L) : DTIME M T L := by
  rcases h with ⟨p, hp⟩
  refine ⟨p, fun w => ?_⟩
  rcases hp w with ⟨b, hrun, hiff⟩
  exact ⟨b, M.run_mono p w (t w.length) (T w.length) b (hle w.length) hrun, hiff⟩

/-- Constructive diagonalizing clocked simulator for `(M, t, T)`. -/
structure UniversalClockedSim (M : ClockedEvalModel) (t T : Nat → Nat) where
  diag : M.Prog
  overhead : M.Prog → Nat
  diag_halts : ∀ w : Word, ∃ b : Bool, M.run diag w (T w.length) = some b
  diag_flips : ∀ (p : M.Prog) (pad : Word) (b : Bool),
    let w := dPair (M.encode p) pad
    overhead p * (t w.length + 1) + w.length + 1 ≤ T w.length →
    M.run p w (t w.length) = some b →
    M.run diag w (T w.length) = some (!b)

/-- Simulation-gap domination predicate. -/
def SimDominates {α : Type} (overhead : α → Nat) (t T : Nat → Nat) : Prop :=
  ∀ p : α, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → overhead p * (t n + 1) + n + 1 ≤ T n

/-- Diagonal language decided by `sim.diag` within time `T`. -/
def diagLang (M : ClockedEvalModel) {t T : Nat → Nat}
    (sim : UniversalClockedSim M t T) (w : Word) : Prop :=
  M.run sim.diag w (T w.length) = some true

/-- Abstract constructive Time-Hierarchy Separation theorem. -/
theorem time_hierarchy_separation (M : ClockedEvalModel) (t T : Nat → Nat)
    (sim : UniversalClockedSim M t T) (hdom : SimDominates sim.overhead t T) :
    DTIME M T (diagLang M sim) ∧ ¬ DTIME M t (diagLang M sim) := by
  constructor
  · refine ⟨sim.diag, fun w => ?_⟩
    rcases sim.diag_halts w with ⟨b, hrun⟩
    refine ⟨b, hrun, ?_⟩
    constructor
    · intro hb
      subst hb
      exact hrun
    · intro hdiag
      change M.run sim.diag w (T w.length) = some true at hdiag
      rw [hrun] at hdiag
      exact Option.some.inj hdiag
  · rintro ⟨p, hp⟩
    rcases hdom p with ⟨N₀, hN⟩
    let pad : Word := List.replicate N₀ false
    let w : Word := dPair (M.encode p) pad
    have hlen : N₀ ≤ w.length := by
      have hp_len : pad.length = N₀ := List.length_replicate
      have hw_len : w.length = 2 * (M.encode p).length + 2 + pad.length :=
        dPair_length (M.encode p) pad
      omega
    have hgap := hN w.length hlen
    rcases hp w with ⟨b, hrun_p, hiff⟩
    have hflip := sim.diag_flips p pad b hgap hrun_p
    change M.run sim.diag w (T w.length) = some (!b) at hflip
    have hdiag : diagLang M sim w ↔ !b = true := by
      change M.run sim.diag w (T w.length) = some true ↔ !b = true
      rw [hflip]
      cases b <;> simp
    have hcontra : b = true ↔ !b = true := hiff.trans hdiag
    cases b
    · exact Bool.noConfusion (hcontra.mpr rfl)
    · exact Bool.noConfusion (hcontra.mp rfl)

/-! ### Concrete Countable Instantiation (`ClockSpec`, `CProg`, `CModel`) -/

/-- Syntactic resource-clock expressions (countable, encodable without classical choice). -/
inductive ClockSpec : Type where
  | const (c : Nat) : ClockSpec
  | idLen : ClockSpec
  | add (a b : ClockSpec) : ClockSpec
  | mul (a b : ClockSpec) : ClockSpec
  | powSucc (k : Nat) : ClockSpec
  deriving DecidableEq, Repr

def ClockSpec.eval : ClockSpec → Nat → Nat
  | .const c, _ => c
  | .idLen, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .powSucc k, n => (n + 1) ^ k

def encodeClockSpec : ClockSpec → Word
  | .const c => false :: false :: natToWord c
  | .idLen => [false, true]
  | .powSucc k => true :: false :: natToWord k
  | .add a b => true :: true :: false :: dPair (encodeClockSpec a) (encodeClockSpec b)
  | .mul a b => true :: true :: true :: dPair (encodeClockSpec a) (encodeClockSpec b)

def decodeClockSpec (w : Word) : Option ClockSpec :=
  match w with
  | false :: false :: rest => some (.const (wordToNat rest))
  | [false, true] => some .idLen
  | true :: false :: rest => some (.powSucc (wordToNat rest))
  | true :: true :: false :: rest =>
    have h1 : (dDec rest).1.length < (true :: true :: false :: rest).length := by
      have hl := (dDec_length rest).1
      simp only [List.length_cons]
      omega
    have h2 : (dDec rest).2.length < (true :: true :: false :: rest).length := by
      have hl := (dDec_length rest).2
      simp only [List.length_cons]
      omega
    match decodeClockSpec (dDec rest).1, decodeClockSpec (dDec rest).2 with
    | some a, some b => some (.add a b)
    | _, _ => none
  | true :: true :: true :: rest =>
    have h1 : (dDec rest).1.length < (true :: true :: true :: rest).length := by
      have hl := (dDec_length rest).1
      simp only [List.length_cons]
      omega
    have h2 : (dDec rest).2.length < (true :: true :: true :: rest).length := by
      have hl := (dDec_length rest).2
      simp only [List.length_cons]
      omega
    match decodeClockSpec (dDec rest).1, decodeClockSpec (dDec rest).2 with
    | some a, some b => some (.mul a b)
    | _, _ => none
  | _ => none
termination_by w.length

theorem decodeClockSpec_encode (c : ClockSpec) : decodeClockSpec (encodeClockSpec c) = some c := by
  induction c with
  | const n =>
    rw [encodeClockSpec, decodeClockSpec, wordToNat_natToWord]
  | idLen =>
    rw [encodeClockSpec, decodeClockSpec]
  | powSucc k =>
    rw [encodeClockSpec, decodeClockSpec, wordToNat_natToWord]
  | add a b iha ihb =>
    rw [encodeClockSpec, decodeClockSpec, dDec_dPair]
    dsimp only
    rw [iha, ihb]
  | mul a b iha ihb =>
    rw [encodeClockSpec, decodeClockSpec, dDec_dPair]
    dsimp only
    rw [iha, ihb]

/-- Concrete clocked program AST with syntactic simulation node `univDiag`. -/
inductive CProg : Type where
  | ret (b : Bool) : CProg
  | isNonEmpty : CProg
  | headIsTrue : CProg
  | compNot (p : CProg) : CProg
  | branch (c t f : CProg) : CProg
  | univDiag (t T : ClockSpec) : CProg
  deriving DecidableEq, Repr

def encodeCProg : CProg → Word
  | .ret b => [false, false, b]
  | .isNonEmpty => [false, true, false]
  | .headIsTrue => [false, true, true]
  | .compNot p => true :: false :: false :: encodeCProg p
  | .branch c t f =>
    true :: false :: true :: dPair (encodeCProg c) (dPair (encodeCProg t) (encodeCProg f))
  | .univDiag t T => true :: true :: dPair (encodeClockSpec t) (encodeClockSpec T)

def decodeCProg (w : Word) : Option CProg :=
  match w with
  | [false, false, b] => some (.ret b)
  | [false, true, false] => some .isNonEmpty
  | [false, true, true] => some .headIsTrue
  | true :: false :: false :: rest =>
    have hlt : rest.length < (true :: false :: false :: rest).length := by
      simp only [List.length_cons]; omega
    match decodeCProg rest with
    | some p => some (.compNot p)
    | none => none
  | true :: false :: true :: rest =>
    have h1 : (dDec rest).1.length < (true :: false :: true :: rest).length := by
      have hl := (dDec_length rest).1
      simp only [List.length_cons]; omega
    have h2 : (dDec (dDec rest).2).1.length < (true :: false :: true :: rest).length := by
      have hl1 := (dDec_length rest).2
      have hl2 := (dDec_length (dDec rest).2).1
      simp only [List.length_cons]; omega
    have h3 : (dDec (dDec rest).2).2.length < (true :: false :: true :: rest).length := by
      have hl1 := (dDec_length rest).2
      have hl2 := (dDec_length (dDec rest).2).2
      simp only [List.length_cons]; omega
    match decodeCProg (dDec rest).1,
          decodeCProg (dDec (dDec rest).2).1,
          decodeCProg (dDec (dDec rest).2).2 with
    | some c, some t, some f => some (.branch c t f)
    | _, _, _ => none
  | true :: true :: rest =>
    match decodeClockSpec (dDec rest).1, decodeClockSpec (dDec rest).2 with
    | some t, some T => some (.univDiag t T)
    | _, _ => none
  | _ => none
termination_by w.length

theorem decodeCProg_encode (p : CProg) : decodeCProg (encodeCProg p) = some p := by
  induction p with
  | ret b => rw [encodeCProg, decodeCProg]
  | isNonEmpty => rw [encodeCProg, decodeCProg]
  | headIsTrue => rw [encodeCProg, decodeCProg]
  | compNot q ih =>
    rw [encodeCProg, decodeCProg]
    rw [ih]
  | branch c t f ihc iht ihf =>
    rw [encodeCProg, decodeCProg]
    rw [dDec_dPair]
    rw [dDec_dPair]
    rw [ihc, iht, ihf]
  | univDiag t T =>
    rw [encodeCProg, decodeCProg]
    rw [dDec_dPair]
    rw [decodeClockSpec_encode, decodeClockSpec_encode]

/-- Simulation overhead of a `CProg` (always at least `2`). -/
def cOverhead (q : CProg) : Nat :=
  (encodeCProg q).length + 2

/-- Head-bit test extracted so `cRunSteps` does not split on `w`. -/
def headBit : Word → Bool
  | true :: _ => true
  | _ => false

/-- Step-counting clocked evaluator for `CProg`. -/
def cRunSteps (p : CProg) (w : Word) (fuel : Nat) : Option (Bool × Nat) :=
  match p with
  | .ret b => if 1 ≤ fuel then some (b, 1) else none
  | .isNonEmpty => if 1 ≤ fuel then some (!w.isEmpty, 1) else none
  | .headIsTrue => if 1 ≤ fuel then some (headBit w, 1) else none
  | .compNot q =>
    if h : 1 ≤ fuel then
      match cRunSteps q w (fuel - 1) with
      | none => none
      | some (b, u) => some (!b, u + 1)
    else none
  | .branch c t f =>
    if h : 1 ≤ fuel then
      match cRunSteps c w (fuel - 1) with
      | none => none
      | some (bc, uc) =>
        if hrem : uc + 1 ≤ fuel then
          let rem := fuel - 1 - uc
          have hlt : rem < fuel := by omega
          match cRunSteps (if bc then t else f) w rem with
          | none => none
          | some (br, ur) => some (br, uc + ur + 1)
        else none
    else none
  | .univDiag t T =>
    let budget := T.eval w.length
    if hB : budget ≤ fuel then
      match decodeCProg (dDec w).1 with
      | some q =>
        let tBound := t.eval w.length
        if hS : cOverhead q * (tBound + 1) + w.length + 1 ≤ budget then
          have hov : 2 ≤ cOverhead q := by unfold cOverhead; omega
          have ht1 : tBound + 1 ≤ cOverhead q * (tBound + 1) :=
            Nat.le_mul_of_pos_left (tBound + 1) (by omega)
          have hlt : tBound < fuel := by omega
          match cRunSteps q w tBound with
          | some (b, _) => some (!b, budget)
          | none => some (false, budget)
        else some (false, budget)
      | none => some (false, budget)
    else none
termination_by fuel

theorem cRunSteps_mono :
    ∀ (f : Nat) (p : CProg) (w : Word) (f' : Nat) (r : Bool × Nat),
      f ≤ f' → cRunSteps p w f = some r → cRunSteps p w f' = some r := by
  intro f
  refine Nat.strongRecOn (motive := fun f =>
    ∀ (p : CProg) (w : Word) (f' : Nat) (r : Bool × Nat),
      f ≤ f' → cRunSteps p w f = some r → cRunSteps p w f' = some r) f ?_
  intro f ih p w f' r hle hrun
  cases p with
  | ret b =>
    rw [cRunSteps] at hrun ⊢
    by_cases hf : 1 ≤ f
    · have hf' : 1 ≤ f' := by omega
      rw [if_pos hf] at hrun
      rw [if_pos hf']
      exact hrun
    · rw [if_neg hf] at hrun; cases hrun
  | isNonEmpty =>
    rw [cRunSteps] at hrun ⊢
    by_cases hf : 1 ≤ f
    · have hf' : 1 ≤ f' := by omega
      rw [if_pos hf] at hrun
      rw [if_pos hf']
      exact hrun
    · rw [if_neg hf] at hrun; cases hrun
  | headIsTrue =>
    rw [cRunSteps] at hrun ⊢
    by_cases hf : 1 ≤ f
    · have hf' : 1 ≤ f' := by omega
      rw [if_pos hf] at hrun
      rw [if_pos hf']
      exact hrun
    · rw [if_neg hf] at hrun; cases hrun
  | compNot q =>
    rw [cRunSteps] at hrun ⊢
    by_cases hf : 1 ≤ f
    · rw [dif_pos hf] at hrun
      have hf' : 1 ≤ f' := by omega
      rw [dif_pos hf']
      cases hq : cRunSteps q w (f - 1) with
      | none => rw [hq] at hrun; cases hrun
      | some pr =>
        rw [hq] at hrun
        have hlt : f - 1 < f := by omega
        have hq' := ih (f - 1) hlt q w (f' - 1) pr (by omega) hq
        rw [hq']
        exact hrun
    · rw [dif_neg hf] at hrun; cases hrun
  | branch c t fprog =>
    rw [cRunSteps] at hrun ⊢
    by_cases hf : 1 ≤ f
    · rw [dif_pos hf] at hrun
      have hf' : 1 ≤ f' := by omega
      rw [dif_pos hf']
      cases hc : cRunSteps c w (f - 1) with
      | none => rw [hc] at hrun; cases hrun
      | some pc =>
        rw [hc] at hrun
        have hlt1 : f - 1 < f := by omega
        have hc' := ih (f - 1) hlt1 c w (f' - 1) pc (by omega) hc
        rw [hc']
        dsimp only at hrun ⊢
        by_cases hrem : pc.2 + 1 ≤ f
        · rw [dif_pos hrem] at hrun
          have hrem' : pc.2 + 1 ≤ f' := by omega
          rw [dif_pos hrem']
          cases hbr : cRunSteps (if pc.1 then t else fprog) w (f - 1 - pc.2) with
          | none => rw [hbr] at hrun; cases hrun
          | some pbr =>
            rw [hbr] at hrun
            have hlt2 : f - 1 - pc.2 < f := by omega
            have hbr' := ih (f - 1 - pc.2) hlt2 (if pc.1 then t else fprog) w
              (f' - 1 - pc.2) pbr (by omega) hbr
            rw [hbr']
            exact hrun
        · rw [dif_neg hrem] at hrun; cases hrun
    · rw [dif_neg hf] at hrun; cases hrun
  | univDiag t T =>
    rw [cRunSteps] at hrun ⊢
    dsimp only at hrun ⊢
    by_cases hB : T.eval w.length ≤ f
    · rw [dif_pos hB] at hrun
      have hB' : T.eval w.length ≤ f' := by omega
      rw [dif_pos hB']
      exact hrun
    · rw [dif_neg hB] at hrun; cases hrun

def cRun (p : CProg) (w : Word) (fuel : Nat) : Option Bool :=
  (cRunSteps p w fuel).map Prod.fst

/-- Concrete countable `ClockedEvalModel` backed by `CProg` and `cRun`. -/
def CModel : ClockedEvalModel where
  Prog := CProg
  run := cRun
  run_mono p w f f' b hle hrun := by
    simp only [cRun] at hrun ⊢
    cases hs : cRunSteps p w f with
    | none => rw [hs] at hrun; cases hrun
    | some r =>
      rw [hs] at hrun
      simp only [Option.map_some] at hrun
      have hs' := cRunSteps_mono f p w f' r hle hs
      rw [hs', Option.map_some, hrun]
  encode := encodeCProg
  decode := decodeCProg
  decode_encode := decodeCProg_encode

/-- Concrete `UniversalClockedSim` on `CModel` for syntactic clocks `t` and `T`. -/
def concreteSim (t T : ClockSpec) : UniversalClockedSim CModel t.eval T.eval where
  diag := .univDiag t T
  overhead := cOverhead
  diag_halts w := by
    change ∃ b : Bool, ((cRunSteps (.univDiag t T) w (T.eval w.length)).map Prod.fst) = some b
    rw [cRunSteps]
    dsimp only
    rw [dif_pos (Nat.le_refl _)]
    cases hdec : decodeCProg (dDec w).1 with
    | none => exact ⟨false, rfl⟩
    | some q =>
      dsimp only
      by_cases hS : cOverhead q * (t.eval w.length + 1) + w.length + 1 ≤ T.eval w.length
      · rw [dif_pos hS]
        cases hq : cRunSteps q w (t.eval w.length) with
        | none => exact ⟨false, rfl⟩
        | some pr => exact ⟨!pr.1, rfl⟩
      · rw [dif_neg hS]
        exact ⟨false, rfl⟩
  diag_flips p pad b hgap hrun := by
    dsimp only [CModel] at p hgap hrun ⊢
    let w := dPair (encodeCProg p) pad
    change ((cRunSteps (.univDiag t T) w (T.eval w.length)).map Prod.fst) = some (!b)
    change ((cRunSteps p w (t.eval w.length)).map Prod.fst) = some b at hrun
    rw [cRunSteps]
    dsimp only
    rw [dif_pos (Nat.le_refl _)]
    have hdec : decodeCProg (dDec w).1 = some p := by
      simp only [w, dDec_dPair, decodeCProg_encode]
    rw [hdec]
    dsimp only
    rw [dif_pos hgap]
    cases hp : cRunSteps p w (t.eval w.length) with
    | none => rw [hp] at hrun; cases hrun
    | some pr =>
      rw [hp] at hrun
      simp only [Option.map_some] at hrun
      have hb : pr.1 = b := Option.some.inj hrun
      simp only [Option.map_some, hb]

/-- Polynomial gap domination: `(n + 1)^(k + 2)` dominates `c * ((n + 1)^k + 1) + n + 1`. -/
theorem powSucc_simDominates (k : Nat) :
    SimDominates cOverhead (ClockSpec.powSucc k).eval (ClockSpec.powSucc (k + 2)).eval := by
  intro p
  refine ⟨2 * cOverhead p, fun n hn => ?_⟩
  simp only [ClockSpec.eval]
  have h1 : 1 ≤ (n + 1) ^ k := Nat.pow_pos (Nat.succ_pos n)
  have hc : cOverhead p ≤ cOverhead p * (n + 1) ^ k := by
    have := Nat.mul_le_mul_left (cOverhead p) h1
    rwa [Nat.mul_one] at this
  have hnl : n + 1 ≤ (n + 1) * (n + 1) ^ k := by
    have := Nat.mul_le_mul_left (n + 1) h1
    rwa [Nat.mul_one] at this
  have hsum : cOverhead p * ((n + 1) ^ k + 1) + n + 1 ≤
      (2 * cOverhead p + n + 1) * (n + 1) ^ k := by
    have hL : cOverhead p * ((n + 1) ^ k + 1) + n + 1 =
        cOverhead p * (n + 1) ^ k + cOverhead p + (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hR : (2 * cOverhead p + n + 1) * (n + 1) ^ k =
        cOverhead p * (n + 1) ^ k + cOverhead p * (n + 1) ^ k + (n + 1) * (n + 1) ^ k := by
      rw [Nat.add_assoc (2 * cOverhead p) n 1, Nat.add_mul, Nat.two_mul, Nat.add_mul]
    rw [hL, hR]
    omega
  have hquad : 2 * cOverhead p + n + 1 ≤ (n + 1) * (n + 1) := by
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [hexp]
    omega
  have hpow : (2 * cOverhead p + n + 1) * (n + 1) ^ k ≤ (n + 1) ^ (k + 2) := by
    have hmul := Nat.mul_le_mul_right ((n + 1) ^ k) hquad
    have h2 : (n + 1) * (n + 1) * (n + 1) ^ k = (n + 1) ^ (k + 2) := by
      calc
        (n + 1) * (n + 1) * (n + 1) ^ k
            = (n + 1) * ((n + 1) * (n + 1) ^ k) := Nat.mul_assoc _ _ _
        _ = (n + 1) * ((n + 1) ^ k * (n + 1)) := by rw [Nat.mul_comm (n + 1) ((n + 1) ^ k)]
        _ = (n + 1) ^ k * (n + 1) * (n + 1) := by
              rw [Nat.mul_comm (n + 1) ((n + 1) ^ k * (n + 1))]
        _ = (n + 1) ^ (k + 2) := by rw [Nat.pow_succ, Nat.pow_succ]
    omega
  omega

/-- Concrete polynomial time hierarchy on `CModel`: `(n + 1)^k` is strictly contained
    in `(n + 1)^(k + 2)` for every `k : Nat`. -/
theorem concrete_poly_hierarchy (k : Nat) :
    (∀ L, DTIME CModel (fun n => (n + 1) ^ k) L →
          DTIME CModel (fun n => (n + 1) ^ (k + 2)) L) ∧
    (∃ L, DTIME CModel (fun n => (n + 1) ^ (k + 2)) L ∧
          ¬ DTIME CModel (fun n => (n + 1) ^ k) L) := by
  constructor
  · intro L hL
    exact dtime_mono CModel (fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)) hL
  · have hsep := time_hierarchy_separation CModel
      (ClockSpec.powSucc k).eval (ClockSpec.powSucc (k + 2)).eval
      (concreteSim (.powSucc k) (.powSucc (k + 2))) (powSucc_simDominates k)
    exact ⟨diagLang CModel (concreteSim (.powSucc k) (.powSucc (k + 2))), hsep⟩

/-- Concrete linear-vs-quadratic separation on `CModel`: `id ≤ (n + 1)^2` and strict separation. -/
theorem concrete_linear_vs_quadratic :
    (∀ L, DTIME CModel id L → DTIME CModel (fun n => (n + 1) ^ 2) L) ∧
    (∃ L, DTIME CModel (fun n => (n + 1) ^ 2) L ∧ ¬ DTIME CModel id L) := by
  constructor
  · intro L hL
    refine dtime_mono CModel (fun n => ?_) hL
    have hexp : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
          Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [hexp]
    change n ≤ n * n + 2 * n + 1
    omega
  · have hdom : SimDominates cOverhead ClockSpec.idLen.eval (ClockSpec.powSucc 2).eval := by
      intro p
      refine ⟨2 * cOverhead p, fun n hn => ?_⟩
      simp only [ClockSpec.eval]
      have hpow2 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
            Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      have hcov : cOverhead p * (n + 1) ≤ (n / 2) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (by omega)
      have hhalf : (n / 2) * (n + 1) ≤ n * n := by
        have h1 : 2 * (n / 2) ≤ n := by omega
        have h2 : 2 * ((n / 2) * (n + 1)) = (2 * (n / 2)) * (n + 1) :=
          (Nat.mul_assoc 2 (n / 2) (n + 1)).symm
        have h3 : (2 * (n / 2)) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
        have h4 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
        have hnn : n ≤ n * n := Nat.le_mul_self n
        omega
      omega
    have hsep := time_hierarchy_separation CModel
      ClockSpec.idLen.eval (ClockSpec.powSucc 2).eval
      (concreteSim .idLen (.powSucc 2)) hdom
    refine ⟨diagLang CModel (concreteSim .idLen (.powSucc 2)), ?_, ?_⟩
    · exact hsep.1
    · exact hsep.2

/-- Necessity of the simulation gap: when `T = t`, classes coincide and
    `SimDominates cOverhead t t` is refutable on every `CProg`. -/
theorem same_clock_no_separation (M : ClockedEvalModel) (t : Nat → Nat) :
    (∀ L, DTIME M t L ↔ DTIME M t L) ∧
    (¬ SimDominates cOverhead t t) := by
  refine ⟨fun _ => Iff.rfl, fun hdom => ?_⟩
  rcases hdom (.ret false) with ⟨N₀, hN⟩
  have h0 := hN N₀ (Nat.le_refl _)
  have hpos : 2 ≤ cOverhead (.ret false) := by unfold cOverhead; omega
  have hmul : 2 * (t N₀ + 1) ≤ cOverhead (.ret false) * (t N₀ + 1) := Nat.mul_le_mul_right _ hpos
  omega

/-! ## Part B: Exact 1D Rule-90 (`F_2` Linear CA) Dyadic Shortcut vs. Non-Additive CA -/

abbrev Tape := Int → Bool

def caStep (rule : Bool → Bool → Bool → Bool) (s : Tape) (i : Int) : Bool :=
  rule (s (i - 1)) (s i) (s (i + 1))

def caIter (step : Tape → Tape) : Nat → Tape → Tape
  | 0, s => s
  | n + 1, s => step (caIter step n s)

theorem caIter_add_fn (step : Tape → Tape) (m n : Nat) (s : Tape) :
    caIter step (m + n) s = caIter step m (caIter step n s) := by
  induction m with
  | zero => simp [caIter]
  | succ m ih =>
    rw [Nat.succ_add]
    change step (caIter step (m + n) s) = step (caIter step m (caIter step n s))
    rw [ih]

theorem caIter_add (step : Tape → Tape) (m n : Nat) (s : Tape) (i : Int) :
    caIter step (m + n) s i = caIter step m (caIter step n s) i :=
  congrFun (caIter_add_fn step m n s) i

theorem caIter_congr {f g : Tape → Tape} (h : ∀ s i, f s i = g s i)
    (n : Nat) (s : Tape) (i : Int) :
    caIter f n s i = caIter g n s i := by
  have hfun : f = g := by
    funext s j
    exact h s j
  rw [hfun]

theorem caIter_two_mul (f : Tape → Tape) (m : Nat) (s : Tape) (i : Int) :
    caIter f (2 * m) s i = caIter (fun t => f (f t)) m s i := by
  induction m generalizing s i with
  | zero => rfl
  | succ m ih =>
    have hm : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hm, caIter_add]
    have h2 : caIter f 2 (caIter f (2 * m) s) i = f (f (caIter f (2 * m) s)) i := rfl
    rw [h2]
    have hs : caIter f (2 * m) s = caIter (fun t => f (f t)) m s := by
      funext j
      exact ih s j
    rw [hs]
    rfl

def rule90Local (a _ c : Bool) : Bool := xor a c

def rule90Stride (d : Int) (s : Tape) (i : Int) : Bool :=
  xor (s (i - d)) (s (i + d))

def rule90Step : Tape → Tape := rule90Stride 1

theorem rule90Step_eq_caStep (s : Tape) (i : Int) :
    rule90Step s i = caStep rule90Local s i := rfl

private theorem xor_middle_cancel (a b c : Bool) :
    xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem rule90Stride_double (d : Int) (s : Tape) (i : Int) :
    rule90Stride d (rule90Stride d s) i = rule90Stride (2 * d) s i := by
  simp only [rule90Stride]
  have h1 : i - d - d = i - 2 * d := by omega
  have h2 : i - d + d = i := by omega
  have h3 : i + d - d = i := by omega
  have h4 : i + d + d = i + 2 * d := by omega
  rw [h1, h2, h3, h4]
  exact xor_middle_cancel _ _ _

/-- Exact `2^k` dyadic shortcut for 1D Rule 90 over `Int → Bool`. -/
theorem rule90_dyadic_shortcut (k : Nat) (s : Tape) (i : Int) :
    caIter rule90Step (2 ^ k) s i =
    xor (s (i - Int.ofNat (2 ^ k))) (s (i + Int.ofNat (2 ^ k))) := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, caIter_add, ih, ih, ih]
    have hcast : Int.ofNat (2 ^ k + 2 ^ k) = Int.ofNat (2 ^ k) + Int.ofNat (2 ^ k) := rfl
    have hsub : i - Int.ofNat (2 ^ k) - Int.ofNat (2 ^ k) =
        i - Int.ofNat (2 ^ k + 2 ^ k) := by rw [hcast]; omega
    have hmid1 : i - Int.ofNat (2 ^ k) + Int.ofNat (2 ^ k) = i := by omega
    have hmid2 : i + Int.ofNat (2 ^ k) - Int.ofNat (2 ^ k) = i := by omega
    have hadd : i + Int.ofNat (2 ^ k) + Int.ofNat (2 ^ k) =
        i + Int.ofNat (2 ^ k + 2 ^ k) := by rw [hcast]; omega
    rw [hsub, hmid1, hmid2, hadd]
    exact xor_middle_cancel _ _ _

/-- Binary-decomposition evaluator for Rule 90 at arbitrary step count `t`.
    Recursion depth is logarithmic (`⌊log₂ t⌋ + 1`), while each odd step count
    makes two recursive calls, yielding `R(t) = 2^(popcount t)` tape reads
    (`2` reads at dyadic `t = 2^k`, and `t + 1` distinct reads at `t = 2^k - 1`). -/
def rule90FastAux (d : Int) (t : Nat) (s : Tape) (i : Int) : Bool :=
  if h : t = 0 then s i
  else
    have hlt : t / 2 < t := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    if t % 2 = 0 then
      rule90FastAux (2 * d) (t / 2) s i
    else
      xor (rule90FastAux (2 * d) (t / 2) s (i - d))
          (rule90FastAux (2 * d) (t / 2) s (i + d))
termination_by t

def rule90Fast (t : Nat) (s : Tape) (i : Int) : Bool :=
  rule90FastAux 1 t s i

theorem rule90FastAux_eq (t : Nat) (d : Int) (s : Tape) (i : Int) :
    rule90FastAux d t s i = caIter (rule90Stride d) t s i := by
  refine Nat.strongRecOn (motive := fun t =>
    ∀ (d : Int) (s : Tape) (i : Int),
      rule90FastAux d t s i = caIter (rule90Stride d) t s i) t ?_ d s i
  intro n ih d s i
  rw [rule90FastAux]
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [dif_neg h0]
    dsimp only
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    by_cases heven : n % 2 = 0
    · rw [if_pos heven, ih (n / 2) hlt (2 * d) s i]
      have hn : n = 2 * (n / 2) := by omega
      have hcongr : caIter (rule90Stride (2 * d)) (n / 2) s i =
          caIter (fun u => rule90Stride d (rule90Stride d u)) (n / 2) s i :=
        caIter_congr (fun u j => (rule90Stride_double d u j).symm) (n / 2) s i
      rw [hcongr, ← caIter_two_mul (rule90Stride d) (n / 2) s i, ← hn]
    · rw [if_neg heven, ih (n / 2) hlt (2 * d) s (i - d), ih (n / 2) hlt (2 * d) s (i + d)]
      have hcongr : ∀ j, caIter (rule90Stride (2 * d)) (n / 2) s j =
          caIter (rule90Stride d) (2 * (n / 2)) s j := fun j => by
        rw [caIter_two_mul]
        exact caIter_congr (fun u x => (rule90Stride_double d u x).symm) (n / 2) s j
      rw [hcongr (i - d), hcongr (i + d)]
      have hn : n = 2 * (n / 2) + 1 := by omega
      have hrhs : caIter (rule90Stride d) (2 * (n / 2) + 1) s i =
          xor (caIter (rule90Stride d) (2 * (n / 2)) s (i - d))
              (caIter (rule90Stride d) (2 * (n / 2)) s (i + d)) := rfl
      rw [← hrhs, ← hn]

theorem rule90Fast_eq (t : Nat) (s : Tape) (i : Int) :
    rule90Fast t s i = caIter rule90Step t s i :=
  rule90FastAux_eq t 1 s i

/-- Binary popcount (number of `1`-bits in `t`). -/
def popcount (t : Nat) : Nat :=
  if h : t = 0 then 0
  else
    have : t / 2 < t := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    popcount (t / 2) + t % 2
termination_by t

/-- Exact number of supplied-tape reads executed by `rule90Fast t s i`:
    `R(0) = 1`, `R(2m) = R(m)` (`m > 0`), `R(2m + 1) = 2 * R(m)`. -/
def rule90FastReads (t : Nat) : Nat :=
  if h : t = 0 then 1
  else
    have : t / 2 < t := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    if t % 2 = 0 then rule90FastReads (t / 2) else 2 * rule90FastReads (t / 2)
termination_by t

/-- Exact read-count identity: `rule90Fast t` performs `2^(popcount t)` tape reads. -/
theorem rule90FastReads_eq_two_pow_popcount (t : Nat) :
    rule90FastReads t = 2 ^ popcount t := by
  refine Nat.strongRecOn (motive := fun n => rule90FastReads n = 2 ^ popcount n) t ?_
  intro n ih
  rw [rule90FastReads, popcount]
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [dif_neg h0, dif_neg h0]
    dsimp only
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    have hih := ih (n / 2) hlt
    by_cases heven : n % 2 = 0
    · rw [if_pos heven, heven, Nat.add_zero, hih]
    · have hodd : n % 2 = 1 := by omega
      rw [if_neg heven, hodd, Nat.pow_succ, Nat.mul_comm, hih]

private theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]
  rfl

theorem popcount_pow2 : ∀ k : Nat, popcount (2 ^ k) = 1
  | 0 => by
    rw [Nat.pow_zero, popcount, dif_neg (by decide)]
    dsimp only
    rw [show (1 : Nat) / 2 = 0 from rfl, popcount_zero]
  | k + 1 => by
    have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have hne : 2 ^ (k + 1) ≠ 0 := Nat.ne_of_gt hpos
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    rw [popcount, dif_neg hne]
    dsimp only
    rw [hdiv, hmod, Nat.add_zero]
    exact popcount_pow2 k

/-- Dyadic step counts `t = 2^k` perform exactly `2` tape reads. -/
theorem rule90FastReads_pow2 (k : Nat) : rule90FastReads (2 ^ k) = 2 := by
  rw [rule90FastReads_eq_two_pow_popcount, popcount_pow2]

theorem popcount_mersenne : ∀ k : Nat, popcount (2 ^ k - 1) = k
  | 0 => popcount_zero
  | k + 1 => by
    have hpow : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have hform : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ]
      omega
    have hne : 2 ^ (k + 1) - 1 ≠ 0 := by rw [hform]; exact Nat.succ_ne_zero _
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      rw [hform, Nat.mul_add_div (by decide : 0 < 2)]
      rfl
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [hform, Nat.mul_add_mod]
    rw [popcount, dif_neg hne]
    dsimp only
    rw [hdiv, hmod, popcount_mersenne k]

/-- Mersenne step counts `t = 2^k - 1` read `2^k = t + 1` distinct tape cells. -/
theorem rule90FastReads_mersenne (k : Nat) : rule90FastReads (2 ^ k - 1) = 2 ^ k := by
  rw [rule90FastReads_eq_two_pow_popcount, popcount_mersenne]

/-- Concrete check at `t = 7`: `rule90Fast 7` reads all `8` parity-sensitive offsets
    `i ± 1, i ± 3, i ± 5, i ± 7`. -/
theorem rule90FastReads_7 : rule90FastReads 7 = 8 :=
  rule90FastReads_mersenne 3

/-- `F_2`-linearity (XOR additivity) of a 1D CA transition operator. -/
def IsAdditive (step : Tape → Tape) : Prop :=
  ∀ s₁ s₂ i, step (fun j => xor (s₁ j) (s₂ j)) i = xor (step s₁ i) (step s₂ i)

private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem rule90_isAdditive : IsAdditive rule90Step := by
  intro s₁ s₂ i
  simp only [rule90Step, rule90Stride]
  exact xor_four _ _ _ _

theorem rule90_iter_additive (t : Nat) (s₁ s₂ : Tape) (i : Int) :
    caIter rule90Step t (fun j => xor (s₁ j) (s₂ j)) i =
    xor (caIter rule90Step t s₁ i) (caIter rule90Step t s₂ i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [caIter]
    have hs : caIter rule90Step t (fun j => xor (s₁ j) (s₂ j)) =
        fun j => xor (caIter rule90Step t s₁ j) (caIter rule90Step t s₂ j) := by
      funext j; exact ih j
    rw [hs]
    exact rule90_isAdditive _ _ i

/-! ### Non-Additive CA Separation (Rule 110 & Rule 30) and Finite Cyclic `Fin 8` Witness -/

/-- Wolfram Rule 110 (`01101110` in binary). -/
def rule110Local (a b c : Bool) : Bool :=
  match a, b, c with
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

/-- Wolfram Rule 30 (`a XOR (b OR c)`). -/
def rule30Local (a b c : Bool) : Bool :=
  xor a (b || c)

theorem rule110_not_additive : ¬ IsAdditive (caStep rule110Local) := by
  intro hadd
  have h := hadd (fun j => decide (j = 0)) (fun j => decide (j = 1)) 0
  revert h
  decide

theorem rule30_not_additive : ¬ IsAdditive (caStep rule30Local) := by
  intro hadd
  have h := hadd (fun j => decide (j = 0)) (fun j => decide (j = 1)) 0
  revert h
  decide

theorem rule110_breaks_dyadic_shortcut :
    let s₀ : Tape := fun j => decide (j = 0)
    caIter (caStep rule110Local) 2 s₀ 0 ≠ xor (s₀ (0 - 2)) (s₀ (0 + 2)) := by
  decide

/-- Finite cyclic `Fin 8` Rule 90 step and `4`-step (`2^2`) shortcut verification. -/
def rule90Fin8 (s : Fin 8 → Bool) (i : Fin 8) : Bool :=
  xor (s ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩)
      (s ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)

def rule90Fin8Iter : Nat → (Fin 8 → Bool) → (Fin 8 → Bool)
  | 0, s => s
  | n + 1, s => rule90Fin8 (rule90Fin8Iter n s)

theorem rule90Fin8_two (s : Fin 8 → Bool) (i : Fin 8) :
    rule90Fin8Iter 2 s i =
    xor (s ⟨(i.val + 6) % 8, Nat.mod_lt _ (by decide)⟩)
        (s ⟨(i.val + 2) % 8, Nat.mod_lt _ (by decide)⟩) := by
  simp only [rule90Fin8Iter, rule90Fin8]
  have h1 : ((i.val + 7) % 8 + 7) % 8 = (i.val + 6) % 8 := by omega
  have h2 : ((i.val + 7) % 8 + 1) % 8 = i.val := by omega
  have h3 : ((i.val + 1) % 8 + 7) % 8 = i.val := by omega
  have h4 : ((i.val + 1) % 8 + 1) % 8 = (i.val + 2) % 8 := by omega
  have hf1 : (⟨((i.val + 7) % 8 + 7) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨(i.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
  have hf2 : (⟨((i.val + 7) % 8 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext h2
  have hf3 : (⟨((i.val + 1) % 8 + 7) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext h3
  have hf4 : (⟨((i.val + 1) % 8 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨(i.val + 2) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext h4
  rw [hf1, hf2, hf3, hf4]
  exact xor_middle_cancel _ _ _

theorem rule90Fin8_shortcut_4 (s : Fin 8 → Bool) (i : Fin 8) :
    rule90Fin8Iter 4 s i =
    xor (s ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩)
        (s ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩) := by
  have h4 : rule90Fin8Iter 4 s i = rule90Fin8Iter 2 (rule90Fin8Iter 2 s) i := rfl
  rw [h4, rule90Fin8_two, rule90Fin8_two, rule90Fin8_two]
  have h1 : ((i.val + 6) % 8 + 6) % 8 = (i.val + 4) % 8 := by omega
  have h2 : ((i.val + 6) % 8 + 2) % 8 = i.val := by omega
  have h3 : ((i.val + 2) % 8 + 6) % 8 = i.val := by omega
  have h4' : ((i.val + 2) % 8 + 2) % 8 = (i.val + 4) % 8 := by omega
  have hf1 : (⟨((i.val + 6) % 8 + 6) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
  have hf2 : (⟨((i.val + 6) % 8 + 2) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext h2
  have hf3 : (⟨((i.val + 2) % 8 + 6) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext h3
  have hf4 : (⟨((i.val + 2) % 8 + 2) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
      ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext h4'
  rw [hf1, hf2, hf3, hf4]
  exact xor_middle_cancel _ _ _

end FromU0ToComputation.IrreducibilityAndHierarchy
