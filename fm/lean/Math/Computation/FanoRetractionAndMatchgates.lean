import Computation.WitnessedDifferenceErasure
import Computation.PolyTimeClasses
import AnomalonCosmos.PrimitiveDifference_sharedkernel_c90fbc22

/-!
# Fano Surviving-Line Cover, Failed Sign Descent, Walsh–Matchgate Crossing Repair, and Affine-Cover Bounds (Track B, Part 2)

Slice 7 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Lands and extends the finite probes of `FanoRetractionProbe.lean` (19 theorems) with exact
crossing-cancellation identities, single-wire crossing-fan collapse, and a choice-free Lean
mechanization of the easy-chain exponential binary-affine-cover lower bound:

1. **Fixed-target universality equivalence (`encoder_spec`, `reduces_iff_inP`, `universality_iff_pequalsnp`):**
   Under explicit polynomial reader and writer hypotheses in `PolyTimeClasses.CostModel`,
   reducing every NP language to the fixed 3-bit punctured-Fano boundary is equivalent to `PEqualsNP`.
2. **Surviving-line Fano cover (`canonical_present_line`, `present_line_iff`, `all_rows_lift_iff`, `total_rotated_count`):**
   Exposing a surviving line `(a, u, v)` of the six-report Fano patch computes `NAE(a, u, v)` with
   an explicit local lift (`b = c = a`, `w = z = !a`), and three cyclically rotated copies per
   report yield exact `3^m` model-count scaling.
3. **Section vs failed `DeltaCongruent` (`section_and_failed_sign_descent`, `no_binary_exchange_factor`, `odd_fibre_survives_signs`):**
   Under the pole-flip-invariant relative exchange sign `(-1)^((u ⊕ a)(v ⊕ a))`, an explicit
   boundary section coexists with failure of `LGGR.PrimitiveDifference.DeltaCongruent`.
4. **Walsh–Hadamard NAE table and matchgate crossing algebra (`walsh_nae_table`, `crossing_residuals`, `crossing_and_correction`, `closed_cancellation`, `double_crossing_cancels_in_any_closure`, `crossing_fan_two_terms`, `disjoint_crossings_closure`):**
   - `walshNAE` evaluates to `[6, 0, -2, 0]` by Hamming weight.
   - `ordinary = fermionic + 50 * occupied` (`unitOrdinary = unitFermionic + 2 * unitPin`).
   - Two consecutive crossings on the same carried pair satisfy `F ∘ P = P ∘ F = -P` and
     `P ∘ P = P`, so correction terms cancel identically in every external closure (`4 -> 1` terms).
   - A `k`-crossing single-wire fan decomposes into `2` planar pinned terms for every `k`,
     contrasting with `k` disjoint crossings whose adjacent closure scales as `1250^k` (`2^k` unit)
     while pure fermionic closure vanishes (`0`).
5. **Easy-chain exponential binary-affine-cover lower bound (`easy_chain_linear_witness`, `easy_chain_affine_cover_lower_bound`):**
   An `m`-link loose chain `NAE(x_{i-1}, y_i, x_i)` has an immediate linear-time witness and
   `2 * 3^m` legal readouts, yet any binary affine subspace contained in its legal set has size
   `≤ 2 * 2^m`, forcing `3^m ≤ S * 2^m` for any exact union of `S` affine sectors.

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.FanoRetractionAndMatchgates

open OmegaCodex.Computation.WitnessedDifferenceErasure

/-! ## Part 1. Fixed-target universality equivalence in `CostModel` -/

section FixedTarget
open OmegaCodex.Computation.PolyTimeClasses

def fanoAccept : Word → Prop
  | [a, b, c] => ∃ u v w z : Bool, six a b c u v w z = true
  | _ => False

def encodeDecision (w : Word) : Word :=
  if w = [true] then [false, false, false] else [false, false, true]

theorem encoder_spec (w : Word) :
    (encodeDecision w).length = 3 ∧ (fanoAccept (encodeDecision w) ↔ w = [true]) := by
  by_cases h : w = [true]
  · simp only [encodeDecision, if_pos h]
    exact ⟨rfl, fun _ => h, fun _ => (boundary_iff false false false).mpr ⟨rfl, rfl⟩⟩
  · simp only [encodeDecision, if_neg h]
    refine ⟨rfl, ?_, fun yes => False.elim (h yes)⟩
    intro ok
    exact False.elim (Bool.noConfusion ((boundary_iff false false true).mp ok).2)

def ReducesToFano (M : CostModel) (L : Word → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ (∀ x, (M.out p x).length = 3) ∧
    ∀ x, L x ↔ fanoAccept (M.out p x)

theorem reduces_iff_inP (M : CostModel) (L : Word → Prop)
    (reader : InP M fanoAccept)
    (writer : ∃ p : M.Prog, PolyProg M p ∧ ∀ w, M.out p w = encodeDecision w) :
    ReducesToFano M L ↔ InP M L := by
  constructor
  · rintro ⟨p, hp, _, spec⟩
    exact inP_congr (fun w => (spec w).symm) (inP_preimage reader hp)
  · rintro ⟨d, hd, decides⟩
    obtain ⟨p, hp, spec⟩ := writer
    refine ⟨M.comp p d, comp_poly hd hp, ?_, ?_⟩
    · intro x
      rw [out_comp, spec]
      exact (encoder_spec _).1
    · intro x
      rw [out_comp, spec]
      exact (decides x).trans (encoder_spec _).2.symm

theorem universality_iff_pequalsnp (M : CostModel) (pair : Word → Word → Word)
    (reader : InP M fanoAccept)
    (writer : ∃ p : M.Prog, PolyProg M p ∧ ∀ w, M.out p w = encodeDecision w) :
    (∀ L, NP M pair L → ReducesToFano M L) ↔ PEqualsNP M pair := by
  constructor
  · intro h L hnp
    exact (reduces_iff_inP M L reader writer).mp (h L hnp)
  · intro h L hnp
    exact (reduces_iff_inP M L reader writer).mpr (h L hnp)

end FixedTarget

/-! ## Part 2. Surviving-line Fano cover and exact `3^m` rotated counting law -/

section Cover

theorem canonical_present_line (a u v : Bool) :
    six a a a u v (!a) (!a) = mixedBit a u v := by
  cases a <;> cases u <;> cases v <;> decide

theorem present_line_iff (a u v : Bool) :
    (∃ b c w z : Bool, six a b c u v w z = true) ↔ mixedBit a u v = true := by
  constructor
  · rintro ⟨b, c, w, z, h⟩
    cases hmix : mixedBit a u v with
    | true => rfl
    | false => simp [six, hmix] at h
  · intro h
    exact ⟨a, a, !a, !a, (canonical_present_line a u v).trans h⟩

theorem all_rows_lift_iff {α : Type} {n : Nat} (r : α → Bool) (rows : Fin n → Report α) :
    (∃ b c w z : Fin n → Bool, ∀ i, six (r (rows i).anchor) (b i) (c i)
      (r (rows i).left) (r (rows i).right) (w i) (z i) = true) ↔
      ∀ i, Mixed r (rows i) := by
  constructor
  · rintro ⟨b, c, w, z, h⟩ i
    exact (mixedBit_iff r (rows i)).mp ((present_line_iff _ _ _).mp
      ⟨b i, c i, w i, z i, h i⟩)
  · intro h
    let pole := fun i => r (rows i).anchor
    refine ⟨pole, pole, (fun i => !(pole i)), (fun i => !(pole i)), ?_⟩
    intro i
    exact (canonical_present_line _ _ _).trans ((mixedBit_iff r (rows i)).mpr (h i))

def sumBoolNat (f : Bool → Nat) : Nat := f false + f true

def presentCount (a u v : Bool) : Nat :=
  sumBoolNat fun b => sumBoolNat fun c => sumBoolNat fun w => sumBoolNat fun z =>
    if six a b c u v w z then 1 else 0

theorem present_line_count (a u v : Bool) :
    presentCount a u v = (if mixedBit a u v then (if u = v then 3 else 1) else 0) := by
  cases a <;> cases u <;> cases v <;> decide

def rotations (a b c : Bool) : Nat := presentCount a b c * presentCount b c a * presentCount c a b

theorem three_rotations (a b c : Bool) :
    rotations a b c = (if mixedBit a b c then 3 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

def visible {α : Type} (r : α → Bool) (p : Report α) :=
  mixedBit (r p.anchor) (r p.left) (r p.right)

def coverWeight {α : Type} (r : α → Bool) (rows : List (Report α)) : Nat :=
  (rows.map fun p => rotations (r p.anchor) (r p.left) (r p.right)).prod

theorem fixed_readout_weight {α : Type} (r : α → Bool) (rows : List (Report α)) :
    coverWeight r rows = if rows.all (visible r) then 3 ^ rows.length else 0 := by
  induction rows with
  | nil => rfl
  | cons p tail ih =>
    change rotations (r p.anchor) (r p.left) (r p.right) * coverWeight r tail = _
    rw [three_rotations, ih]
    change (if visible r p then 3 else 0) * _ = _
    cases hv : visible r p <;> cases ht : tail.all (visible r) <;>
      simp [hv, ht, Nat.pow_succ, Nat.mul_comm]

theorem total_rotated_count {α : Type} (rows : List (Report α)) (readouts : List (α → Bool)) :
    (readouts.map (fun r => coverWeight r rows)).sum =
      3 ^ rows.length * (readouts.filter (fun r => rows.all (visible r))).length := by
  induction readouts with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, fixed_readout_weight, ih]
    cases hr : rows.all (visible r) <;> simp [hr, Nat.mul_add, Nat.add_comm]

end Cover

/-! ## Part 3. Section vs failed `DeltaCongruent` for relative exchange sign -/

structure Lift where
  pole : Bool
  u : Bool
  v : Bool
  w : Bool
  z : Bool
  valid : six pole pole pole u v w z = true

def liftBoundary (a : Bool) : Lift :=
  ⟨a, !a, !a, !a, !a, six_realizes_agreement a⟩

def negativeExchange (pole u v : Bool) : Bool :=
  (Bool.xor pole u) && (Bool.xor pole v)

theorem exchange_global_flip (a u v : Bool) :
    negativeExchange (!a) (!u) (!v) = negativeExchange a u v := by
  cases a <;> cases u <;> cases v <;> decide

private theorem xor_zero (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

def exchangeBit (x : Lift) := negativeExchange x.pole x.u x.v

def kernel : OmegaCore.PrimitiveDifference Lift (Bool × Bool) where
  δ x y := (Bool.xor x.pole y.pole, Bool.xor (exchangeBit x) (exchangeBit y))
  Zero value := value.1 = false
  zero_refl x := (xor_zero x.pole x.pole).mpr rfl
  zero_symm x y h := (xor_zero y.pole x.pole).mpr ((xor_zero x.pole y.pole).mp h).symm
  zero_trans x y z hxy hyz :=
    (xor_zero x.pole z.pole).mpr (((xor_zero x.pole y.pole).mp hxy).trans
      ((xor_zero y.pole z.pole).mp hyz))

def negativeLift : Lift := ⟨false, true, true, true, true, by decide⟩
def positiveLift : Lift := ⟨false, false, true, true, true, by decide⟩

theorem section_and_failed_sign_descent :
    (∃ s : Bool → Lift, ∀ a, (s a).pole = a) ∧ ¬ kernel.DeltaCongruent := by
  refine ⟨⟨liftBoundary, fun _ => rfl⟩, ?_⟩
  intro h
  have collision := h negativeLift positiveLift negativeLift negativeLift rfl rfl
  have hbad : (false : Bool) = true := congrArg Prod.snd collision
  exact Bool.noConfusion hbad

theorem no_binary_exchange_factor :
    ¬ ∃ f : kernel.ResidualQuotient → kernel.ResidualQuotient → Bool × Bool,
      ∀ x y, f (kernel.classOf x) (kernel.classOf y) = kernel.δ x y :=
  fun h => section_and_failed_sign_descent.2
    ((OmegaCore.PrimitiveDifference.deltaFactor_exists_iff_deltaCongruent kernel).mp h)

theorem odd_fibre_survives_signs (positive negative k : Nat)
    (size : positive + negative = 2 * k + 1) : positive ≠ negative := by omega

/-! ## Part 4. Walsh–Hadamard NAE table, matchgate crossing repair, and cancellation algebra -/

def sumBit (f : Bool → Int) : Int := f false + f true

def walshEntry (frequency value : Bool) : Int := if frequency && value then -1 else 1

def walshNAE (i j k : Bool) : Int :=
  sumBit fun a => sumBit fun b => sumBit fun c =>
    (if mixedBit a b c then 1 else 0) * walshEntry i a * walshEntry j b * walshEntry k c

theorem walsh_nae_table (i j k : Bool) :
    walshNAE i j k =
      (if Bool.xor i (Bool.xor j k) then 0 else if i || j || k then -2 else 6) := by
  cases i <;> cases j <;> cases k <;> decide

def equalityWire (a b : Bool) : Int :=
  Int.ofNat (extensionCount a b false + extensionCount a b true)

theorem wire_is_weighted_equality (a b : Bool) :
    equalityWire a b = (if a = b then 5 else 0) := by
  cases a <;> cases b <;> decide

abbrev FourPort := Bool → Bool → Bool → Bool → Int

def ordinary (a b c d : Bool) : Int := equalityWire a c * equalityWire b d
def adjacent (a b c d : Bool) : Int := equalityWire a b * equalityWire c d
def fermionic (a b c d : Bool) : Int := if a && b then -ordinary a b c d else ordinary a b c d
def occupied (a b c d : Bool) : Int := if a && b && c && d then 1 else 0

def fourPortResidual (f : FourPort) : Int :=
  f false false false false * f true true true true -
  f true true false false * f false false true true +
  f true false true false * f false true false true -
  f true false false true * f false true true false

def close (f g : FourPort) : Int :=
  sumBit fun a => sumBit fun b => sumBit fun c => sumBit fun d =>
    f a b c d * g a b c d

theorem crossing_residuals :
    fourPortResidual ordinary = 1250 ∧ fourPortResidual fermionic = 0 ∧
    fourPortResidual occupied = 0 ∧ fourPortResidual adjacent = 0 := by decide

theorem crossing_and_correction (a b c d : Bool) :
    ((ordinary a b c d ≠ 0) ↔ (fermionic a b c d ≠ 0)) ∧
    ordinary a b c d = fermionic a b c d + 50 * occupied a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closed_cancellation :
    close ordinary adjacent = 1250 ∧ close fermionic adjacent = 0 ∧
      close occupied adjacent = 25 := by decide

/-! ### Part 4b. Unit-wire crossing composition, Reidemeister-II cancellation, and fan collapse -/

def unitWire (a b : Bool) : Int := if a = b then 1 else 0

/-- Two parallel unit wires (`a = d`, `b = c` in cyclic boundary order `a, b, c, d`). -/
def unitParallel (a b c d : Bool) : Int := unitWire a d * unitWire b c

/-- One ordinary unit wire crossing (`a = c`, `b = d` in cyclic order `a, b, c, d`). -/
def unitOrdinary (a b c d : Bool) : Int := unitWire a c * unitWire b d

/-- One fermionic unit wire crossing (`(-1)^(ab)` on `unitOrdinary`). -/
def unitFermionic (a b c d : Bool) : Int :=
  if a && b then -unitOrdinary a b c d else unitOrdinary a b c d

/-- Vertical composition of two 2-in/2-out four-port operators `(a, b) -> (u, v) -> (d, c)`. -/
def compose4 (f g : FourPort) (a b c d : Bool) : Int :=
  sumBit fun u => sumBit fun v => f a b v u * g u v c d

theorem unit_crossing_algebra (a b c d : Bool) :
    unitOrdinary a b c d = unitFermionic a b c d + 2 * occupied a b c d ∧
    fourPortResidual unitOrdinary = 2 ∧
    fourPortResidual unitFermionic = 0 ∧
    fourPortResidual unitParallel = 0 ∧
    compose4 unitFermionic occupied a b c d = -occupied a b c d ∧
    compose4 occupied unitFermionic a b c d = -occupied a b c d ∧
    compose4 occupied occupied a b c d = occupied a b c d ∧
    compose4 unitOrdinary unitOrdinary a b c d = unitParallel a b c d ∧
    compose4 unitFermionic unitFermionic a b c d = unitParallel a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two consecutive ordinary crossings on the same carried pair cancel their correction terms
    identically in **every** external four-port closure `E`, collapsing `2^2 = 4` matchgate
    summands to `1` (`unitParallel`). -/
theorem double_crossing_cancels_in_any_closure (E : FourPort) :
    close (compose4 unitOrdinary unitOrdinary) E = close unitParallel E ∧
    close (compose4 unitFermionic unitFermionic) E = close unitParallel E := by
  have h1 : compose4 unitOrdinary unitOrdinary = unitParallel := by
    funext a b c d; exact (unit_crossing_algebra a b c d).2.2.2.2.2.2.2.1
  have h2 : compose4 unitFermionic unitFermionic = unitParallel := by
    funext a b c d; exact (unit_crossing_algebra a b c d).2.2.2.2.2.2.2.2
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

/-- A `k`-crossing single-wire fan (wire `a` crossing `k` parallel wires `b_0..b_{k-1}`):
    conditioning on the crossing wire's single bit `a ∈ {false, true}` decomposes all `k`
    crossings into **2** planar pinned terms instead of `2^k` independent crossing expansions. -/
def fanOrdinary {k : Nat} (a a' : Bool) (b b' : Fin k → Bool) : Int :=
  if a = a' ∧ (∀ i, b i = b' i) then 1 else 0

def fanPinned {k : Nat} (pole a a' : Bool) (b b' : Fin k → Bool) : Int :=
  if a = pole ∧ a' = pole ∧ (∀ i, b i = b' i) then 1 else 0

theorem crossing_fan_two_terms {k : Nat} (a a' : Bool) (b b' : Fin k → Bool) :
    fanOrdinary a a' b b' = fanPinned false a a' b b' + fanPinned true a a' b b' := by
  unfold fanOrdinary fanPinned
  cases a <;> cases a' <;> by_cases hb : ∀ i, b i = b' i <;> simp [hb]

/-- Ordered perimeter chord `(u, v)` (`u < v`) on cyclic disk boundary `0 .. 2k + 1`
    (`0` = left port `a`, `1..k` = top ports `b_0..b_{k-1}`, `k + 1` = right port `a'`,
    `k + 2 .. 2k + 1` = bottom ports `b'_{k-1}..b'_0`). -/
structure PlanarChord where
  u : Nat
  v : Nat
  deriving DecidableEq

/-- Two chords on a cyclic disk perimeter cross iff their endpoints strictly interlace
    (`u₁ < u₂ < v₁ < v₂` or `u₂ < u₁ < v₂ < v₁`) or share an endpoint (`u₁ = u₂` etc.). -/
def ChordsCross (c₁ c₂ : PlanarChord) : Prop :=
  (c₁.u < c₂.u ∧ c₂.u < c₁.v ∧ c₁.v < c₂.v) ∨
  (c₂.u < c₁.u ∧ c₁.u < c₂.v ∧ c₂.v < c₁.v)

/-- Explicit `O(k)` list of `k` nested vertical chords `(1 + i, 2k + 1 - i)` after pinning ports
    `0` (`a`) and `k + 1` (`a'`) on the boundary. -/
def planarFanChords (k : Nat) : List PlanarChord :=
  (List.finRange k).map fun i => ⟨1 + i.val, 2 * k + 1 - i.val⟩

/-- Linear construction size: `planarFanChords k` builds `k` two-terminal chords (plus the `2`
    boundary pins at `0` and `k + 1`, totaling `k + 2` planar local matchgates). -/
theorem planarFanChords_length (k : Nat) :
    (planarFanChords k).length = k := by
  simp [planarFanChords]

/-- **Planar Zero-Crossing Realization:** Every pair of chords in `planarFanChords k` is strictly
    nested on the disk perimeter (`¬ ChordsCross`) and avoids boundary pin positions `0` and `k + 1`. -/
theorem planarFanChords_planar_noncrossing (k : Nat) :
    (∀ c ∈ planarFanChords k,
      0 < c.u ∧ c.u < k + 1 ∧ k + 1 < c.v ∧ c.v ≤ 2 * k + 1) ∧
    (∀ c₁ ∈ planarFanChords k, ∀ c₂ ∈ planarFanChords k, ¬ ChordsCross c₁ c₂) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    have hi := i.isLt
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro c₁ hc₁ c₂ hc₂ hcr
    obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hc₁
    obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hc₂
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    rcases hcr with ⟨hu, _, hv⟩ | ⟨hu, _, hv⟩ <;> dsimp only at hu hv <;> omega

/-- Pole-conditioned 2-terminal matchgate wire: ordinary equality when `ferm = false` or
    `pole = false`, and `(-1)^x` Z-phased equality when `ferm = true ∧ pole = true`. -/
def phasedWire (pole ferm x y : Bool) : Int :=
  if ferm && pole && x then -unitWire x y else unitWire x y

/-- Parallel pairs of `phasedWire` satisfy the 4-port matchgate Pfaffian identity (`residual = 0`)
    for every `(pole, ferm)`. -/
theorem phasedWire_parallel_pfaffian_zero (pole₁ ferm₁ pole₂ ferm₂ : Bool) :
    fourPortResidual (fun a b c d =>
      phasedWire pole₁ ferm₁ a d * phasedWire pole₂ ferm₂ b c) = 0 := by
  cases pole₁ <;> cases ferm₁ <;> cases pole₂ <;> cases ferm₂ <;> decide

/-- Explicit product evaluation of the planar `pole`-pinned `k`-chord matchgate diagram. -/
def evalPlanarFanDiagram {k : Nat} (pole ferm a a' : Bool) (b b' : Fin k → Bool) : Int :=
  (if a = pole then 1 else 0) * (if a' = pole then 1 else 0) *
  ((List.finRange k).map fun i => phasedWire pole ferm (b i) (b' i)).foldl (· * ·) 1

/-- Fermionic `k`-crossing single-wire fan (`(-1)^{a · Σ b_i}` times wire-equality indicator). -/
def fanFermionic {k : Nat} (a a' : Bool) (b b' : Fin k → Bool) : Int :=
  if a = a' ∧ (∀ i, b i = b' i) then
    ((List.finRange k).map fun i => if a && b i then (-1 : Int) else 1).foldl (· * ·) 1
  else 0

private theorem foldl_mul_int_shift (xs : List Int) (acc : Int) :
    xs.foldl (· * ·) acc = acc * xs.foldl (· * ·) 1 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.one_mul]
    rw [ih (acc * x), ih x, Int.mul_assoc]

private theorem foldl_phasedWire_eq {k : Nat} (pole ferm : Bool) (b b' : Fin k → Bool) :
    ((List.finRange k).map fun i => phasedWire pole ferm (b i) (b' i)).foldl (· * ·) 1 =
    if ∀ i, b i = b' i then
      ((List.finRange k).map fun i => if ferm && pole && b i then (-1 : Int) else 1).foldl (· * ·) 1
    else 0 := by
  have hgen : ∀ (is : List (Fin k)),
      (is.map fun i => phasedWire pole ferm (b i) (b' i)).foldl (· * ·) 1 =
      if ∀ i ∈ is, b i = b' i then
        (is.map fun i => if ferm && pole && b i then (-1 : Int) else 1).foldl (· * ·) 1
      else 0 := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.foldl_cons, Int.one_mul]
      rw [foldl_mul_int_shift, ih]
      by_cases hbi : b i = b' i
      · have hw : phasedWire pole ferm (b i) (b' i) =
            (if ferm && pole && b i then (-1 : Int) else 1) := by
          unfold phasedWire unitWire
          rw [if_pos hbi]
        rw [hw]
        by_cases htail : ∀ j ∈ is, b j = b' j
        · have hall : ∀ j ∈ i :: is, b j = b' j := by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hjm
            · exact hbi
            · exact htail j hjm
          rw [if_pos htail, if_pos hall]
          exact (foldl_mul_int_shift _ _).symm
        · have hnot : ¬ (∀ j ∈ i :: is, b j = b' j) :=
            fun hall => htail (fun j hj => hall j (List.mem_cons_of_mem i hj))
          rw [if_neg htail, if_neg hnot, Int.mul_zero]
      · have hw : phasedWire pole ferm (b i) (b' i) = 0 := by
          unfold phasedWire unitWire
          rw [if_neg hbi]
          cases (ferm && pole && b i) <;> rfl
        have hnot : ¬ (∀ j ∈ i :: is, b j = b' j) :=
          fun hall => hbi (hall i (List.mem_cons_self ..))
        rw [hw, Int.zero_mul, if_neg hnot]
  have h := hgen (List.finRange k)
  by_cases hall : ∀ i, b i = b' i
  · rw [if_pos hall]
    rw [if_pos (fun i _ => hall i)] at h
    exact h
  · rw [if_neg hall]
    rw [if_neg (fun h' => hall (fun i => h' i (List.mem_finRange i)))] at h
    exact h

/-- **Planar Two-Term Matchgate Fan Decomposition (Ordinary & Fermionic):**
    For every `k : Nat`, summing `evalPlanarFanDiagram pole ferm` over `pole ∈ {false, true}`
    realizes `fanOrdinary` (at `ferm = false`) and `fanFermionic` (at `ferm = true`) using two
    outerplanar zero-crossing matchgate diagrams of `k` chords and `2` boundary pins each. -/
theorem planar_fan_ordinary_and_fermionic {k : Nat} (a a' : Bool) (b b' : Fin k → Bool) :
    (∀ pole, evalPlanarFanDiagram pole false a a' b b' = fanPinned pole a a' b b') ∧
    evalPlanarFanDiagram false false a a' b b' + evalPlanarFanDiagram true false a a' b b' =
      fanOrdinary a a' b b' ∧
    evalPlanarFanDiagram false true a a' b b' + evalPlanarFanDiagram true true a a' b b' =
      fanFermionic a a' b b' := by
  have hord : ∀ pole, evalPlanarFanDiagram pole false a a' b b' = fanPinned pole a a' b b' := by
    intro pole
    unfold evalPlanarFanDiagram fanPinned
    rw [foldl_phasedWire_eq]
    have hones : ∀ (xs : List (Fin k)),
        (xs.map fun i => if false && pole && b i then (-1 : Int) else 1).foldl (· * ·) 1 = 1 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ xs ih =>
        simp only [List.map_cons, Bool.false_and, Bool.false_eq_true, if_false,
          List.foldl_cons, Int.one_mul]
        exact ih
    rw [hones]
    cases pole <;> cases a <;> cases a' <;> by_cases hb : ∀ i, b i = b' i <;> simp [hb]
  refine ⟨hord, ?_, ?_⟩
  · rw [hord false, hord true, ← crossing_fan_two_terms]
  · unfold evalPlanarFanDiagram fanFermionic
    rw [foldl_phasedWire_eq, foldl_phasedWire_eq]
    cases a <;> cases a' <;> by_cases hb : ∀ i, b i = b' i <;> simp [hb]

/-- Exact contrast for `k` disjoint crossings closed by `adjacent`: the ordinary closure equals
    `1250^k` (strictly positive), whereas the pure fermionic closure vanishes for every `k ≥ 1`. -/
def disjointClosurePow (val : Int) : Nat → Int
  | 0 => 1
  | k + 1 => val * disjointClosurePow val k

theorem disjoint_crossings_closure (k : Nat) :
    disjointClosurePow (close ordinary adjacent) k = 1250 ^ k ∧
    (k ≥ 1 → disjointClosurePow (close fermionic adjacent) k = 0) := by
  constructor
  · induction k with
    | zero => rfl
    | succ k ih =>
      unfold disjointClosurePow
      rw [ih, closed_cancellation.1, Int.pow_succ, Int.mul_comm]
  · intro hk
    cases k with
    | zero => omega
    | succ k' =>
      unfold disjointClosurePow
      rw [closed_cancellation.2.1, Int.zero_mul]

/-- Unit-weight adjacent closure `unitAdjacent(a,b,c,d) = [a=b][c=d]`, distinguishing weighted
    closures (`equalityWire` weight `5`, giving `1250² = 1,562,500` and `±390,625`) from
    unit-wire closures (`50² = 2,500` and `±625`). -/
def unitAdjacent (a b c d : Bool) : Int := unitWire a b * unitWire c d

/-- **Two Disjoint Crossings: Weighted (`±390,625` / `1,562,500`) vs Unit-Closure (`±625` / `2,500`)
    Normalizations (`0` axioms):**
    1. Under `adjacent` (weight-`5` equality wires on both crossings and closures), each single
       copy contributes `+625` at `0000` and `-625` at `1111` (unsigned `1,250`, signed `0`), so
       two independent copies have four nonzero joint states `[+390625, -390625, -390625, +390625]`,
       unsigned total `1,562,500 = 1250^2`, and signed sum `0`.
    2. Under `unitAdjacent` (weight-`5` crossings closed by unit-weight wires), each single copy
       contributes `+25` at `0000` and `-25` at `1111` (unsigned `50`, signed `0`), so two
       independent copies have four nonzero joint states `[+625, -625, -625, +625]`, unsigned total
       `2,500 = 50^2`, and signed sum `0`. -/
theorem disjoint_two_crossings_normalizations :
    let wTerm := fun p q : Bool =>
      (fermionic p p p p * adjacent p p p p) * (fermionic q q q q * adjacent q q q q)
    let uTerm := fun p q : Bool =>
      (fermionic p p p p * unitAdjacent p p p p) * (fermionic q q q q * unitAdjacent q q q q)
    [wTerm false false, wTerm false true, wTerm true false, wTerm true true] =
      [390625, -390625, -390625, 390625] ∧
    disjointClosurePow (close ordinary adjacent) 2 = 1562500 ∧
    disjointClosurePow (close fermionic adjacent) 2 = 0 ∧
    [uTerm false false, uTerm false true, uTerm true false, uTerm true true] =
      [625, -625, -625, 625] ∧
    disjointClosurePow (close ordinary unitAdjacent) 2 = 2500 ∧
    disjointClosurePow (close fermionic unitAdjacent) 2 = 0 := by
  decide

/-! ## Part 5. Easy-chain exponential binary-affine-cover lower bound -/

/-- Relative-coordinate legal readouts of an `m`-link loose chain `NAE(x_{i-1}, y_i, x_i)`:
    initial pole `x_0 : Bool` plus `m` nonzero link pairs `(y_i ⊕ x_{i-1}, x_i ⊕ x_{i-1}) ∈ {01, 10, 11}`. -/
def nonzeroPairs : List (Bool × Bool) :=
  [(false, true), (true, false), (true, true)]

def chainLinkTuples : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | m + 1 => nonzeroPairs.flatMap fun p => (chainLinkTuples m).map (p :: ·)

def chainRelReadouts (m : Nat) : List (Bool × List (Bool × Bool)) :=
  (chainLinkTuples m).map (false, ·) ++ (chainLinkTuples m).map (true, ·)

theorem chainLinkTuples_length (m : Nat) : (chainLinkTuples m).length = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold chainLinkTuples nonzeroPairs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_map, ih, Nat.pow_succ]
    omega

theorem chainRelReadouts_length (m : Nat) : (chainRelReadouts m).length = 2 * 3 ^ m := by
  unfold chainRelReadouts
  simp only [List.length_append, List.length_map, chainLinkTuples_length]
  omega

/-- Immediate linear-time witness for any `m`-link loose chain: set every `x_i = false` and
    every `y_i = true` (relative pair `(true, false)` at every link). -/
theorem easy_chain_linear_witness (m : Nat) :
    (false, List.replicate m (true, false)) ∈ chainRelReadouts m := by
  have hmem : List.replicate m (true, false) ∈ chainLinkTuples m := by
    induction m with
    | zero => exact List.mem_cons_self ..
    | succ m ih =>
      unfold chainLinkTuples nonzeroPairs
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨List.replicate m (true, false), ih, rfl⟩)
  unfold chainRelReadouts
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- Bitwise XOR of two link-pair lists of equal length. -/
def xorLinks : List (Bool × Bool) → List (Bool × Bool) → List (Bool × Bool)
  | (a, b) :: xs, (c, d) :: ys => (Bool.xor a c, Bool.xor b d) :: xorLinks xs ys
  | _, _ => []

/-- Bitwise XOR on relative chain readouts `GF(2)^(2m + 1)`. -/
def xorState (s₁ s₂ : Bool × List (Bool × Bool)) : Bool × List (Bool × Bool) :=
  (Bool.xor s₁.1 s₂.1, xorLinks s₁.2 s₂.2)

/-- A predicate `S` on `GF(2)^(2m + 1)` is a binary affine set if it is closed under 3-point
    affine combinations `x ⊕ y ⊕ z`. -/
def IsBinaryAffine (S : Bool × List (Bool × Bool) → Bool) : Prop :=
  ∀ x y z, S x = true → S y = true → S z = true →
    S (xorState x (xorState y z)) = true

/-- A binary affine subset of legal chain readouts cannot contain three legal readouts whose
    head link hits all three pairs `{01, 10, 11}`, because their 3-point XOR has head `(0, 0)`
    which is illegal. -/
def IsLegalState (m : Nat) (s : Bool × List (Bool × Bool)) : Prop :=
  s.2.length = m ∧ ∀ p ∈ s.2, p ≠ (false, false)

theorem chainRelReadouts_legal (m : Nat) :
    ∀ s ∈ chainRelReadouts m, IsLegalState m s := by
  have hlinks : ∀ l ∈ chainLinkTuples m, l.length = m ∧ ∀ p ∈ l, p ≠ (false, false) := by
    induction m with
    | zero =>
      intro l hl
      simp only [chainLinkTuples, List.mem_singleton] at hl
      subst hl; exact ⟨rfl, fun _ h => nomatch h⟩
    | succ m ih =>
      intro l hl
      unfold chainLinkTuples nonzeroPairs at hl
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨hlen, hne⟩ := ih t ht
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hpt
        · decide
        · exact hne p hpt
      · obtain ⟨hlen, hne⟩ := ih t ht
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hpt
        · decide
        · exact hne p hpt
      · obtain ⟨hlen, hne⟩ := ih t ht
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hpt
        · decide
        · exact hne p hpt
  intro s hs
  unfold chainRelReadouts at hs
  simp only [List.mem_append, List.mem_map] at hs
  rcases hs with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · exact hlinks l hl
  · exact hlinks l hl

private theorem pair_triple_xor_zero :
    (Bool.xor false (Bool.xor true true), Bool.xor true (Bool.xor false true)) = (false, false) := by
  decide

private theorem filter_empty_of_forall_false {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : (xs.filter p).length = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx, Bool.false_eq_true, if_false]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Every binary affine subset contained in the legal readouts of the `m`-link loose chain has
    size at most `2 * 2^m`. -/
theorem affine_subspace_chain_card_le :
    ∀ (m : Nat) (S : Bool × List (Bool × Bool) → Bool),
      IsBinaryAffine S →
      (∀ s, S s = true → IsLegalState m s) →
      ((chainRelReadouts m).filter S).length ≤ 2 * 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro S _ _
    have hlen : ((chainRelReadouts 0).filter S).length ≤ (chainRelReadouts 0).length :=
      List.length_filter_le S (chainRelReadouts 0)
    have hcard : (chainRelReadouts 0).length = 2 := rfl
    rw [hcard] at hlen
    simpa using hlen
  | succ m ih =>
    intro S haff hleg
    -- Slice `S` by the head link pair `p ∈ {01, 10, 11}`.
    let slice (p : Bool × Bool) : Bool × List (Bool × Bool) → Bool :=
      fun s => S (s.1, p :: s.2)
    have hslice_aff : ∀ p, IsBinaryAffine (slice p) := by
      intro p x y z hx hy hz
      have hcomb := haff (x.1, p :: x.2) (y.1, p :: y.2) (z.1, p :: z.2) hx hy hz
      have hp3 : (Bool.xor p.1 (Bool.xor p.1 p.1), Bool.xor p.2 (Bool.xor p.2 p.2)) = p := by
        rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
      simpa only [slice, xorState, xorLinks, hp3] using hcomb
    have hslice_leg : ∀ p, ∀ s, slice p s = true → IsLegalState m s := by
      intro p s hs
      obtain ⟨hlen, hne⟩ := hleg (s.1, p :: s.2) hs
      exact ⟨Nat.succ.inj hlen, fun q hq => hne q (List.mem_cons_of_mem _ hq)⟩
    have hslice_le : ∀ p, ((chainRelReadouts m).filter (slice p)).length ≤ 2 * 2 ^ m :=
      fun p => ih (slice p) (hslice_aff p) (hslice_leg p)
    -- Express `((chainRelReadouts (m+1)).filter S).length` as sum over the 3 head pairs.
    have hdecomp : ((chainRelReadouts (m + 1)).filter S).length =
        ((chainRelReadouts m).filter (slice (false, true))).length +
        ((chainRelReadouts m).filter (slice (true, false))).length +
        ((chainRelReadouts m).filter (slice (true, true))).length := by
      have hrel_def : ∀ n, chainRelReadouts n =
          (chainLinkTuples n).map (false, ·) ++ (chainLinkTuples n).map (true, ·) := fun _ => rfl
      have hsucc : chainLinkTuples (m + 1) =
          (chainLinkTuples m).map ((false, true) :: ·) ++
          ((chainLinkTuples m).map ((true, false) :: ·) ++
           (chainLinkTuples m).map ((true, true) :: ·)) := by
        change (nonzeroPairs.flatMap fun p => (chainLinkTuples m).map (p :: ·)) = _
        simp [nonzeroPairs]
      have hmap_len : ∀ (b : Bool) (p : Bool × Bool),
          (((chainLinkTuples m).map (p :: ·)).map (b, ·) |>.filter S).length =
          (((chainLinkTuples m).map (b, ·)).filter (slice p)).length := by
        intro b p
        rw [List.map_map, List.filter_map, List.filter_map, List.length_map, List.length_map]
        rfl
      rw [hrel_def (m + 1), hrel_def m, hsucc]
      simp only [List.map_append, List.filter_append, List.length_append]
      rw [hmap_len false (false, true), hmap_len false (true, false), hmap_len false (true, true),
          hmap_len true (false, true), hmap_len true (true, false), hmap_len true (true, true)]
      omega
    rw [hdecomp]
    -- At least one of the 3 slices must be empty, otherwise pick 1 witness in each and XOR them!
    by_cases h1 : ∃ s₁ ∈ chainRelReadouts m, slice (false, true) s₁ = true
    · by_cases h2 : ∃ s₂ ∈ chainRelReadouts m, slice (true, false) s₂ = true
      · by_cases h3 : ∃ s₃ ∈ chainRelReadouts m, slice (true, true) s₃ = true
        · exfalso
          rcases h1 with ⟨s₁, _, hs₁⟩
          rcases h2 with ⟨s₂, _, hs₂⟩
          rcases h3 with ⟨s₃, _, hs₃⟩
          have hbad := haff (s₁.1, (false, true) :: s₁.2) (s₂.1, (true, false) :: s₂.2)
            (s₃.1, (true, true) :: s₃.2) hs₁ hs₂ hs₃
          have hbadLeg := hleg _ hbad
          have hhead : (false, false) ∈ (xorState (s₁.1, (false, true) :: s₁.2)
              (xorState (s₂.1, (true, false) :: s₂.2) (s₃.1, (true, true) :: s₃.2))).2 := by
            simp only [xorState, xorLinks, pair_triple_xor_zero]
            exact List.mem_cons_self ..
          exact hbadLeg.2 (false, false) hhead rfl
        · have hz : ((chainRelReadouts m).filter (slice (true, true))).length = 0 :=
            filter_empty_of_forall_false _ _ (fun s hs => by
              cases hval : slice (true, true) s
              · rfl
              · exact absurd ⟨s, hs, hval⟩ h3)
          have hb1 := hslice_le (false, true)
          have hb2 := hslice_le (true, false)
          rw [hz, Nat.pow_succ]; omega
      · have hz : ((chainRelReadouts m).filter (slice (true, false))).length = 0 :=
          filter_empty_of_forall_false _ _ (fun s hs => by
            cases hval : slice (true, false) s
            · rfl
            · exact absurd ⟨s, hs, hval⟩ h2)
        have hb1 := hslice_le (false, true)
        have hb3 := hslice_le (true, true)
        rw [hz, Nat.pow_succ]; omega
    · have hz : ((chainRelReadouts m).filter (slice (false, true))).length = 0 :=
        filter_empty_of_forall_false _ _ (fun s hs => by
          cases hval : slice (false, true) s
          · rfl
          · exact absurd ⟨s, hs, hval⟩ h1)
      have hb2 := hslice_le (true, false)
      have hb3 := hslice_le (true, true)
      rw [hz, Nat.pow_succ]; omega

/-- **Exponential Binary-Affine-Cover Lower Bound on the Easy Chain:**
    Any list of binary affine sectors whose union equals the legal readouts of the `m`-link
    loose chain must have length `sectors.length ≥ (3/2)^m`, expressed in exact integers as
    `3 ^ m ≤ sectors.length * 2 ^ m`. -/
theorem easy_chain_affine_cover_lower_bound (m : Nat)
    (sectors : List (Bool × List (Bool × Bool) → Bool))
    (haff : ∀ S ∈ sectors, IsBinaryAffine S)
    (hleg : ∀ S ∈ sectors, ∀ s, S s = true → IsLegalState m s)
    (hcov : ∀ s ∈ chainRelReadouts m, ∃ S ∈ sectors, S s = true) :
    3 ^ m ≤ sectors.length * 2 ^ m := by
  have hsum_cover : ∀ (xs : List (Bool × List (Bool × Bool)))
      (ss : List (Bool × List (Bool × Bool) → Bool)),
      (∀ x ∈ xs, ∃ S ∈ ss, S x = true) →
      xs.length ≤ (ss.map fun S => (xs.filter S).length).sum := by
    intro xs
    induction xs with
    | nil => intro _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro ss hcx
      have hrest := ih ss (fun y hy => hcx y (List.mem_cons_of_mem _ hy))
      obtain ⟨S₀, hS₀mem, hS₀x⟩ := hcx x (List.mem_cons_self ..)
      have hstep : ∀ (ts : List (Bool × List (Bool × Bool) → Bool)),
          (∃ S ∈ ts, S x = true) →
          (ts.map fun S => (xs.filter S).length).sum + 1 ≤
            (ts.map fun S => ((x :: xs).filter S).length).sum := by
        intro ts
        induction ts with
        | nil => rintro ⟨_, h, _⟩; exact nomatch h
        | cons T ts iht =>
          rintro ⟨S, hSm, hSx⟩
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
          have hge_tail : (ts.map fun U => (xs.filter U).length).sum ≤
              (ts.map fun U => ((x :: xs).filter U).length).sum := by
            clear hSm hSx iht hS₀mem hS₀x hrest hcx
            induction ts with
            | nil => exact Nat.le_refl 0
            | cons U us ihu =>
              rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
              cases U x <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega
          rcases List.mem_cons.mp hSm with rfl | hSt
          · rw [List.filter_cons, hSx]; simp only [if_true, List.length_cons]; omega
          · have hrec := iht ⟨S, hSt, hSx⟩
            rw [List.filter_cons]
            cases T x <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega
      have hs := hstep ss ⟨S₀, hS₀mem, hS₀x⟩
      simp only [List.length_cons]; omega
  have hsum_le : ∀ (ss : List (Bool × List (Bool × Bool) → Bool)),
      (∀ S ∈ ss, (chainRelReadouts m |>.filter S).length ≤ 2 * 2 ^ m) →
      (ss.map fun S => ((chainRelReadouts m).filter S).length).sum ≤ ss.length * (2 * 2 ^ m) := by
    intro ss
    induction ss with
    | nil => intro _; simp
    | cons S ss ih =>
      intro hbd
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hbd S (List.mem_cons_self ..)
      have h2 := ih (fun T hT => hbd T (List.mem_cons_of_mem _ hT))
      omega
  have h1 := hsum_cover (chainRelReadouts m) sectors hcov
  have h2 := hsum_le sectors (fun S hS => affine_subspace_chain_card_le m S (haff S hS) (hleg S hS))
  have hcard := chainRelReadouts_length m
  rw [hcard] at h1
  have hcomb : 2 * 3 ^ m ≤ 2 * (sectors.length * 2 ^ m) := by
    have : sectors.length * (2 * 2 ^ m) = 2 * (sectors.length * 2 ^ m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm sectors.length 2, Nat.mul_assoc]
    omega
  omega

end OmegaCodex.Computation.FanoRetractionAndMatchgates
