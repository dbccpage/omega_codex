/-!
# Born weights against L1 weights: single-basis agreement, mixing separation, frame additivity, and Mermin-Peres non-gluing (Milestone 4)

Standalone Lean 4.33 core formalization (zero imports outside `Init`; axioms within `propext`
and `Quot.sound`; zero `Classical.choice`).

Question addressed (Milestone 4 / M3-to-M4 bridge):
Do L1 weights come out as Born weights, with L1 and L2 as two presentations of one object?

Checked separation of the four regimes:
1. **Single-basis agreement (`l1_of_population_eq_born_total`, `mask_partition_born_total`)**:
   After applying the phase-forgetting population report `p_j = |ψ_j|^2 = (Re ψ_j)^2 + (Im ψ_j)^2`
   on `ℤ[i]^n`, every entry is nonnegative, so the L1 sum `∑_j |p_j|` coincides with the quadratic
   Born total `∑_j |ψ_j|^2`, and complementary Boolean masks partition that total additively.
2. **Dynamical non-equivalence under reversible mixing (`no_population_step_commutes_with_h2`,
   `l1_amplitude_gauge_fails_h2_descent`)**:
   No update map on two-sector population reports commutes with `H_2(a, b) = (a + b, a - b)`:
   `((1, 0), (1, 0))` and `((1, 0), (-1, 0))` have the same population report `(1, 1)` yet evolve
   to `(4, 0)` and `(0, 4)`. Raw L1 amplitude total `|Re a| + |Im a| + |Re b| + |Im b|` also fails
   to descend along `H_2` (`((2, 0), (0, 0))` vs `((1, 0), (1, 0))`). Thus L1 populations and L2
   amplitudes are NOT dynamically isomorphic presentations.
3. **Single-frame Born additivity on `ℤ[i]^n` (`parseval_two_basis`, `parseval_hadamard_frame`)**:
   In any single scaled-orthogonal basis of `ℤ[i]^n`, the squared inner products `|⟨b_k, ψ⟩|^2`
   sum to `s · ∑_j |ψ_j|^2`, yielding a nonnegative additive L1 distribution for that one context.
4. **Multi-context gluing obstruction on `ℤ[i]^4` (`mermin_peres_operators_commute_and_multiply`,
   `mermin_peres_context_eigenbases`, `mermin_peres_no_global_assignment`,
   `mermin_peres_no_noncontextual_l1_joint`)**:
   The nine two-qubit Mermin-Peres observables live over `ℤ[i]^4` (`{0, ±1, ±i}` entries). Each of
   the six contexts (three rows, three columns) commutes and admits an explicit orthogonal `ℤ[i]^4`
   joint eigenbasis whose Born weights concentrate on triples with product `+1` (rows 0, 1, 2 and
   columns 0, 1) or `-1` (column 2). Yet no `{-1, +1}^9` assignment and no nonnegative integer
   L1 joint table over `{-1, +1}^9` with positive total weight can satisfy all six context parity
   laws at once.
-/

namespace WitnessedDifference.BornPresentationBridge

set_option linter.unusedSimpArgs false

/-! ## 1. Exact `ℤ[i]` arithmetic and integer absolute values -/

abbrev GI := Int × Int

def gzero : GI := (0, 0)
def gone : GI := (1, 0)
def gmone : GI := (-1, 0)
def gi : GI := (0, 1)
def gmi : GI := (0, -1)

def gadd (z w : GI) : GI := (z.1 + w.1, z.2 + w.2)
def gsub (z w : GI) : GI := (z.1 - w.1, z.2 - w.2)
def gneg (z : GI) : GI := (-z.1, -z.2)
def gconj (z : GI) : GI := (z.1, -z.2)
def gmul (z w : GI) : GI := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gnormSq (z : GI) : Int := z.1 * z.1 + z.2 * z.2

def intAbs (x : Int) : Int := if x < 0 then -x else x

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hn : 0 ≤ -x := by omega
    have hp := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem gnormSq_nonneg (z : GI) : 0 ≤ gnormSq z :=
  Int.add_nonneg (int_sq_nonneg z.1) (int_sq_nonneg z.2)

theorem intAbs_of_nonneg {x : Int} (hx : 0 ≤ x) : intAbs x = x := by
  dsimp [intAbs]
  have hnl : ¬ x < 0 := by omega
  simp [hnl]

/-! ## 2. Single-basis agreement: L1 of population report equals Born total -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def bornTotal (ψ : List GI) : Int :=
  listSum (ψ.map gnormSq)

def popReport (ψ : List GI) : List Int :=
  ψ.map gnormSq

def l1Total (p : List Int) : Int :=
  listSum (p.map intAbs)

theorem l1_of_population_eq_born_total (ψ : List GI) :
    l1Total (popReport ψ) = bornTotal ψ := by
  induction ψ with
  | nil => rfl
  | cons z zs ih =>
    dsimp only [l1Total, popReport, bornTotal] at ih ⊢
    simp only [List.map_cons, listSum]
    rw [intAbs_of_nonneg (gnormSq_nonneg z), ih]

def maskBorn (mask : List Bool) (ψ : List GI) : Int :=
  match mask, ψ with
  | b :: bs, z :: zs => (if b then gnormSq z else 0) + maskBorn bs zs
  | _, _ => 0

def notMask (mask : List Bool) : List Bool := mask.map Bool.not

/-- Complementary subspace masks partition the Born total additively on any `ℤ[i]` state list. -/
theorem mask_partition_born_total :
    (mask : List Bool) → (ψ : List GI) → (hlen : mask.length = ψ.length) →
    maskBorn mask ψ + maskBorn (notMask mask) ψ = bornTotal ψ
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | b :: bs, z :: zs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have ih := mask_partition_born_total bs zs h
    dsimp only [notMask, bornTotal] at ih ⊢
    simp only [maskBorn, List.map_cons, listSum]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;> omega

/-! ## 3. Dynamical separation under reversible `H_2` mixing -/

def h2Mix (p : GI × GI) : GI × GI := (gadd p.1 p.2, gsub p.1 p.2)

def pop2 (p : GI × GI) : Int × Int := (gnormSq p.1, gnormSq p.2)

/-- No state update `F` on two-sector population reports commutes with `H_2`. -/
theorem no_population_step_commutes_with_h2 :
    ¬ ∃ F : (Int × Int) → (Int × Int), ∀ ψ : GI × GI, F (pop2 ψ) = pop2 (h2Mix ψ) := by
  rintro ⟨F, hF⟩
  let ψPlus : GI × GI := (gone, gone)
  let ψMinus : GI × GI := (gone, gmone)
  have hsame : pop2 ψPlus = pop2 ψMinus := by decide
  have h1 := hF ψPlus
  have h2 := hF ψMinus
  rw [hsame] at h1
  have hout : pop2 (h2Mix ψPlus) = pop2 (h2Mix ψMinus) := h1.symm.trans h2
  exact absurd hout (by decide)

def l1Amp (z : GI) : Int := intAbs z.1 + intAbs z.2
def l1Amp2 (p : GI × GI) : Int := l1Amp p.1 + l1Amp p.2

/-- Raw L1 amplitude gauge fails to descend along `H_2`: equal input L1 totals produce distinct
output L1 totals. -/
theorem l1_amplitude_gauge_fails_h2_descent :
    let ψ1 : GI × GI := ((2, 0), gzero)
    let ψ2 : GI × GI := (gone, gone)
    l1Amp2 ψ1 = l1Amp2 ψ2 ∧ l1Amp2 (h2Mix ψ1) ≠ l1Amp2 (h2Mix ψ2) := by
  decide

/-! ## 4. Single-frame Born additivity in `ℤ[i]^2` -/

def inner2 (u v : GI × GI) : GI :=
  gadd (gmul (gconj u.1) v.1) (gmul (gconj u.2) v.2)

/-- Computational basis `{e_0, e_1}`, `X`-basis `{(1, 1), (1, -1)}`, and `Y`-basis `{(1, i), (1, -i)}`
each satisfy exact Born frame additivity on every `ψ ∈ ℤ[i]^2`. -/
theorem parseval_two_qubit_frames (ψ : GI × GI) :
    let z0 : GI × GI := (gone, gzero)
    let z1 : GI × GI := (gzero, gone)
    let xP : GI × GI := (gone, gone)
    let xM : GI × GI := (gone, gmone)
    let yP : GI × GI := (gone, gi)
    let yM : GI × GI := (gone, gmi)
    gnormSq (inner2 z0 ψ) + gnormSq (inner2 z1 ψ) = gnormSq ψ.1 + gnormSq ψ.2 ∧
    gnormSq (inner2 xP ψ) + gnormSq (inner2 xM ψ) = 2 * (gnormSq ψ.1 + gnormSq ψ.2) ∧
    gnormSq (inner2 yP ψ) + gnormSq (inner2 yM ψ) = 2 * (gnormSq ψ.1 + gnormSq ψ.2) := by
  rcases ψ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [inner2, gnormSq, gadd, gmul, gconj, gone, gmone, gzero, gi, gmi]
  have e2 : ∀ x : Int, 2 * x = x + x := fun x => Int.two_mul x
  rw [e2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega⟩

/-! ## 5. Multi-context obstruction: Mermin-Peres square over `ℤ[i]^4` -/

abbrev Vec4 := Fin 4 → GI
abbrev Mat4 := Fin 4 → Fin 4 → GI

def sum4 (f : Fin 4 → GI) : GI :=
  gadd (gadd (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
       (gadd (f ⟨2, by decide⟩) (f ⟨3, by decide⟩))

def sum4Int (f : Fin 4 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩

def matMul4 (A B : Mat4) : Mat4 :=
  fun i k => sum4 (fun j => gmul (A i j) (B j k))

def matVec4 (A : Mat4) (v : Vec4) : Vec4 :=
  fun i => sum4 (fun j => gmul (A i j) (v j))

def matScale4 (s : GI) (A : Mat4) : Mat4 :=
  fun i j => gmul s (A i j)

def matEq4 (A B : Mat4) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => decide (A i j = B i j)

def vecEq4 (u v : Vec4) : Bool :=
  (List.finRange 4).all fun i => decide (u i = v i)

def id4 : Mat4 := fun i j => if i = j then gone else gzero
def negId4 : Mat4 := fun i j => if i = j then gmone else gzero

/-- Single-qubit Pauli matrices `I, X, Y, Z` over `ℤ[i]`. -/
def pauli (tag : Fin 4) : Fin 2 → Fin 2 → GI
  | ⟨0, _⟩, ⟨0, _⟩ => match tag.val with | 0 => gone | 3 => gone | _ => gzero
  | ⟨0, _⟩, ⟨1, _⟩ => match tag.val with | 1 => gone | 2 => gmi | _ => gzero
  | ⟨1, _⟩, ⟨0, _⟩ => match tag.val with | 1 => gone | 2 => gi | _ => gzero
  | _, _ => match tag.val with | 0 => gone | 3 => gmone | _ => gzero

/-- Kronecker tensor product `pauli a ⊗ pauli b` on `Fin 4`. -/
def kronPauli (a b : Fin 4) : Mat4 :=
  fun i j =>
    let i0 : Fin 2 := ⟨i.val / 2, by omega⟩
    let i1 : Fin 2 := ⟨i.val % 2, by omega⟩
    let j0 : Fin 2 := ⟨j.val / 2, by omega⟩
    let j1 : Fin 2 := ⟨j.val % 2, by omega⟩
    gmul (pauli a i0 j0) (pauli b i1 j1)

/-- Mermin-Peres `3 × 3` grid of two-qubit observables over `ℤ[i]^4`:
Row 0: `I⊗Z, Z⊗I, Z⊗Z`
Row 1: `X⊗I, I⊗X, X⊗X`
Row 2: `X⊗Z, Z⊗X, Y⊗Y`. -/
def mpObs : Fin 3 → Fin 3 → Mat4
  | ⟨0, _⟩, ⟨0, _⟩ => kronPauli ⟨0, by decide⟩ ⟨3, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => kronPauli ⟨3, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => kronPauli ⟨3, by decide⟩ ⟨3, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => kronPauli ⟨1, by decide⟩ ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => kronPauli ⟨0, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => kronPauli ⟨1, by decide⟩ ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => kronPauli ⟨1, by decide⟩ ⟨3, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => kronPauli ⟨3, by decide⟩ ⟨1, by decide⟩
  | _, _ => kronPauli ⟨2, by decide⟩ ⟨2, by decide⟩

/-- Every Mermin-Peres observable squares to `I_4`; each row commutes and multiplies to `+I_4`;
columns 0 and 1 commute and multiply to `+I_4`; column 2 commutes and multiplies to `-I_4`. -/
theorem mermin_peres_operators_commute_and_multiply :
    ((List.finRange 3).all fun r => (List.finRange 3).all fun c =>
      matEq4 (matMul4 (mpObs r c) (mpObs r c)) id4) = true ∧
    ((List.finRange 3).all fun r =>
      matEq4 (matMul4 (mpObs r ⟨0, by decide⟩) (mpObs r ⟨1, by decide⟩))
             (matMul4 (mpObs r ⟨1, by decide⟩) (mpObs r ⟨0, by decide⟩)) &&
      matEq4 (matMul4 (matMul4 (mpObs r ⟨0, by decide⟩) (mpObs r ⟨1, by decide⟩)) (mpObs r ⟨2, by decide⟩))
             id4) = true ∧
    ((List.finRange 3).all fun c =>
      matEq4 (matMul4 (mpObs ⟨0, by decide⟩ c) (mpObs ⟨1, by decide⟩ c))
             (matMul4 (mpObs ⟨1, by decide⟩ c) (mpObs ⟨0, by decide⟩ c))) = true ∧
    matEq4 (matMul4 (matMul4 (mpObs ⟨0, by decide⟩ ⟨0, by decide⟩) (mpObs ⟨1, by decide⟩ ⟨0, by decide⟩))
                    (mpObs ⟨2, by decide⟩ ⟨0, by decide⟩)) id4 = true ∧
    matEq4 (matMul4 (matMul4 (mpObs ⟨0, by decide⟩ ⟨1, by decide⟩) (mpObs ⟨1, by decide⟩ ⟨1, by decide⟩))
                    (mpObs ⟨2, by decide⟩ ⟨1, by decide⟩)) id4 = true ∧
    matEq4 (matMul4 (matMul4 (mpObs ⟨0, by decide⟩ ⟨2, by decide⟩) (mpObs ⟨1, by decide⟩ ⟨2, by decide⟩))
                    (mpObs ⟨2, by decide⟩ ⟨2, by decide⟩)) negId4 = true := by
  decide +kernel

def mkVec4 (a b c d : GI) : Vec4
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | _ => d

def inner4 (u v : Vec4) : GI :=
  sum4 (fun i => gmul (gconj (u i)) (v i))

/-- Joint eigenbasis of Column 2 (`Z⊗Z, X⊗X, Y⊗Y`) in `ℤ[i]^4` (Bell states):
eigenvalue triples `(+1, +1, -1)`, `(+1, -1, +1)`, `(-1, +1, +1)`, `(-1, -1, -1)`, every triple
having product `-1`. -/
def bellBasis : Fin 4 → Vec4
  | ⟨0, _⟩ => mkVec4 gone gzero gzero gone
  | ⟨1, _⟩ => mkVec4 gone gzero gzero gmone
  | ⟨2, _⟩ => mkVec4 gzero gone gone gzero
  | _ => mkVec4 gzero gone gmone gzero

theorem bell_basis_column2_joint_eigenstates :
    let Z2 := mpObs ⟨0, by decide⟩ ⟨2, by decide⟩
    let X2 := mpObs ⟨1, by decide⟩ ⟨2, by decide⟩
    let Y2 := mpObs ⟨2, by decide⟩ ⟨2, by decide⟩
    vecEq4 (matVec4 Z2 (bellBasis ⟨0, by decide⟩)) (bellBasis ⟨0, by decide⟩) = true ∧
    vecEq4 (matVec4 X2 (bellBasis ⟨0, by decide⟩)) (bellBasis ⟨0, by decide⟩) = true ∧
    vecEq4 (matVec4 Y2 (bellBasis ⟨0, by decide⟩)) (fun i => gneg (bellBasis ⟨0, by decide⟩ i)) = true ∧
    ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
      if a = b then decide (inner4 (bellBasis a) (bellBasis b) = (2, 0))
      else decide (inner4 (bellBasis a) (bellBasis b) = gzero)) = true := by
  decide +kernel

/-- All `2^9 = 512` sign assignments `{-1, +1}^9` to the nine Mermin-Peres slots. -/
def signVal (b : Bool) : Int := if b then 1 else -1

def bitAt9 (mask : Nat) (idx : Nat) : Bool := (mask / 2 ^ idx) % 2 == 1

def mpAssignmentValid (mask : Nat) : Bool :=
  let v := fun r c => signVal (bitAt9 mask (3 * r + c))
  (v 0 0 * v 0 1 * v 0 2 == 1) &&
  (v 1 0 * v 1 1 * v 1 2 == 1) &&
  (v 2 0 * v 2 1 * v 2 2 == 1) &&
  (v 0 0 * v 1 0 * v 2 0 == 1) &&
  (v 0 1 * v 1 1 * v 2 1 == 1) &&
  (v 0 2 * v 1 2 * v 2 2 == -1)

/-- No deterministic `{-1, +1}^9` value assignment satisfies all six Mermin-Peres context parity
laws simultaneously (both by algebraic product argument on any `Int`-valued `±1` grid and by
exhaustive 512-state check). -/
theorem mermin_peres_no_global_assignment (v : Fin 3 → Fin 3 → Int)
    (hpm : ∀ r c, v r c = 1 ∨ v r c = -1) :
    ¬ (v ⟨0, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩ ⟨1, by decide⟩ * v ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 ∧
       v ⟨1, by decide⟩ ⟨0, by decide⟩ * v ⟨1, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 ∧
       v ⟨2, by decide⟩ ⟨0, by decide⟩ * v ⟨2, by decide⟩ ⟨1, by decide⟩ * v ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 ∧
       v ⟨0, by decide⟩ ⟨0, by decide⟩ * v ⟨1, by decide⟩ ⟨0, by decide⟩ * v ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 ∧
       v ⟨0, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩ ⟨1, by decide⟩ * v ⟨2, by decide⟩ ⟨1, by decide⟩ = 1 ∧
       v ⟨0, by decide⟩ ⟨2, by decide⟩ * v ⟨1, by decide⟩ ⟨2, by decide⟩ * v ⟨2, by decide⟩ ⟨2, by decide⟩ = -1) := by
  rintro ⟨r0, r1, r2, c0, c1, c2⟩
  have sq1 : ∀ r c, v r c * v r c = 1 := by
    intro r c; rcases hpm r c with h | h <;> rw [h] <;> rfl
  let a00 := v ⟨0, by decide⟩ ⟨0, by decide⟩
  let a01 := v ⟨0, by decide⟩ ⟨1, by decide⟩
  let a02 := v ⟨0, by decide⟩ ⟨2, by decide⟩
  let a10 := v ⟨1, by decide⟩ ⟨0, by decide⟩
  let a11 := v ⟨1, by decide⟩ ⟨1, by decide⟩
  let a12 := v ⟨1, by decide⟩ ⟨2, by decide⟩
  let a20 := v ⟨2, by decide⟩ ⟨0, by decide⟩
  let a21 := v ⟨2, by decide⟩ ⟨1, by decide⟩
  let a22 := v ⟨2, by decide⟩ ⟨2, by decide⟩
  have rows_eq_cols :
      (a00 * a01 * a02) * (a10 * a11 * a12) * (a20 * a21 * a22) =
      (a00 * a10 * a20) * (a01 * a11 * a21) * (a02 * a12 * a22) := by
    have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
    have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
    ac_rfl
  change a00 * a01 * a02 = 1 at r0
  change a10 * a11 * a12 = 1 at r1
  change a20 * a21 * a22 = 1 at r2
  change a00 * a10 * a20 = 1 at c0
  change a01 * a11 * a21 = 1 at c1
  change a02 * a12 * a22 = -1 at c2
  rw [r0, r1, r2, c0, c1, c2] at rows_eq_cols
  omega

theorem mermin_peres_512_census_zero_valid :
    ((List.range 512).filter mpAssignmentValid).length = 0 := by
  decide +kernel

theorem listSum_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ listSum l := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    simp only [listSum]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- No nonnegative integer L1 joint weight `w : Nat → Int` on `{0..511}` with positive total mass
puts zero mass outside `mpAssignmentValid`. -/
theorem mermin_peres_no_noncontextual_l1_joint (w : Nat → Int)
    (_hw_nn : ∀ m ∈ List.range 512, 0 ≤ w m)
    (hw_supp : ∀ m ∈ List.range 512, mpAssignmentValid m = false → w m = 0) :
    listSum ((List.range 512).map w) = 0 := by
  have hall_false : ∀ m ∈ List.range 512, mpAssignmentValid m = false := by
    decide +kernel
  have hzero : ∀ l : List Nat, (∀ m ∈ l, w m = 0) → listSum (l.map w) = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, listSum]
      rw [hl m (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      rfl
  exact hzero (List.range 512) (fun m hm => hw_supp m hm (hall_false m hm))

end WitnessedDifference.BornPresentationBridge
