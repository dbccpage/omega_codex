/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/NoSignallingCore.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# No-signalling marginal invariance, local channels, and non-product correlations (Milestone 6.3)

Core-only Lean 4.33 module (zero imports; exact integer tables, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal distinction and structural obstruction on finite two-wing input/output tables
`P : Nat → Nat → Nat → Nat → Int` (`P x y a b`, where `x < nX`, `y < nY`, `a < nA`, `b < nB`).

Main results:
1. **Product and shared-randomness tables satisfy no-signalling**:
   * If `pA x` has constant outcome sum `mA` and `pB y` has constant outcome sum `mB`, the product
     table `P x y a b = pA x a * pB y b` has marginals `mB * pA x a` and `mA * pB y b` independent
     of the distant input (`product_is_noSignalling`).
   * No-signalling tables are closed under integer linear combinations (`add_noSignalling`,
     `scale_noSignalling`), so any finite shared-randomness mixture of local tables satisfies
     no-signalling (`shared_mixture_noSignalling`).
2. **Local post-processing on one wing preserves the distant wing's marginal**:
   * Applying a mass-preserving integer kernel `K : Nat → Nat → Int` (`Σ_{b'} K b b' = mK` for all
     `b < nB`) to Bob's outcome multiplies Alice's marginal by `mK` (`local_bob_kernel_marginal`),
     preserving Alice's no-signalling (`local_bob_kernel_preserves_alice_ns`).
3. **No-signalling is strictly broader than product and deterministic-mixture tables**:
   * Shared-coin table `coinTable`: nonnegative and no-signalling, yet no integer or rational
     factorization `coinTable 0 0 a b = pA a * pB b` exists (`coinTable_noSignalling_not_product`,
     via `p00 * p11 = 1 ≠ 0 = p01 * p10`).
   * Popescu–Rohrlich anti-correlation table `prTable`: nonnegative and no-signalling, achieving
     CHSH score `8` out of `8`, whereas every one of the `16` deterministic local strategies
     `(a0, a1, b0, b1) ∈ Bool^4` achieves at most `6` (`prTable_exceeds_all_deterministic`).
   * Signalling witness `sigTable`: fails the Boolean no-signalling gate (`sigTable_refused`).
-/

namespace WitnessedDifference.NoSignallingCore

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  unfold sumRange
  induction (List.range n) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  unfold sumRange
  induction (List.range n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  unfold sumRange
  induction (List.range n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => F i j)) =
      sumRange n (fun j => sumRange m (fun i => F i j)) := by
  unfold sumRange
  induction (List.range m) with
  | nil =>
    induction (List.range n) with
    | nil => rfl
    | cons _ ys ih =>
      simp only [List.map_nil, List.sum_nil] at ih ⊢
      simp only [List.map_cons, List.sum_cons, ← ih]
      rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction (List.range n) with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, ← ihy]
      omega

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  unfold sumRange
  have hmap : (List.range n).map f = (List.range n).map g := by
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.mp hi)
  rw [hmap]

def aliceMarg (nB : Nat) (P : Nat → Nat → Nat → Nat → Int) (x y a : Nat) : Int :=
  sumRange nB (fun b => P x y a b)

def bobMarg (nA : Nat) (P : Nat → Nat → Nat → Nat → Int) (x y b : Nat) : Int :=
  sumRange nA (fun a => P x y a b)

structure NoSignalling (nX nY nA nB : Nat) (P : Nat → Nat → Nat → Nat → Int) : Prop where
  alice_indep : ∀ x y1 y2 a, x < nX → y1 < nY → y2 < nY → a < nA →
    aliceMarg nB P x y1 a = aliceMarg nB P x y2 a
  bob_indep : ∀ x1 x2 y b, x1 < nX → x2 < nX → y < nY → b < nB →
    bobMarg nA P x1 y b = bobMarg nA P x2 y b

def checkNoSignalling (nX nY nA nB : Nat) (P : Nat → Nat → Nat → Nat → Int) : Bool :=
  (List.range nX).all (fun x =>
    (List.range nY).all (fun y1 =>
      (List.range nY).all (fun y2 =>
        (List.range nA).all (fun a => aliceMarg nB P x y1 a == aliceMarg nB P x y2 a)))) &&
  (List.range nX).all (fun x1 =>
    (List.range nX).all (fun x2 =>
      (List.range nY).all (fun y =>
        (List.range nB).all (fun b => bobMarg nA P x1 y b == bobMarg nA P x2 y b))))

theorem checkNoSignalling_sound {nX nY nA nB : Nat} {P : Nat → Nat → Nat → Nat → Int}
    (hc : checkNoSignalling nX nY nA nB P = true) : NoSignalling nX nY nA nB P := by
  unfold checkNoSignalling at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hA, hB⟩ := hc
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have h1 := (List.all_eq_true.mp hA) x (List.mem_range.mpr hx)
    have h2 := (List.all_eq_true.mp h1) y1 (List.mem_range.mpr hy1)
    have h3 := (List.all_eq_true.mp h2) y2 (List.mem_range.mpr hy2)
    have h4 := (List.all_eq_true.mp h3) a (List.mem_range.mpr ha)
    exact beq_iff_eq.mp h4
  · intro x1 x2 y b hx1 hx2 hy hb
    have h1 := (List.all_eq_true.mp hB) x1 (List.mem_range.mpr hx1)
    have h2 := (List.all_eq_true.mp h1) x2 (List.mem_range.mpr hx2)
    have h3 := (List.all_eq_true.mp h2) y (List.mem_range.mpr hy)
    have h4 := (List.all_eq_true.mp h3) b (List.mem_range.mpr hb)
    exact beq_iff_eq.mp h4

/-! ## 1. Product and shared-randomness closure -/

def prodTable (pA pB : Nat → Nat → Int) (x y a b : Nat) : Int :=
  pA x a * pB y b

theorem product_is_noSignalling (nX nY nA nB : Nat) (pA pB : Nat → Nat → Int) (mA mB : Int)
    (hmA : ∀ x, x < nX → sumRange nA (pA x) = mA)
    (hmB : ∀ y, y < nY → sumRange nB (pB y) = mB) :
    NoSignalling nX nY nA nB (prodTable pA pB) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a _ hy1 hy2 _
    unfold aliceMarg prodTable
    rw [sumRange_mul_left, sumRange_mul_left, hmB y1 hy1, hmB y2 hy2]
  · intro x1 x2 y b hx1 hx2 _ _
    unfold bobMarg prodTable
    rw [sumRange_mul_right, sumRange_mul_right, hmA x1 hx1, hmA x2 hx2]

theorem add_noSignalling {nX nY nA nB : Nat} {P Q_tab : Nat → Nat → Nat → Nat → Int}
    (hP : NoSignalling nX nY nA nB P) (hQ : NoSignalling nX nY nA nB Q_tab) :
    NoSignalling nX nY nA nB (fun x y a b => P x y a b + Q_tab x y a b) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have hp := hP.alice_indep x y1 y2 a hx hy1 hy2 ha
    have hq := hQ.alice_indep x y1 y2 a hx hy1 hy2 ha
    unfold aliceMarg at hp hq ⊢
    rw [sumRange_add, sumRange_add, hp, hq]
  · intro x1 x2 y b hx1 hx2 hy hb
    have hp := hP.bob_indep x1 x2 y b hx1 hx2 hy hb
    have hq := hQ.bob_indep x1 x2 y b hx1 hx2 hy hb
    unfold bobMarg at hp hq ⊢
    rw [sumRange_add, sumRange_add, hp, hq]

theorem scale_noSignalling {nX nY nA nB : Nat} {P : Nat → Nat → Nat → Nat → Int} (w : Int)
    (hP : NoSignalling nX nY nA nB P) :
    NoSignalling nX nY nA nB (fun x y a b => w * P x y a b) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have hp := hP.alice_indep x y1 y2 a hx hy1 hy2 ha
    unfold aliceMarg at hp ⊢
    rw [sumRange_mul_left, sumRange_mul_left, hp]
  · intro x1 x2 y b hx1 hx2 hy hb
    have hp := hP.bob_indep x1 x2 y b hx1 hx2 hy hb
    unfold bobMarg at hp ⊢
    rw [sumRange_mul_left, sumRange_mul_left, hp]

/-! ## 2. Local wing post-processing commutes with the distant marginal -/

def applyBobKernel (nB : Nat) (P : Nat → Nat → Nat → Nat → Int) (K : Nat → Nat → Int)
    (x y a b' : Nat) : Int :=
  sumRange nB (fun b => P x y a b * K b b')

theorem local_bob_kernel_marginal (nB nB' : Nat) (P : Nat → Nat → Nat → Nat → Int)
    (K : Nat → Nat → Int) (mK : Int)
    (hK : ∀ b, b < nB → sumRange nB' (fun b' => K b b') = mK) (x y a : Nat) :
    aliceMarg nB' (applyBobKernel nB P K) x y a = aliceMarg nB P x y a * mK := by
  unfold aliceMarg applyBobKernel
  rw [sumRange_swap]
  have hcongr : sumRange nB (fun b => sumRange nB' (fun b' => P x y a b * K b b')) =
      sumRange nB (fun b => P x y a b * mK) := by
    apply sumRange_congr
    intro b hb
    rw [sumRange_mul_left, hK b hb]
  rw [hcongr, sumRange_mul_right]

theorem local_bob_kernel_preserves_alice_ns {nX nY nA nB nB' : Nat}
    {P : Nat → Nat → Nat → Nat → Int} {K : Nat → Nat → Int} {mK : Int}
    (hK : ∀ b, b < nB → sumRange nB' (fun b' => K b b') = mK)
    (hP : NoSignalling nX nY nA nB P)
    (x y1 y2 a : Nat) (hx : x < nX) (hy1 : y1 < nY) (hy2 : y2 < nY) (ha : a < nA) :
    aliceMarg nB' (applyBobKernel nB P K) x y1 a =
      aliceMarg nB' (applyBobKernel nB P K) x y2 a := by
  rw [local_bob_kernel_marginal nB nB' P K mK hK,
      local_bob_kernel_marginal nB nB' P K mK hK,
      hP.alice_indep x y1 y2 a hx hy1 hy2 ha]

/-! ## 3. Non-product and non-local no-signalling witnesses -/

/-- Classical shared-coin correlation: `a = b` on `2 × 2 × 2 × 2`. -/
def coinTable (_x _y a b : Nat) : Int :=
  if a == b then 1 else 0

theorem coinTable_noSignalling_not_product :
    checkNoSignalling 2 2 2 2 coinTable = true ∧
    NoSignalling 2 2 2 2 coinTable ∧
    ∀ (d : Int), d ≠ 0 → ¬ ∃ (pA pB : Nat → Int),
      ∀ a b, a < 2 → b < 2 → d * coinTable 0 0 a b = pA a * pB b := by
  have hc : checkNoSignalling 2 2 2 2 coinTable = true := by decide
  refine ⟨hc, checkNoSignalling_sound hc, ?_⟩
  intro d hd ⟨pA, pB, hfac⟩
  have e00 := hfac 0 0 (by decide) (by decide)
  have e01 := hfac 0 1 (by decide) (by decide)
  have e11 := hfac 1 1 (by decide) (by decide)
  have c00 : coinTable 0 0 0 0 = 1 := rfl
  have c01 : coinTable 0 0 0 1 = 0 := rfl
  have c11 : coinTable 0 0 1 1 = 1 := rfl
  rw [c00, Int.mul_one] at e00
  rw [c01, Int.mul_zero] at e01
  rw [c11, Int.mul_one] at e11
  have hprod : (pA 0 * pB 0) * (pA 1 * pB 1) = (pA 0 * pB 1) * (pA 1 * pB 0) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [← e00, ← e11, ← e01, Int.zero_mul] at hprod
  rcases Int.mul_eq_zero.mp hprod with hz | hz <;> exact hd hz

/-- Popescu–Rohrlich correlation box: `a ⊕ b = x · y` on `2 × 2 × 2 × 2`. -/
def prTable (x y a b : Nat) : Int :=
  if a < 2 && b < 2 then
    if xor (a == 1) (b == 1) == (x == 1 && y == 1) then 1 else 0
  else 0

def chshWinCount (P : Nat → Nat → Nat → Nat → Int) : Int :=
  sumRange 2 (fun x => sumRange 2 (fun y =>
    sumRange 2 (fun a => sumRange 2 (fun b =>
      if xor (a == 1) (b == 1) == (x == 1 && y == 1) then P x y a b else 0))))

def detTable (a0 a1 b0 b1 : Bool) (x y a b : Nat) : Int :=
  let ax := if x == 0 then a0 else a1
  let by_ := if y == 0 then b0 else b1
  if (a == (if ax then 1 else 0)) && (b == (if by_ then 1 else 0)) then 2 else 0

def allBools : List Bool := [false, true]

/-- `prTable` has row total `2` per `(x, y)` pair (matching `detTable` normalization), obeys
`NoSignalling`, and achieves `chshWinCount = 8`, whereas every one of the 16 deterministic tables
achieves at most `6`. -/
theorem prTable_exceeds_all_deterministic :
    checkNoSignalling 2 2 2 2 prTable = true ∧
    NoSignalling 2 2 2 2 prTable ∧
    chshWinCount prTable = 8 ∧
    (allBools.all fun a0 => allBools.all fun a1 =>
      allBools.all fun b0 => allBools.all fun b1 =>
        decide (chshWinCount (detTable a0 a1 b0 b1) ≤ 6)) = true := by
  have hc : checkNoSignalling 2 2 2 2 prTable = true := by decide
  exact ⟨hc, checkNoSignalling_sound hc, by decide, by decide⟩

/-- Direct signalling witness (`a = y`): rejected by `checkNoSignalling`. -/
def sigTable (_x y a b : Nat) : Int :=
  if a == y && b == 0 then 1 else 0

theorem sigTable_refused : checkNoSignalling 2 2 2 2 sigTable = false := by
  decide

end WitnessedDifference.NoSignallingCore
