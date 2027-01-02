/-
  ANA-301 Upgrade Module 1: Abstract Cone Exhaustion (`OP-EXH`)
  Toolchain: leanprover/lean4:v4.35.0 (Lean 4 core ONLY; no Mathlib/Batteries).

  Scope fence:
  - Formalized here (pure algebra & finite matrix arithmetic):
      * Minimal `RatModule`, `PointedConvexCone`, `LinearOp`, and finite-sum API over `Fin p`.
      * Abstract Cone-Exhaustion Theorem (`abstract_cone_exhaustion`) with object-dependent
        mixed-term exhaustion and terminal cone domination.
      * Concrete 4×4 `Rat` PSD-cone instantiation (`SymMat4`, `psdCone4`) and verified
        indefinite-to-positive exhaustion witness (`S`, `N0`, `M0`, `L(X) = Sᵀ X S`, `R0`, `U2`).
  - Explicitly OUTSIDE scope of Lean 4 core:
      * Elliptic regularity (`C⁴ → C^ω`), holomorphic identity/Wirtinger polarization,
        analytic polynomial identity theorem, and Divergence–Euler ball integration over `ℝ^d`.
-/

namespace ANA301.ConeExhaustion

/-- Minimal `ℚ`-vector space structure over an ambient type `A` (Lean 4 core only). -/
structure RatModule (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  smul : Rat → A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  zero_add : ∀ x : A, add zero x = x
  add_zero : ∀ x : A, add x zero = x
  add_neg_cancel : ∀ x : A, add x (neg x) = zero
  smul_add : ∀ (c : Rat) (x y : A), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (c d : Rat) (x : A), smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ (c d : Rat) (x : A), smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x : A, smul 1 x = x
  zero_smul : ∀ x : A, smul 0 x = zero
  smul_zero : ∀ c : Rat, smul c zero = zero

/-- Derived subtraction and cancellation helpers for `RatModule`. -/
def RatModule.sub {A : Type} (M : RatModule A) (x y : A) : A :=
  M.add x (M.neg y)

theorem RatModule.neg_add_cancel {A : Type} (M : RatModule A) (x : A) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg_cancel]

theorem RatModule.neg_eq_of_add_eq_zero {A : Type} (M : RatModule A) {x y : A}
    (h : M.add x y = M.zero) : M.neg x = y := by
  calc
    M.neg x = M.add (M.neg x) M.zero := (M.add_zero (M.neg x)).symm
    _ = M.add (M.neg x) (M.add x y) := by rw [h]
    _ = M.add (M.add (M.neg x) x) y := (M.add_assoc (M.neg x) x y).symm
    _ = M.add M.zero y := by rw [M.neg_add_cancel]
    _ = y := M.zero_add y

/-- Pointed convex cone inside a `RatModule`. -/
structure PointedConvexCone {A : Type} (M : RatModule A) where
  mem : A → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y : A}, mem x → mem y → mem (M.add x y)
  smul_mem : ∀ {c : Rat} {x : A}, (0 : Rat) ≤ c → mem x → mem (M.smul c x)
  pointed : ∀ {x : A}, mem x → mem (M.neg x) → x = M.zero

/-- `ℚ`-linear endomorphism of a `RatModule`. -/
structure LinearOp {A : Type} (M : RatModule A) where
  fn : A → A
  map_zero : fn M.zero = M.zero
  map_add : ∀ x y : A, fn (M.add x y) = M.add (fn x) (fn y)
  map_smul : ∀ (c : Rat) (x : A), fn (M.smul c x) = M.smul c (fn x)

/-- Iterate a linear operator `k` times. -/
def iterOp {A : Type} {M : RatModule A} (L : LinearOp M) : Nat → A → A
  | 0, x => x
  | k + 1, x => L.fn (iterOp L k x)

theorem iterOp_zero {A : Type} {M : RatModule A} (L : LinearOp M) :
    ∀ k : Nat, iterOp L k M.zero = M.zero
  | 0 => rfl
  | k + 1 => by
      simp [iterOp, iterOp_zero L k, L.map_zero]

/-! ### Finite sums over `Fin n` (zero external dependencies) -/

def finSum {A : Type} (M : RatModule A) : {n : Nat} → (Fin n → A) → A
  | 0, _ => M.zero
  | n + 1, f => M.add (finSum M (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def finSumRat : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSumRat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_congr {A : Type} (M : RatModule A) :
    ∀ {n : Nat} {f g : Fin n → A}, (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr M (fun i : Fin n => h i.castSucc), h (Fin.last n)]

theorem finSum_zero {A : Type} (M : RatModule A) :
    ∀ {n : Nat}, finSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by
      simp only [finSum]
      rw [finSum_zero M, M.zero_add]

theorem finSum_add {A : Type} (M : RatModule A) :
    ∀ {n : Nat} (f g : Fin n → A),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add M (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)]
      let s1 := finSum M (fun i : Fin n => f i.castSucc)
      let s2 := finSum M (fun i : Fin n => g i.castSucc)
      let t1 := f (Fin.last n)
      let t2 := g (Fin.last n)
      calc
        M.add (M.add s1 s2) (M.add t1 t2)
            = M.add s1 (M.add s2 (M.add t1 t2)) := M.add_assoc s1 s2 (M.add t1 t2)
        _ = M.add s1 (M.add (M.add s2 t1) t2) := by rw [M.add_assoc s2 t1 t2]
        _ = M.add s1 (M.add (M.add t1 s2) t2) := by rw [M.add_comm s2 t1]
        _ = M.add s1 (M.add t1 (M.add s2 t2)) := by rw [M.add_assoc t1 s2 t2]
        _ = M.add (M.add s1 t1) (M.add s2 t2) := (M.add_assoc s1 t1 (M.add s2 t2)).symm

theorem finSum_smul {A : Type} (M : RatModule A) :
    ∀ {n : Nat} (c : Rat) (f : Fin n → A),
      M.smul c (finSum M f) = finSum M (fun i => M.smul c (f i))
  | 0, c, _ => M.smul_zero c
  | n + 1, c, f => by
      simp only [finSum]
      rw [M.smul_add, finSum_smul M c (fun i : Fin n => f i.castSucc)]

theorem finSumRat_smul_right {A : Type} (M : RatModule A) :
    ∀ {n : Nat} (f : Fin n → Rat) (x : A),
      M.smul (finSumRat f) x = finSum M (fun i => M.smul (f i) x)
  | 0, _, x => M.zero_smul x
  | n + 1, f, x => by
      simp only [finSumRat, finSum]
      rw [M.add_smul, finSumRat_smul_right M (fun i : Fin n => f i.castSucc) x]

theorem finSum_map_linear {A : Type} {M : RatModule A} (L : LinearOp M) :
    ∀ {n : Nat} (f : Fin n → A),
      L.fn (finSum M f) = finSum M (fun i => L.fn (f i))
  | 0, _ => L.map_zero
  | n + 1, f => by
      simp only [finSum]
      rw [L.map_add, finSum_map_linear L (fun i : Fin n => f i.castSucc)]

theorem finSum_comm {A : Type} (M : RatModule A) :
    ∀ {m n : Nat} (F : Fin m → Fin n → A),
      finSum M (fun i => finSum M (fun j => F i j)) =
      finSum M (fun j => finSum M (fun i => F i j))
  | 0, n, _ => (finSum_zero M (n := n)).symm
  | m + 1, n, F => by
      simp only [finSum]
      rw [finSum_comm M (fun (i : Fin m) (j : Fin n) => F i.castSucc j)]
      rw [← finSum_add M]

theorem finSum_mem {A : Type} {M : RatModule A} (C : PointedConvexCone M) :
    ∀ {n : Nat} {f : Fin n → A}, (∀ i, C.mem (f i)) → C.mem (finSum M f)
  | 0, _, _ => C.zero_mem
  | n + 1, f, hf => by
      simp only [finSum]
      exact C.add_mem (finSum_mem C (fun i : Fin n => hf i.castSucc)) (hf (Fin.last n))

theorem finSum_split_at {A : Type} (M : RatModule A) :
    ∀ {n : Nat} (f : Fin n → A) (i0 : Fin n),
      finSum M f = M.add (f i0) (finSum M (fun i => if i = i0 then M.zero else f i))
  | 0, _, i0 => Fin.elim0 i0
  | n + 1, f, i0 => by
      refine Fin.lastCases ?_ ?_ i0
      · simp only [finSum, ite_true, M.add_zero]
        have hcast : ∀ i : Fin n,
            (if i.castSucc = Fin.last n then M.zero else f i.castSucc) = f i.castSucc := by
          intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro h
            have hval : i.val = n := congrArg Fin.val h
            exact Nat.ne_of_lt i.isLt hval
          simp [hne]
        rw [finSum_congr M hcast, M.add_comm]
      · intro j0
        simp only [finSum]
        have hne_last : Fin.last n ≠ j0.castSucc := by
          intro h
          have hval : n = j0.val := congrArg Fin.val h
          exact Nat.ne_of_lt j0.isLt hval.symm
        simp only [hne_last, ↓reduceIte]
        have ih := finSum_split_at M (fun i : Fin n => f i.castSucc) j0
        have hcast_eq : ∀ i : Fin n,
            (if i = j0 then M.zero else f i.castSucc) =
            (if i.castSucc = j0.castSucc then M.zero else f i.castSucc) := by
          intro i
          by_cases h : i = j0
          · subst h; simp
          · have h' : i.castSucc ≠ j0.castSucc := by
              intro hc
              exact h (Fin.ext (by simpa using congrArg Fin.val hc))
            simp [h, h']
        rw [ih, finSum_congr M hcast_eq, M.add_assoc]

/-! ### Abstract Cone-Exhaustion Theorem (`OP-EXH`) -/

/-- Apply `Amatᵀ` to a coefficient vector `c : Fin p → Rat`. -/
def applyTranspose {p : Nat} (Amat : Fin p → Fin p → Rat) (c : Fin p → Rat) : Fin p → Rat :=
  fun j => finSumRat (fun i => c i * Amat i j)

/-- Iterate `Amatᵀ` `k` times on `c`. -/
def iterTranspose {p : Nat} (Amat : Fin p → Fin p → Rat) : Nat → (Fin p → Rat) → (Fin p → Rat)
  | 0, c => c
  | k + 1, c => applyTranspose Amat (iterTranspose Amat k c)

/-- Single-step linear transport of `∑_i c_i • X_r(i)`. -/
theorem transport_step {A : Type} {M : RatModule A} {p : Nat}
    (L : LinearOp M)
    (X : Nat → Fin p → A)
    (Amat : Fin p → Fin p → Rat)
    (hTrans : ∀ (r : Nat) (i : Fin p),
      L.fn (X r i) = finSum M (fun j => M.smul (Amat i j) (X (r + 1) j)))
    (r : Nat) (c : Fin p → Rat) :
    L.fn (finSum M (fun i => M.smul (c i) (X r i))) =
    finSum M (fun j => M.smul (applyTranspose Amat c j) (X (r + 1) j)) := by
  rw [finSum_map_linear L]
  have h1 : finSum M (fun i => L.fn (M.smul (c i) (X r i))) =
            finSum M (fun i => finSum M (fun j => M.smul (c i * Amat i j) (X (r + 1) j))) := by
    apply finSum_congr M
    intro i
    rw [L.map_smul, hTrans r i, finSum_smul M]
    apply finSum_congr M
    intro j
    rw [M.mul_smul]
  rw [h1, finSum_comm M]
  apply finSum_congr M
  intro j
  rw [applyTranspose, finSumRat_smul_right M]

/-- Iterated transport lemma: `L^k (∑_i c_i • X_0(i)) = ∑_i ((Aᵀ)^k c)_i • X_k(i)`. -/
theorem transport_iter {A : Type} {M : RatModule A} {p : Nat}
    (L : LinearOp M)
    (X : Nat → Fin p → A)
    (Amat : Fin p → Fin p → Rat)
    (hTrans : ∀ (r : Nat) (i : Fin p),
      L.fn (X r i) = finSum M (fun j => M.smul (Amat i j) (X (r + 1) j)))
    (c : Fin p → Rat) :
    ∀ k : Nat,
      iterOp L k (finSum M (fun i => M.smul (c i) (X 0 i))) =
      finSum M (fun j => M.smul (iterTranspose Amat k c j) (X k j))
  | 0 => rfl
  | k + 1 => by
      simp only [iterOp, iterTranspose]
      rw [transport_iter L X Amat hTrans c k]
      exact transport_step L X Amat hTrans k (iterTranspose Amat k c)

/-- Helper: positive `Rat` implies nonzero (core-safe). -/
private theorem rat_ne_zero_of_pos {q : Rat} (hq : (0 : Rat) < q) : q ≠ 0 := by
  intro h
  subst h
  exact absurd hq (by decide)

/-- Helper: if `q > 0` and `q • x = 0`, then `x = 0`. -/
private theorem smul_eq_zero_cancel {A : Type} (M : RatModule A) {q : Rat} {x : A}
    (hq : (0 : Rat) < q) (hx : M.smul q x = M.zero) : x = M.zero := by
  have hne : q ≠ 0 := rat_ne_zero_of_pos hq
  have hinv : q⁻¹ * q = 1 := Rat.inv_mul_cancel q hne
  calc
    x = M.smul 1 x := (M.one_smul x).symm
    _ = M.smul (q⁻¹ * q) x := by rw [hinv]
    _ = M.smul q⁻¹ (M.smul q x) := M.mul_smul q⁻¹ q x
    _ = M.smul q⁻¹ M.zero := by rw [hx]
    _ = M.zero := M.smul_zero q⁻¹

/-- **Abstract Cone-Exhaustion Theorem (`OP-EXH`)**:
    Under a linear shift-transition `L(X_r(i)) = ∑_j Amat_{ij} • X_{r+1}(j)`,
    initial vanishing `∑_i c_i • X_0(i) = 0`, finite mixed-term exhaustion at `kStar`,
    and terminal cone domination by nonnegative `cTilde`, every cone observable `X_{kStar}(i0)`
    with `cTilde i0 > 0` vanishes. -/
theorem abstract_cone_exhaustion {A : Type} {M : RatModule A} {p : Nat}
    (C : PointedConvexCone M)
    (L : LinearOp M)
    (X : Nat → Fin p → A)
    (isPos : Fin p → Bool)
    (Amat : Fin p → Fin p → Rat)
    (c : Fin p → Rat)
    (kStar : Nat)
    (cTilde : Fin p → Rat)
    (hPosMem : ∀ (r : Nat) (i : Fin p), isPos i = true → C.mem (X r i))
    (hTrans : ∀ (r : Nat) (i : Fin p),
      L.fn (X r i) = finSum M (fun j => M.smul (Amat i j) (X (r + 1) j)))
    (hInit : finSum M (fun i => M.smul (c i) (X 0 i)) = M.zero)
    (hExh : ∀ i : Fin p, isPos i = false → X kStar i = M.zero)
    (hcTildeNN : ∀ i : Fin p, isPos i = true → (0 : Rat) ≤ cTilde i)
    (hDom : C.mem (M.sub
      (finSum M (fun i => if isPos i then M.smul (iterTranspose Amat kStar c i) (X kStar i) else M.zero))
      (finSum M (fun i => if isPos i then M.smul (cTilde i) (X kStar i) else M.zero)))) :
    ∀ i0 : Fin p, isPos i0 = true → (0 : Rat) < cTilde i0 → X kStar i0 = M.zero := by
  let cK := iterTranspose Amat kStar c
  have hStageZero : finSum M (fun i => M.smul (cK i) (X kStar i)) = M.zero := by
    have htr := transport_iter L X Amat hTrans c kStar
    rw [hInit, iterOp_zero L kStar] at htr
    exact htr.symm
  have hPosSumZero :
      finSum M (fun i => if isPos i then M.smul (cK i) (X kStar i) else M.zero) = M.zero := by
    calc
      finSum M (fun i => if isPos i then M.smul (cK i) (X kStar i) else M.zero)
          = finSum M (fun i => M.smul (cK i) (X kStar i)) := by
            apply finSum_congr M
            intro i
            cases hpi : isPos i with
            | true => rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hExh i hpi, M.smul_zero]
      _ = M.zero := hStageZero
  let fTilde : Fin p → A := fun i => if isPos i then M.smul (cTilde i) (X kStar i) else M.zero
  let S : A := finSum M fTilde
  have hfTildeMem : ∀ i : Fin p, C.mem (fTilde i) := by
    intro i
    dsimp [fTilde]
    cases hpi : isPos i with
    | false => exact C.zero_mem
    | true =>
        simp only [↓reduceIte]
        exact C.smul_mem (hcTildeNN i hpi) (hPosMem kStar i hpi)
  have hSMem : C.mem S := finSum_mem C hfTildeMem
  have hNegSMem : C.mem (M.neg S) := by
    have hDom' : C.mem (M.add M.zero (M.neg S)) := by
      dsimp only [cK] at hPosSumZero
      simpa [RatModule.sub, hPosSumZero, S, fTilde] using hDom
    rwa [M.zero_add] at hDom'
  have hSZero : S = M.zero := C.pointed hSMem hNegSMem
  intro i0 hi0Pos hi0Gt
  have hSplit : S = M.add (fTilde i0) (finSum M (fun i => if i = i0 then M.zero else fTilde i)) :=
    finSum_split_at M fTilde i0
  rw [hSZero] at hSplit
  let rest := finSum M (fun i => if i = i0 then M.zero else fTilde i)
  have hRestMem : C.mem rest := by
    apply finSum_mem C
    intro i
    by_cases h : i = i0
    · simp [h, C.zero_mem]
    · simp [h, hfTildeMem i]
  have hNegTerm : M.neg (fTilde i0) = rest :=
    M.neg_eq_of_add_eq_zero hSplit.symm
  have hTermZero : fTilde i0 = M.zero :=
    C.pointed (hfTildeMem i0) (hNegTerm ▸ hRestMem)
  have hSmulZero : M.smul (cTilde i0) (X kStar i0) = M.zero := by
    simpa [fTilde, hi0Pos] using hTermZero
  exact smul_eq_zero_cancel M hi0Gt hSmulZero

/-! ### Concrete 4×4 `Rat` PSD-Cone Matrix Instantiation -/

abbrev Vec4 := Fin 4 → Rat
abbrev Mat4 := Fin 4 → Fin 4 → Rat

def zeroMat4 : Mat4 := fun _ _ => 0

def matAdd4 (X Y : Mat4) : Mat4 := fun i j => X i j + Y i j
def matNeg4 (X : Mat4) : Mat4 := fun i j => -X i j
def matSub4 (X Y : Mat4) : Mat4 := fun i j => X i j - Y i j
def matScale4 (c : Rat) (X : Mat4) : Mat4 := fun i j => c * X i j
def matTranspose4 (X : Mat4) : Mat4 := fun i j => X j i

def matMul4 (X Y : Mat4) : Mat4 :=
  fun i j => finSumRat (fun k : Fin 4 => X i k * Y k j)

def matPow4 (X : Mat4) : Nat → Mat4
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => matMul4 (matPow4 X k) X

def quadForm4 (X : Mat4) (v : Vec4) : Rat :=
  finSumRat (fun i : Fin 4 => finSumRat (fun j : Fin 4 => v i * X i j * v j))

def isSym4 (X : Mat4) : Prop := ∀ i j : Fin 4, X i j = X j i
def isPSD4 (X : Mat4) : Prop := ∀ v : Vec4, (0 : Rat) ≤ quadForm4 X v

/-- Concrete nilpotent shift `S` and matrices `N0`, `M0`. -/
def S4 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 2 => 1
  | 2, 3 => 1
  | _, _ => 0

def N0_4 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1
  | 1, 2 => 2
  | 2, 2 => -1
  | _, _ => 0

def M0_4 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => 2  | 0, 2 => 3  | 0, 3 => 4
  | 1, 0 => 0  | 1, 1 => -1 | 1, 2 => 2  | 1, 3 => 1
  | 2, 0 => 3  | 2, 1 => 0  | 2, 2 => 1  | 2, 3 => -2
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => 0  | 3, 3 => 1
  | _, _ => 0

/-- Congruence operator `L(X) = Sᵀ X S`. -/
def L4 (X : Mat4) : Mat4 := matMul4 (matTranspose4 S4) (matMul4 X S4)

/-- Sequences `N_r = N0 * S^r`, `M_r = M0 * S^r - r * N0 * S^r`, and `U_r, T_r, W_r`. -/
def Nseq4 (r : Nat) : Mat4 := matMul4 N0_4 (matPow4 S4 r)

def Mseq4 (r : Nat) : Mat4 :=
  matSub4 (matMul4 M0_4 (matPow4 S4 r)) (matScale4 (r : Rat) (Nseq4 r))

def U4 (r : Nat) : Mat4 := matMul4 (matTranspose4 (Mseq4 r)) (Mseq4 r)
def T4 (r : Nat) : Mat4 :=
  matAdd4 (matMul4 (matTranspose4 (Mseq4 r)) (Nseq4 r))
          (matMul4 (matTranspose4 (Nseq4 r)) (Mseq4 r))
def W4 (r : Nat) : Mat4 := matMul4 (matTranspose4 (Nseq4 r)) (Nseq4 r)

/-- Indefinite initial obstruction `R0 = 10 T_0 + U_0 + W_0`. -/
def R0_4 : Mat4 := matAdd4 (matAdd4 (matScale4 10 (T4 0)) (U4 0)) (W4 0)

/-- Exact recurrence verification for `r = 0, 1, 2` via `decide`. -/
theorem L4_U4_rec : ∀ r : Fin 3,
    L4 (U4 r.val) = matAdd4 (matAdd4 (U4 (r.val + 1)) (T4 (r.val + 1))) (W4 (r.val + 1)) := by
  intro r
  funext i j
  revert r i j
  decide +kernel

theorem L4_T4_rec : ∀ r : Fin 3,
    L4 (T4 r.val) = matAdd4 (T4 (r.val + 1)) (matScale4 2 (W4 (r.val + 1))) := by
  intro r
  funext i j
  revert r i j
  decide +kernel

theorem L4_W4_rec : ∀ r : Fin 3,
    L4 (W4 r.val) = W4 (r.val + 1) := by
  intro r
  funext i j
  revert r i j
  decide +kernel

/-- Exhaustion at `k = 2`: `T_2 = 0` and `W_2 = 0`. -/
theorem T4_two_eq_zero : T4 2 = zeroMat4 := by
  funext i j; revert i j; decide +kernel

theorem W4_two_eq_zero : W4 2 = zeroMat4 := by
  funext i j; revert i j; decide +kernel

/-- Terminal certificate: `L²(10 T_0 + U_0 + W_0) = U_2 ≠ 0`. -/
theorem L4_sq_R0_eq_U2 : L4 (L4 R0_4) = U4 2 := by
  funext i j; revert i j; decide +kernel

theorem U4_two_ne_zero : U4 2 ≠ zeroMat4 := by
  intro h
  have h22 : U4 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = zeroMat4 ⟨2, by decide⟩ ⟨2, by decide⟩ :=
    congrFun (congrFun h ⟨2, by decide⟩) ⟨2, by decide⟩
  exact absurd h22 (by decide +kernel)

/-- Explicit negative-value witness proving `R0 = 10 T_0 + U_0 + W_0` is indefinite before exhaustion:
    `vNeg = (0, 0, -1, 1)` gives `vNegᵀ R0 vNeg = -22 < 0`. -/
def vNeg4 : Vec4 := fun i =>
  match i.val with
  | 2 => -1
  | 3 => 1
  | _ => 0

theorem R0_4_indefinite_neg_witness : quadForm4 R0_4 vNeg4 = -22 ∧ quadForm4 R0_4 vNeg4 < 0 := by
  decide +kernel

/-- Positive-value witness `vPos = (1, 0, 0, 0)` gives `vPosᵀ R0 vPos = 11 > 0`. -/
def vPos4 : Vec4 := fun i =>
  match i.val with
  | 0 => 1
  | _ => 0

theorem R0_4_indefinite_pos_witness : quadForm4 R0_4 vPos4 = 11 ∧ 0 < quadForm4 R0_4 vPos4 := by
  decide +kernel

end ANA301.ConeExhaustion
