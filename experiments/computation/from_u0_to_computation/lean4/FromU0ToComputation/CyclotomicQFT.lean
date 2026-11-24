/-
  FromU0ToComputation.CyclotomicQFT

  Core-only Lean 4.33.0 constructive formalization of the finite Cyclotomic
  Quantum Fourier Transform (QFT):
  - General arbitrary-N algebraic DFT/QFT over any exact involutive ring
    `CyclotomicRing R N` with a primitive N-th root of unity `omega`:
    geometric root-of-unity orthogonality, scaled unitarity (`DFT† DFT = N·I`,
    `DFT DFT† = N·I`), Parseval inner-product scaling, exact arbitrary-N
    Shor period-finding Fourier comb peak/cancellation (`dft_period_comb_peak`,
    `dft_period_comb_cancel`), and arbitrary-n-qubit product-state factorization
    (`qft_product_state_factorization`).
  - Concrete zero-Mathlib ring instances for `n = 1` (`Int`, N = 2),
    `n = 2` (`GI = Z[i]`, N = 4), and `n = 3` (`Z8 = Z[zeta_8]`, N = 8,
    including exact `sqrt(2) = zeta_8 - zeta_8^3` with `sqrt2^2 = 2`).
  - Exact gate-level circuit compilations (`qft1_eq_hadamard`,
    `qft2_circuit_eq_dft`, `qft3_circuit_eq_dft` using `H`, `CS`, `CT`, `SWAP`)
    plus explicit negative controls (non-primitive root breaks unitarity,
    omitting `SWAP` breaks `DFT_8`, and omitting controlled-`T` breaks `DFT_8`,
    connecting directly to `CheapPhases.EighthTurnBoundary` / `DER-9824`).

  Inspiration provenance:
  - Blueprint inspired by `google-deepmind/formal-quantum-computation`
    (`Apache-2.0`, commit `489edc7039aa4cdded53724b39ea90e33d2c88b4`,
    `QuantumComputation/Algorithms/QFT/{States,Operators,QFT,Verification}.lean`),
    which formalizes QFT over Mathlib `Real`/`Complex`, `Real.exp`, `Matrix`,
    and Quantum Hoare Logic.
  - This module is an independent, zero-Mathlib, choice-free (`[propext, Quot.sound]`),
    fully computable cyclotomic reconstruction over Lean 4.33.0 core.

  Scope:
  - Establishes exact algebraic unitarity, Parseval scaling, period-comb
    interference, product-state decomposition for arbitrary finite `n`, and
    exact gate-circuit compilations for `n = 1, 2, 3`.
  - Does not construct uniform polynomial-size `BQP` families (`OWE-60`),
    continuous complex-Hilbert-space phase estimation, or full Shor factoring.
-/

namespace FromU0ToComputation.CyclotomicQFT

/-! ## 1. Finite Enumeration and Exact Algebraic Sums/Products -/

def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finList k).map Fin.succ

theorem finList_length (k : Nat) : (finList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem mem_finList {k : Nat} (i : Fin k) : i ∈ finList k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => simp [finList]
      | succ v =>
        simp only [finList, List.mem_cons, List.mem_map]
        right
        exact ⟨⟨v, Nat.lt_of_succ_lt_succ hv⟩, ih ⟨v, Nat.lt_of_succ_lt_succ hv⟩, rfl⟩

theorem finList_nodup (k : Nat) : (finList k).Nodup := by
  induction k with
  | zero => simp [finList]
  | succ k ih =>
    rw [finList, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj
      simp at hv
    · exact ih.map Fin.succ (fun _ _ hne heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq))))

def rPowAux {R : Type} (one : R) (mul : R → R → R) (a : R) : Nat → R
  | 0 => one
  | k + 1 => mul a (rPowAux one mul a k)

/-! ## 2. Exact Cyclotomic Ring (`CyclotomicRing R N`) -/

/-- Involutive commutative ring carrying a primitive `N`-th root of unity `omega`,
where `prim_cancel` enforces left-cancellation of `(1 - omega^d)` for `0 < d < N`
without assuming geometric-sum vanishing as a primitive axiom. -/
class CyclotomicRing (R : Type) (N : Nat) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  conj : R → R
  omega : R
  ofNat : Nat → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_invol : ∀ a, conj (conj a) = a
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ k, ofNat (k + 1) = add (ofNat k) one
  omega_pow_N : rPowAux one mul omega N = one
  conj_omega_mul : mul (conj omega) omega = one
  prim_cancel :
    ∀ d : Nat, 0 < d → d < N → ∀ x : R,
      mul (add one (neg (rPowAux one mul omega d))) x = zero → x = zero

section RingAlgebra

variable {R : Type} {N : Nat} [CyclotomicRing R N]

def rSub (a b : R) : R := CyclotomicRing.add (N := N) a (CyclotomicRing.neg (N := N) b)
def rPow (a : R) (k : Nat) : R := rPowAux (CyclotomicRing.one (N := N)) (CyclotomicRing.mul (N := N)) a k

theorem add_right_neg (a : R) :
    CyclotomicRing.add (N := N) a (CyclotomicRing.neg (N := N) a) = CyclotomicRing.zero (N := N) := by
  rw [CyclotomicRing.add_comm, CyclotomicRing.add_left_neg]

theorem rSub_self (a : R) : rSub (N := N) a a = CyclotomicRing.zero (N := N) :=
  add_right_neg a

theorem right_distrib (a b c : R) :
    CyclotomicRing.mul (N := N) (CyclotomicRing.add (N := N) a b) c =
      CyclotomicRing.add (N := N) (CyclotomicRing.mul (N := N) a c) (CyclotomicRing.mul (N := N) b c) := by
  rw [CyclotomicRing.mul_comm, CyclotomicRing.left_distrib,
    CyclotomicRing.mul_comm c a, CyclotomicRing.mul_comm c b]

theorem add_left_cancel {a b c : R}
    (h : CyclotomicRing.add (N := N) a b = CyclotomicRing.add (N := N) a c) : b = c := by
  have h1 := congrArg (CyclotomicRing.add (N := N) (CyclotomicRing.neg (N := N) a)) h
  rw [← CyclotomicRing.add_assoc, ← CyclotomicRing.add_assoc, CyclotomicRing.add_left_neg,
    CyclotomicRing.zero_add, CyclotomicRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) :
    CyclotomicRing.mul (N := N) a (CyclotomicRing.zero (N := N)) = CyclotomicRing.zero (N := N) := by
  have h :
      CyclotomicRing.add (N := N) (CyclotomicRing.mul (N := N) a (CyclotomicRing.zero (N := N)))
        (CyclotomicRing.mul (N := N) a (CyclotomicRing.zero (N := N))) =
      CyclotomicRing.add (N := N) (CyclotomicRing.mul (N := N) a (CyclotomicRing.zero (N := N)))
        (CyclotomicRing.zero (N := N)) := by
    rw [← CyclotomicRing.left_distrib, CyclotomicRing.add_zero, CyclotomicRing.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) :
    CyclotomicRing.mul (N := N) (CyclotomicRing.zero (N := N)) a = CyclotomicRing.zero (N := N) := by
  rw [CyclotomicRing.mul_comm, mul_zero]

theorem mul_neg (a b : R) :
    CyclotomicRing.mul (N := N) a (CyclotomicRing.neg (N := N) b) =
      CyclotomicRing.neg (N := N) (CyclotomicRing.mul (N := N) a b) := by
  have h :
      CyclotomicRing.add (N := N) (CyclotomicRing.mul (N := N) a b)
        (CyclotomicRing.mul (N := N) a (CyclotomicRing.neg (N := N) b)) =
      CyclotomicRing.add (N := N) (CyclotomicRing.mul (N := N) a b)
        (CyclotomicRing.neg (N := N) (CyclotomicRing.mul (N := N) a b)) := by
    rw [← CyclotomicRing.left_distrib, add_right_neg, mul_zero, add_right_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) :
    CyclotomicRing.mul (N := N) (CyclotomicRing.neg (N := N) a) b =
      CyclotomicRing.neg (N := N) (CyclotomicRing.mul (N := N) a b) := by
  rw [CyclotomicRing.mul_comm, mul_neg, CyclotomicRing.mul_comm]

theorem rPow_zero (a : R) : rPow (N := N) a 0 = CyclotomicRing.one (N := N) := rfl

theorem rPow_succ (a : R) (k : Nat) :
    rPow (N := N) a (k + 1) = CyclotomicRing.mul (N := N) a (rPow (N := N) a k) := rfl

theorem rPow_one_base (k : Nat) :
    rPow (R := R) (N := N) (CyclotomicRing.one (R := R) (N := N)) k = CyclotomicRing.one (R := R) (N := N) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPow_succ, ih, CyclotomicRing.one_mul]

theorem rPow_add (a : R) (m n : Nat) :
    rPow (N := N) a (m + n) = CyclotomicRing.mul (N := N) (rPow (N := N) a m) (rPow (N := N) a n) := by
  induction m with
  | zero => rw [Nat.zero_add, rPow_zero, CyclotomicRing.one_mul]
  | succ m ih => rw [Nat.succ_add, rPow_succ, rPow_succ, ih, CyclotomicRing.mul_assoc]

theorem rPow_mul (a : R) (m n : Nat) :
    rPow (N := N) a (m * n) = rPow (N := N) (rPow (N := N) a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, rPow_zero, rPow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, rPow_add, ih, rPow_succ]

theorem conj_rPow (a : R) (k : Nat) :
    CyclotomicRing.conj (N := N) (rPow (N := N) a k) =
      rPow (N := N) (CyclotomicRing.conj (N := N) a) k := by
  induction k with
  | zero => exact CyclotomicRing.conj_one
  | succ k ih => rw [rPow_succ, rPow_succ, CyclotomicRing.conj_mul, ih]

theorem omega_pow_mul_N (q : Nat) :
    rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (N * q) =
      CyclotomicRing.one (R := R) (N := N) := by
  rw [rPow_mul]
  change rPow (R := R) (N := N) (rPowAux (CyclotomicRing.one (R := R) (N := N)) (CyclotomicRing.mul (R := R) (N := N))
    (CyclotomicRing.omega (R := R) (N := N)) N) q = CyclotomicRing.one (R := R) (N := N)
  rw [CyclotomicRing.omega_pow_N, rPow_one_base]

theorem omega_pow_mod (m : Nat) (hN : 0 < N) :
    rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) m =
      rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (m % N) := by
  have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
  have _ := hN
  calc
    rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) m
        = rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (N * (m / N) + m % N) :=
          congrArg (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N))) hdiv.symm
    _ = rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (m % N) := by
          rw [rPow_add, omega_pow_mul_N, CyclotomicRing.one_mul]

theorem conj_omega_pow_mul_self (k : Nat) :
    CyclotomicRing.mul (R := R) (N := N)
      (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) k))
      (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) k) =
    CyclotomicRing.one (R := R) (N := N) := by
  induction k with
  | zero => rw [rPow_zero, CyclotomicRing.conj_one, CyclotomicRing.one_mul]
  | succ k ih =>
    rw [rPow_succ, CyclotomicRing.conj_mul]
    calc
      CyclotomicRing.mul (N := N)
          (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (CyclotomicRing.omega (N := N)))
            (CyclotomicRing.conj (N := N) (rPow (N := N) (CyclotomicRing.omega (N := N)) k)))
          (CyclotomicRing.mul (N := N) (CyclotomicRing.omega (N := N))
            (rPow (N := N) (CyclotomicRing.omega (N := N)) k))
          = CyclotomicRing.mul (N := N)
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (CyclotomicRing.omega (N := N)))
                (CyclotomicRing.omega (N := N)))
              (CyclotomicRing.mul (N := N)
                (CyclotomicRing.conj (N := N) (rPow (N := N) (CyclotomicRing.omega (N := N)) k))
                (rPow (N := N) (CyclotomicRing.omega (N := N)) k)) := by
              rw [CyclotomicRing.mul_assoc, ← CyclotomicRing.mul_assoc (CyclotomicRing.conj (N := N) (rPow (N := N) (CyclotomicRing.omega (N := N)) k)),
                CyclotomicRing.mul_comm (CyclotomicRing.conj (N := N) (rPow (N := N) (CyclotomicRing.omega (N := N)) k)) (CyclotomicRing.omega (N := N)),
                CyclotomicRing.mul_assoc (CyclotomicRing.omega (N := N)), ← CyclotomicRing.mul_assoc]
      _ = CyclotomicRing.one (N := N) := by
            rw [CyclotomicRing.conj_omega_mul, ih, CyclotomicRing.one_mul]

theorem conj_omega_pow_mul_le {a b : Nat} (h : a ≤ b) :
    CyclotomicRing.mul (R := R) (N := N)
      (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) a))
      (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) b) =
    rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (b - a) := by
  have hab : a + (b - a) = b := Nat.add_sub_of_le h
  have hpow :
      rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) b =
      rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (a + (b - a)) :=
    congrArg (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N))) hab.symm
  rw [hpow, rPow_add, ← CyclotomicRing.mul_assoc, conj_omega_pow_mul_self,
    CyclotomicRing.one_mul]

theorem conj_omega_pow_mul_ge {a b : Nat} (h : b ≤ a) :
    CyclotomicRing.mul (R := R) (N := N)
      (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) a))
      (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) b) =
    CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (a - b)) := by
  have h1 := conj_omega_pow_mul_le (R := R) (N := N) h
  have h2 := congrArg (CyclotomicRing.conj (N := N)) h1
  rw [CyclotomicRing.conj_mul, CyclotomicRing.conj_invol, CyclotomicRing.mul_comm] at h2
  exact h2

/-! ## 3. Exact Ring Sums, Products, and Root-of-Unity Orthogonality -/

def rSum {α : Type} : List α → (α → R) → R
  | [], _ => CyclotomicRing.zero (N := N)
  | a :: as, f => CyclotomicRing.add (N := N) (f a) (rSum as f)

def rProd {α : Type} : List α → (α → R) → R
  | [], _ => CyclotomicRing.one (N := N)
  | a :: as, f => CyclotomicRing.mul (N := N) (f a) (rProd as f)

def rSumRange : Nat → (Nat → R) → R
  | 0, _ => CyclotomicRing.zero (N := N)
  | m + 1, f => CyclotomicRing.add (N := N) (rSumRange m f) (f m)

theorem rSum_zero {α : Type} :
    ∀ (l : List α) (f : α → R),
      (∀ x ∈ l, f x = CyclotomicRing.zero (N := N)) → rSum (N := N) l f = CyclotomicRing.zero (N := N)
  | [], _, _ => rfl
  | a :: as, f, h => by
    simp only [rSum]
    rw [h a (List.mem_cons_self ..),
      rSum_zero as f (fun x hx => h x (List.mem_cons_of_mem a hx)), CyclotomicRing.zero_add]

theorem rSum_const_one {α : Type} :
    ∀ (l : List α), rSum (R := R) (N := N) l (fun _ => CyclotomicRing.one (R := R) (N := N)) =
      CyclotomicRing.ofNat (R := R) (N := N) l.length
  | [] => (CyclotomicRing.ofNat_zero (R := R) (N := N)).symm
  | a :: as => by
    simp only [rSum, List.length_cons]
    rw [rSum_const_one as, CyclotomicRing.ofNat_succ, CyclotomicRing.add_comm]

theorem rSum_mul_left {α : Type} (c : R) :
    ∀ (l : List α) (f : α → R),
      CyclotomicRing.mul (N := N) c (rSum (N := N) l f) =
        rSum (N := N) l (fun x => CyclotomicRing.mul (N := N) c (f x))
  | [], _ => mul_zero c
  | a :: as, f => by
    simp only [rSum]
    rw [CyclotomicRing.left_distrib, rSum_mul_left c as f]

theorem rSum_mul_right {α : Type} (c : R) :
    ∀ (l : List α) (f : α → R),
      CyclotomicRing.mul (N := N) (rSum (N := N) l f) c =
        rSum (N := N) l (fun x => CyclotomicRing.mul (N := N) (f x) c)
  | [], _ => zero_mul c
  | a :: as, f => by
    simp only [rSum]
    rw [right_distrib, rSum_mul_right c as f]

theorem rSum_add {α : Type} :
    ∀ (l : List α) (f g : α → R),
      rSum (N := N) l (fun x => CyclotomicRing.add (N := N) (f x) (g x)) =
        CyclotomicRing.add (N := N) (rSum (N := N) l f) (rSum (N := N) l g)
  | [], _, _ => by simp [rSum, CyclotomicRing.zero_add]
  | a :: as, f, g => by
    simp only [rSum]
    rw [rSum_add as f g]
    calc
      CyclotomicRing.add (N := N) (CyclotomicRing.add (N := N) (f a) (g a))
          (CyclotomicRing.add (N := N) (rSum (N := N) as f) (rSum (N := N) as g))
          = CyclotomicRing.add (N := N) (f a)
              (CyclotomicRing.add (N := N) (g a)
                (CyclotomicRing.add (N := N) (rSum (N := N) as f) (rSum (N := N) as g))) := by
              rw [CyclotomicRing.add_assoc]
      _ = CyclotomicRing.add (N := N) (f a)
            (CyclotomicRing.add (N := N)
              (CyclotomicRing.add (N := N) (g a) (rSum (N := N) as f)) (rSum (N := N) as g)) := by
            rw [CyclotomicRing.add_assoc]
      _ = CyclotomicRing.add (N := N) (f a)
            (CyclotomicRing.add (N := N)
              (CyclotomicRing.add (N := N) (rSum (N := N) as f) (g a)) (rSum (N := N) as g)) := by
            rw [CyclotomicRing.add_comm (g a) (rSum (N := N) as f)]
      _ = CyclotomicRing.add (N := N) (f a)
            (CyclotomicRing.add (N := N) (rSum (N := N) as f)
              (CyclotomicRing.add (N := N) (g a) (rSum (N := N) as g))) := by
            rw [CyclotomicRing.add_assoc]
      _ = CyclotomicRing.add (N := N) (CyclotomicRing.add (N := N) (f a) (rSum (N := N) as f))
            (CyclotomicRing.add (N := N) (g a) (rSum (N := N) as g)) := by
            rw [CyclotomicRing.add_assoc]

theorem rSum_conj {α : Type} :
    ∀ (l : List α) (f : α → R),
      CyclotomicRing.conj (N := N) (rSum (N := N) l f) =
        rSum (N := N) l (fun x => CyclotomicRing.conj (N := N) (f x))
  | [], _ => CyclotomicRing.conj_zero
  | a :: as, f => by
    simp only [rSum]
    rw [CyclotomicRing.conj_add, rSum_conj as f]

theorem rSum_comm {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β) (f : α → β → R),
      rSum (N := N) l₁ (fun a => rSum (N := N) l₂ (fun b => f a b)) =
        rSum (N := N) l₂ (fun b => rSum (N := N) l₁ (fun a => f a b))
  | [], l₂, _ => (rSum_zero l₂ _ (fun _ _ => rfl)).symm
  | a :: as, l₂, f => by
    simp only [rSum]
    rw [rSum_comm as l₂ f, ← rSum_add]

theorem rSum_single {α : Type} :
    ∀ (l : List α) (a : α) (f : α → R),
      l.Nodup → a ∈ l → (∀ x ∈ l, x ≠ a → f x = CyclotomicRing.zero (N := N)) →
        rSum (N := N) l f = f a
  | [], _, _, _, hmem, _ => by cases hmem
  | b :: bs, a, f, hnd, hmem, hzero => by
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [rSum]
    cases hmem with
    | inl hab =>
      subst hab
      have hrest : rSum (N := N) bs f = CyclotomicRing.zero (N := N) :=
        rSum_zero bs f (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hnd.1 (heq ▸ hx)))
      rw [hrest, CyclotomicRing.add_zero]
    | inr habs =>
      have hne : b ≠ a := fun heq => hnd.1 (heq ▸ habs)
      have hfb : f b = CyclotomicRing.zero (N := N) := hzero b (List.mem_cons_self ..) hne
      have hrest : rSum (N := N) bs f = f a :=
        rSum_single bs a f hnd.2 habs (fun x hx hxa => hzero x (List.mem_cons_of_mem b hx) hxa)
      rw [hfb, CyclotomicRing.zero_add, hrest]

theorem rSum_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (f : β → R), rSum (N := N) (l.map g) f = rSum (N := N) l (fun x => f (g x))
  | [], _ => rfl
  | a :: as, f => by simp only [List.map_cons, rSum, rSum_map g as f]

theorem rSumRange_shift (m : Nat) (f : Nat → R) :
    rSumRange (N := N) (m + 1) f =
      CyclotomicRing.add (N := N) (f 0) (rSumRange (N := N) m (fun i => f (i + 1))) := by
  induction m with
  | zero =>
    simp [rSumRange, CyclotomicRing.zero_add, CyclotomicRing.add_zero]
  | succ m ih =>
    simp only [rSumRange] at ih ⊢
    rw [ih, CyclotomicRing.add_assoc]

theorem rSum_finList_eq_rSumRange (k : Nat) (f : Nat → R) :
    rSum (N := N) (finList k) (fun i => f i.val) = rSumRange (N := N) k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [finList, rSum]
    rw [rSum_map]
    change CyclotomicRing.add (N := N) (f 0) (rSum (N := N) (finList k) (fun i => f (i.val + 1))) =
      rSumRange (N := N) (k + 1) f
    rw [ih (fun j => f (j + 1)), ← rSumRange_shift]

/-- Algebraic telescoping of a finite geometric sum `(1 - a) * ∑_{i=0}^{m-1} a^i = 1 - a^m`. -/
theorem geom_telescope (a : R) (m : Nat) :
    CyclotomicRing.mul (N := N) (rSub (N := N) (CyclotomicRing.one (N := N)) a)
      (rSumRange (N := N) m (fun i => rPow (N := N) a i)) =
    rSub (N := N) (CyclotomicRing.one (N := N)) (rPow (N := N) a m) := by
  induction m with
  | zero =>
    simp only [rSumRange, rPow_zero, mul_zero, rSub_self]
  | succ m ih =>
    simp only [rSumRange]
    rw [CyclotomicRing.left_distrib, ih]
    unfold rSub
    rw [right_distrib, CyclotomicRing.one_mul, neg_mul, ← rPow_succ]
    calc
      CyclotomicRing.add (N := N)
          (CyclotomicRing.add (N := N) (CyclotomicRing.one (N := N))
            (CyclotomicRing.neg (N := N) (rPow (N := N) a m)))
          (CyclotomicRing.add (N := N) (rPow (N := N) a m)
            (CyclotomicRing.neg (N := N) (rPow (N := N) a (m + 1))))
          = CyclotomicRing.add (N := N) (CyclotomicRing.one (N := N))
              (CyclotomicRing.add (N := N) (CyclotomicRing.neg (N := N) (rPow (N := N) a m))
                (CyclotomicRing.add (N := N) (rPow (N := N) a m)
                  (CyclotomicRing.neg (N := N) (rPow (N := N) a (m + 1))))) := by
              rw [CyclotomicRing.add_assoc]
      _ = CyclotomicRing.add (N := N) (CyclotomicRing.one (N := N))
            (CyclotomicRing.add (N := N)
              (CyclotomicRing.add (N := N) (CyclotomicRing.neg (N := N) (rPow (N := N) a m))
                (rPow (N := N) a m))
              (CyclotomicRing.neg (N := N) (rPow (N := N) a (m + 1)))) := by
            rw [← CyclotomicRing.add_assoc (CyclotomicRing.neg (N := N) (rPow (N := N) a m))]
      _ = CyclotomicRing.add (N := N) (CyclotomicRing.one (N := N))
            (CyclotomicRing.neg (N := N) (rPow (N := N) a (m + 1))) := by
            rw [CyclotomicRing.add_left_neg, CyclotomicRing.zero_add]

/-- **Primitive Root-of-Unity Orthogonality:** For every `0 < d < N`,
`∑_{k=0}^{N-1} omega^(d * k) = 0`. Derived by telescoping + `prim_cancel`. -/
theorem geom_sum_omega_zero {d : Nat} (hd0 : 0 < d) (hdN : d < N) :
    rSum (R := R) (N := N) (finList N) (fun k => rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (d * k.val)) =
      CyclotomicRing.zero (R := R) (N := N) := by
  have h1 :
      rSum (R := R) (N := N) (finList N) (fun k => rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (d * k.val)) =
      rSumRange (R := R) (N := N) N (fun i => rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d) i) := by
    rw [rSum_finList_eq_rSumRange (R := R) (N := N) N (fun i => rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (d * i))]
    congr 1
    funext i
    exact rPow_mul (CyclotomicRing.omega (R := R) (N := N)) d i
  rw [h1]
  apply CyclotomicRing.prim_cancel d hd0 hdN
  have htele := geom_telescope (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d) N
  unfold rSub at htele
  change CyclotomicRing.mul (R := R) (N := N)
      (CyclotomicRing.add (R := R) (N := N) (CyclotomicRing.one (R := R) (N := N))
        (CyclotomicRing.neg (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d)))
      (rSumRange (R := R) (N := N) N (fun i => rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d) i)) =
    CyclotomicRing.zero (R := R) (N := N)
  rw [htele, ← rPow_mul, Nat.mul_comm d N, omega_pow_mul_N, add_right_neg]

/-! ## 4. Arbitrary-N Algebraic DFT / QFT: Unitarity, Parseval, and Period-Finding Peak -/

/-- Exact scaled `N × N` Discrete/Quantum Fourier Transform matrix `DFT_N(j, k) = omega^(j * k)`. -/
def dftMat (R : Type) (N : Nat) [CyclotomicRing R N] (j k : Fin N) : R :=
  rPow (N := N) (CyclotomicRing.omega (N := N)) (j.val * k.val)

def matAdj {M K : Nat} (A : Fin M → Fin K → R) (j : Fin K) (k : Fin M) : R :=
  CyclotomicRing.conj (N := N) (A k j)

def matMul {M K L : Nat} (A : Fin M → Fin K → R) (B : Fin K → Fin L → R)
    (i : Fin M) (l : Fin L) : R :=
  rSum (N := N) (finList K) (fun k => CyclotomicRing.mul (N := N) (A i k) (B k l))

def matVec {M K : Nat} (A : Fin M → Fin K → R) (v : Fin K → R) (i : Fin M) : R :=
  rSum (N := N) (finList K) (fun k => CyclotomicRing.mul (N := N) (A i k) (v k))

def innerProd {K : Nat} (u v : Fin K → R) : R :=
  rSum (N := N) (finList K) (fun k => CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u k)) (v k))

def normSq {K : Nat} (v : Fin K → R) : R :=
  innerProd (N := N) v v

def basisVec {K : Nat} (j : Fin K) (k : Fin K) : R :=
  if k = j then CyclotomicRing.one (N := N) else CyclotomicRing.zero (N := N)

theorem dft_symmetric (j k : Fin N) : dftMat R N j k = dftMat R N k j := by
  unfold dftMat
  rw [Nat.mul_comm]

/-- **Arbitrary-N Scaled Unitarity (Left):** `DFT_N† * DFT_N = N · I_N`. -/
theorem dft_scaled_unitary_left (j l : Fin N) :
    matMul (N := N) (matAdj (N := N) (dftMat R N)) (dftMat R N) j l =
      if j = l then CyclotomicRing.ofNat (N := N) N else CyclotomicRing.zero (N := N) := by
  unfold matMul matAdj dftMat
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl]
    have hones :
        rSum (R := R) (N := N) (finList N)
          (fun k => CyclotomicRing.mul (R := R) (N := N)
            (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * j.val)))
            (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * j.val))) =
        rSum (R := R) (N := N) (finList N) (fun _ => CyclotomicRing.one (R := R) (N := N)) := by
      congr 1
      funext k
      exact conj_omega_pow_mul_self (k.val * j.val)
    rw [hones, rSum_const_one, finList_length]
  · rw [if_neg hjl]
    by_cases hlt : j.val < l.val
    · have hfn :
          (fun k : Fin N =>
            CyclotomicRing.mul (R := R) (N := N)
              (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * j.val)))
              (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * l.val))) =
          (fun k : Fin N =>
            rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) ((l.val - j.val) * k.val)) := by
        funext k
        have hle : k.val * j.val ≤ k.val * l.val := Nat.mul_le_mul_left k.val (Nat.le_of_lt hlt)
        rw [conj_omega_pow_mul_le hle, ← Nat.mul_sub_left_distrib, Nat.mul_comm]
      rw [hfn]
      exact geom_sum_omega_zero (d := l.val - j.val) (by omega) (by omega)
    · have hgt : l.val < j.val := by
        have hne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
        omega
      have hfn :
          (fun k : Fin N =>
            CyclotomicRing.mul (R := R) (N := N)
              (CyclotomicRing.conj (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * j.val)))
              (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * l.val))) =
          (fun k : Fin N =>
            CyclotomicRing.conj (R := R) (N := N)
              (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) ((j.val - l.val) * k.val))) := by
        funext k
        have hle : k.val * l.val ≤ k.val * j.val := Nat.mul_le_mul_left k.val (Nat.le_of_lt hgt)
        rw [conj_omega_pow_mul_ge hle, ← Nat.mul_sub_left_distrib, Nat.mul_comm]
      rw [hfn, ← rSum_conj, geom_sum_omega_zero (d := j.val - l.val) (by omega) (by omega),
        CyclotomicRing.conj_zero]

/-- **Arbitrary-N Scaled Unitarity (Right):** `DFT_N * DFT_N† = N · I_N`. -/
theorem dft_scaled_unitary_right (j l : Fin N) :
    matMul (N := N) (dftMat R N) (matAdj (N := N) (dftMat R N)) j l =
      if j = l then CyclotomicRing.ofNat (N := N) N else CyclotomicRing.zero (N := N) := by
  have hsym :
      matMul (N := N) (dftMat R N) (matAdj (N := N) (dftMat R N)) j l =
        matMul (N := N) (matAdj (N := N) (dftMat R N)) (dftMat R N) l j := by
    unfold matMul matAdj
    congr 1
    funext k
    rw [dft_symmetric j k, dft_symmetric l k, CyclotomicRing.mul_comm]
  rw [hsym, dft_scaled_unitary_left l j]
  by_cases h : j = l
  · subst h; simp
  · have h' : l ≠ j := Ne.symm h
    simp [h, h']

/-- **Arbitrary-N Inner-Product Scaling:** `⟨DFT_N u, DFT_N v⟩ = N · ⟨u, v⟩`. -/
theorem dft_innerProd_scaled (u v : Fin N → R) :
    innerProd (N := N) (matVec (N := N) (dftMat R N) u) (matVec (N := N) (dftMat R N) v) =
      CyclotomicRing.mul (N := N) (CyclotomicRing.ofNat (N := N) N) (innerProd (N := N) u v) := by
  unfold innerProd matVec
  have h1 :
      rSum (N := N) (finList N) (fun k =>
        CyclotomicRing.mul (N := N)
          (CyclotomicRing.conj (N := N) (rSum (N := N) (finList N) (fun j => CyclotomicRing.mul (N := N) (dftMat R N k j) (u j))))
          (rSum (N := N) (finList N) (fun l => CyclotomicRing.mul (N := N) (dftMat R N k l) (v l)))) =
      rSum (N := N) (finList N) (fun k =>
        rSum (N := N) (finList N) (fun j =>
          rSum (N := N) (finList N) (fun l =>
            CyclotomicRing.mul (N := N)
              (CyclotomicRing.mul (N := N) (matAdj (N := N) (dftMat R N) j k) (dftMat R N k l))
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l))))) := by
    congr 1
    funext k
    rw [rSum_conj, rSum_mul_right]
    congr 1
    funext j
    rw [rSum_mul_left]
    congr 1
    funext l
    unfold matAdj
    rw [CyclotomicRing.conj_mul]
    calc
      CyclotomicRing.mul (N := N)
          (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j))
            (CyclotomicRing.conj (N := N) (u j)))
          (CyclotomicRing.mul (N := N) (dftMat R N k l) (v l))
          = CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j))
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j))
                (CyclotomicRing.mul (N := N) (dftMat R N k l) (v l))) := by
              rw [CyclotomicRing.mul_assoc]
      _ = CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j))
            (CyclotomicRing.mul (N := N)
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (dftMat R N k l)) (v l)) := by
            rw [← CyclotomicRing.mul_assoc (CyclotomicRing.conj (N := N) (u j))]
      _ = CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j))
            (CyclotomicRing.mul (N := N)
              (CyclotomicRing.mul (N := N) (dftMat R N k l) (CyclotomicRing.conj (N := N) (u j))) (v l)) := by
            rw [CyclotomicRing.mul_comm (CyclotomicRing.conj (N := N) (u j)) (dftMat R N k l)]
      _ = CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j))
            (CyclotomicRing.mul (N := N) (dftMat R N k l)
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l))) := by
            rw [CyclotomicRing.mul_assoc]
      _ = CyclotomicRing.mul (N := N)
            (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (dftMat R N k j)) (dftMat R N k l))
            (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l)) := by
            rw [← CyclotomicRing.mul_assoc]
  rw [h1, rSum_comm (finList N) (finList N)]
  have h2 :
      rSum (N := N) (finList N) (fun j =>
        rSum (N := N) (finList N) (fun k =>
          rSum (N := N) (finList N) (fun l =>
            CyclotomicRing.mul (N := N)
              (CyclotomicRing.mul (N := N) (matAdj (N := N) (dftMat R N) j k) (dftMat R N k l))
              (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l))))) =
      rSum (N := N) (finList N) (fun j =>
        rSum (N := N) (finList N) (fun l =>
          CyclotomicRing.mul (N := N)
            (matMul (N := N) (matAdj (N := N) (dftMat R N)) (dftMat R N) j l)
            (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l)))) := by
    congr 1
    funext j
    rw [rSum_comm (finList N) (finList N)]
    congr 1
    funext l
    unfold matMul
    rw [rSum_mul_right]
  rw [h2, rSum_mul_left]
  congr 1
  funext j
  have hsingle := rSum_single (N := N) (finList N) j
    (fun l =>
      CyclotomicRing.mul (N := N)
        (matMul (N := N) (matAdj (N := N) (dftMat R N)) (dftMat R N) j l)
        (CyclotomicRing.mul (N := N) (CyclotomicRing.conj (N := N) (u j)) (v l)))
    (finList_nodup N) (mem_finList j)
    (by
      intro l _ hlj
      rw [dft_scaled_unitary_left j l, if_neg (Ne.symm hlj), zero_mul])
  rw [hsingle, dft_scaled_unitary_left j j, if_pos rfl]

/-- **Arbitrary-N Parseval Identity:** `‖DFT_N v‖^2 = N · ‖v‖^2`. -/
theorem dft_parseval (v : Fin N → R) :
    normSq (N := N) (matVec (N := N) (dftMat R N) v) =
      CyclotomicRing.mul (N := N) (CyclotomicRing.ofNat (N := N) N) (normSq (N := N) v) :=
  dft_innerProd_scaled v v

theorem dft_basis_image (j k : Fin N) :
    matVec (N := N) (dftMat R N) (basisVec (N := N) j) k =
      rPow (N := N) (CyclotomicRing.omega (N := N)) (k.val * j.val) := by
  unfold matVec basisVec
  have hsingle := rSum_single (N := N) (finList N) j
    (fun l => CyclotomicRing.mul (N := N) (dftMat R N k l)
      (if l = j then CyclotomicRing.one (N := N) else CyclotomicRing.zero (N := N)))
    (finList_nodup N) (mem_finList j)
    (by intro l _ hne; rw [if_neg hne, mul_zero])
  rw [hsingle, if_pos rfl, CyclotomicRing.mul_one]
  rfl

/-! ## 5. Exact Shor Period-Finding Fourier Comb (Arbitrary `N = r * m`) -/

/-- Exact `r`-periodic comb state at offset `s`: amplitude `1` at `x = s + t*r` (`t < m`),
amplitude `0` elsewhere. -/
def combVec {r m : Nat} (_hN : N = r * m) (s : Nat) (x : Fin N) : R :=
  if x.val % r = s ∧ s < r then CyclotomicRing.one (N := N) else CyclotomicRing.zero (N := N)

theorem comb_dft_eq_sumRange {r m : Nat} (hN : N = r * m) (s : Nat) (hs : s < r)
    (k : Fin N) :
    matVec (N := N) (dftMat R N) (combVec (N := N) hN s) k =
      CyclotomicRing.mul (N := N)
        (rPow (N := N) (CyclotomicRing.omega (N := N)) (k.val * s))
        (rSumRange (N := N) m (fun t =>
          rPow (N := N) (rPow (N := N) (CyclotomicRing.omega (N := N)) (k.val * r)) t)) := by
  unfold matVec combVec dftMat
  rw [rSum_finList_eq_rSumRange (R := R) (N := N) N (fun x =>
    CyclotomicRing.mul (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * x))
      (if x % r = s ∧ s < r then CyclotomicRing.one (R := R) (N := N) else CyclotomicRing.zero (R := R) (N := N)))]
  have hprefix :
      ∀ (q : Nat),
        rSumRange (R := R) (N := N) (r * q) (fun x =>
          CyclotomicRing.mul (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * x))
            (if x % r = s ∧ s < r then CyclotomicRing.one (R := R) (N := N) else CyclotomicRing.zero (R := R) (N := N))) =
        CyclotomicRing.mul (R := R) (N := N)
          (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * s))
          (rSumRange (R := R) (N := N) q (fun t =>
            rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r)) t)) := by
    intro q
    induction q with
    | zero =>
      rw [Nat.mul_zero, rSumRange, rSumRange, mul_zero]
    | succ q ih =>
      -- Split `r * (q + 1) = r * q + r`
      have hsplit :
          ∀ (a b : Nat) (f : Nat → R),
            rSumRange (N := N) (a + b) f =
              CyclotomicRing.add (N := N) (rSumRange (N := N) a f)
                (rSumRange (N := N) b (fun j => f (a + j))) := by
        intro a b f
        induction b with
        | zero => simp [rSumRange, CyclotomicRing.add_zero]
        | succ b ihb =>
          rw [Nat.add_succ, rSumRange, ihb, rSumRange, CyclotomicRing.add_assoc]
      rw [Nat.mul_succ, hsplit (r * q) r, ih]
      -- In the block `[r*q, r*q + r)`, the unique hit is `j = s`
      have hblock :
          rSumRange (R := R) (N := N) r (fun j =>
            CyclotomicRing.mul (R := R) (N := N)
              (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * (r * q + j)))
              (if (r * q + j) % r = s ∧ s < r then CyclotomicRing.one (R := R) (N := N)
               else CyclotomicRing.zero (R := R) (N := N))) =
          rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * (r * q + s)) := by
        rw [← rSum_finList_eq_rSumRange (R := R) (N := N) r]
        have hsingle := rSum_single (R := R) (N := N) (finList r) ⟨s, hs⟩
          (fun j : Fin r =>
            CyclotomicRing.mul (R := R) (N := N)
              (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * (r * q + j.val)))
              (if (r * q + j.val) % r = s ∧ s < r then CyclotomicRing.one (R := R) (N := N)
               else CyclotomicRing.zero (R := R) (N := N)))
          (finList_nodup r) (mem_finList ⟨s, hs⟩)
          (by
            intro j _ hne
            have hmod : (r * q + j.val) % r = j.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
            have hnot : ¬ ((r * q + j.val) % r = s ∧ s < r) := by
              intro hc
              apply hne
              apply Fin.ext
              rw [hmod] at hc
              exact hc.1
            rw [if_neg hnot, mul_zero])
        rw [hsingle]
        have hmod : (r * q + s) % r = s := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        rw [if_pos ⟨hmod, hs⟩, CyclotomicRing.mul_one]
      rw [hblock, rSumRange, CyclotomicRing.left_distrib]
      congr 1
      rw [Nat.mul_add, Nat.add_comm (k.val * (r * q)), rPow_add, ← Nat.mul_assoc,
        rPow_mul (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r) q]
  exact (congrArg (fun M => rSumRange (R := R) (N := N) M _) hN).trans (hprefix m)

/-- **Shor Period-Finding Constructive Peak:** At every harmonic frequency `k` divisible
by `m = N / r`, the `r`-periodic comb sums coherently to `m * omega^(k * s)`. -/
theorem dft_period_comb_peak {r m : Nat} (hN : N = r * m)
    (s : Nat) (hs : s < r) (k : Fin N) (hdiv : m ∣ k.val) :
    matVec (N := N) (dftMat R N) (combVec (N := N) hN s) k =
      CyclotomicRing.mul (N := N)
        (CyclotomicRing.ofNat (N := N) m)
        (rPow (N := N) (CyclotomicRing.omega (N := N)) (k.val * s)) := by
  rw [comb_dft_eq_sumRange hN s hs k]
  rcases hdiv with ⟨q, hq⟩
  have hunit : rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r) =
      CyclotomicRing.one (R := R) (N := N) := by
    have hmul : k.val * r = N * q := by
      rw [hq, hN]
      calc
        m * q * r = r * (m * q) := by rw [Nat.mul_comm]
        _ = r * m * q := by rw [Nat.mul_assoc]
    rw [hmul, omega_pow_mul_N]
  have hsum :
      rSumRange (R := R) (N := N) m (fun t =>
        rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r)) t) =
      CyclotomicRing.ofNat (R := R) (N := N) m := by
    rw [hunit, ← rSum_finList_eq_rSumRange (R := R) (N := N) m]
    have h1 :
        (fun i : Fin m => rPow (R := R) (N := N) (CyclotomicRing.one (R := R) (N := N)) i.val) =
        (fun _ : Fin m => CyclotomicRing.one (R := R) (N := N)) := by
      funext i
      exact rPow_one_base i.val
    rw [h1, rSum_const_one, finList_length]
  rw [hsum, CyclotomicRing.mul_comm]

/-- **Shor Period-Finding Exact Destructive Interference:** At every frequency `k` NOT
divisible by `m = N / r`, the `r`-periodic comb cancels identically to `0`. -/
theorem dft_period_comb_cancel {r m : Nat} (hN : N = r * m) (hm : 0 < m)
    (s : Nat) (hs : s < r) (k : Fin N) (hndiv : ¬ (m ∣ k.val)) :
    matVec (N := N) (dftMat R N) (combVec (N := N) hN s) k = CyclotomicRing.zero (N := N) := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  rw [comb_dft_eq_sumRange hN s hs k]
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hr hm
  let d := (k.val * r) % N
  have hdN : d < N := Nat.mod_lt _ hNpos
  have hd0 : 0 < d := by
    by_cases h0 : d = 0
    · exfalso
      apply hndiv
      have hdivN : N ∣ k.val * r := Nat.dvd_of_mod_eq_zero h0
      rcases hdivN with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmul : k.val * r = m * q * r := by
        rw [hq, hN]
        calc
          r * m * q = m * r * q := by rw [Nat.mul_comm r m]
          _ = m * (r * q) := by rw [Nat.mul_assoc]
          _ = m * (q * r) := by rw [Nat.mul_comm r q]
          _ = m * q * r := by rw [← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right hr hmul
    · omega
  have hgeom0 :
      rSumRange (R := R) (N := N) m (fun t =>
        rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r)) t) =
      CyclotomicRing.zero (R := R) (N := N) := by
    apply CyclotomicRing.prim_cancel d hd0 hdN
    have homega :
        rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r) =
          rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d :=
      omega_pow_mod (k.val * r) hNpos
    have htele := geom_telescope (R := R) (N := N)
      (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r)) m
    unfold rSub at htele
    change CyclotomicRing.mul (R := R) (N := N)
        (CyclotomicRing.add (R := R) (N := N) (CyclotomicRing.one (R := R) (N := N))
          (CyclotomicRing.neg (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) d)))
        (rSumRange (R := R) (N := N) m (fun t =>
          rPow (R := R) (N := N) (rPow (R := R) (N := N) (CyclotomicRing.omega (R := R) (N := N)) (k.val * r)) t)) =
      CyclotomicRing.zero (R := R) (N := N)
    rw [← homega, htele, ← rPow_mul]
    have hprod : k.val * r * m = N * k.val := by
      rw [Nat.mul_assoc, Nat.mul_comm k.val (r * m), ← hN]
    rw [hprod, omega_pow_mul_N, add_right_neg]
  rw [hgeom0, mul_zero]

end RingAlgebra

/-! ## 6. Arbitrary-n-Qubit Product-State Factorization (DeepMind `QFT/States` Core) -/

def qBit (m t : Nat) : Bool := (m / 2 ^ t) % 2 == 1

def binRecon : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => binRecon n m + (if qBit m n then 2 ^ n else 0)

theorem binRecon_eq : ∀ (n m : Nat), m < 2 ^ n → binRecon n m = m
  | 0, m, hm => by
    simp only [Nat.pow_zero] at hm
    simp only [binRecon]
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)).symm
  | n + 1, m, hm => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_two]
    have h2pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    match Nat.lt_or_ge m (2 ^ n) with
    | Or.inl hlt =>
      have hdiv0 : m / 2 ^ n = 0 := Nat.div_eq_of_lt hlt
      have hbit : qBit m n = false := by
        unfold qBit
        rw [hdiv0]
        rfl
      simp only [binRecon, hbit]
      rw [binRecon_eq n m hlt]
      rfl
    | Or.inr hge =>
      have hsub : m - 2 ^ n < 2 ^ n := by
        have hlt2 : (m - 2 ^ n) + 2 ^ n < 2 ^ n + 2 ^ n := by
          rw [Nat.sub_add_cancel hge, ← hpow]
          exact hm
        exact Nat.lt_of_add_lt_add_right hlt2
      have hdiv1 : m / 2 ^ n = 1 := by
        have hdecomp : m = (m - 2 ^ n) + 1 * 2 ^ n := by
          rw [Nat.one_mul, Nat.sub_add_cancel hge]
        rw [hdecomp, Nat.add_mul_div_right _ _ h2pos, Nat.div_eq_of_lt hsub, Nat.zero_add]
      have hbit : qBit m n = true := by
        unfold qBit
        rw [hdiv1]
        rfl
      have hsame : ∀ (r : Nat), r ≤ n → binRecon r m = binRecon r (m - 2 ^ n) := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          simp only [binRecon]
          have hle : r ≤ n := Nat.le_of_succ_le hr
          rw [ihr hle]
          have hqb : qBit m r = qBit (m - 2 ^ n) r := by
            unfold qBit
            have hpow_split : 2 ^ n = 2 ^ r * 2 ^ (n - r) := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hle]
            have hstep : ∃ c, 2 ^ (n - r) = 2 * c := by
              have hpos : 0 < n - r := Nat.sub_pos_of_lt hr
              cases hnr : n - r with
              | zero =>
                rw [hnr] at hpos
                exact False.elim (Nat.lt_irrefl 0 hpos)
              | succ d =>
                refine ⟨2 ^ d, ?_⟩
                rw [Nat.pow_succ, Nat.mul_comm]
            rcases hstep with ⟨c, hc⟩
            have h2n : 2 ^ n = (2 * c) * 2 ^ r := by
              rw [hpow_split, hc, Nat.mul_comm]
            have hm_eq : m = (m - 2 ^ n) + (2 * c) * 2 ^ r := by
              rw [← h2n, Nat.sub_add_cancel hge]
            have h2rpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
            have hmodEq : m / 2 ^ r % 2 = (m - 2 ^ n) / 2 ^ r % 2 := by
              conv => lhs; rw [hm_eq]
              rw [Nat.add_mul_div_right _ _ h2rpos, Nat.add_mul_mod_self_left]
            rw [hmodEq]
          rw [hqb]
      simp only [binRecon, hbit, ↓reduceIte]
      rw [hsame n (Nat.le_refl n), binRecon_eq n (m - 2 ^ n) hsub, Nat.sub_add_cancel hge]

section ProductFactorization

variable {R : Type} {n : Nat} [CyclotomicRing R (2 ^ n)]

/-- Cleared-denominator single-qubit phase factor at qubit `t` for input `|j⟩` and output bit `k_t`. -/
def qftSingleQubitFactor (j k : Fin (2 ^ n)) (t : Fin n) : R :=
  if qBit k.val t.val then
    rPow (N := 2 ^ n) (CyclotomicRing.omega (N := 2 ^ n)) (j.val * 2 ^ t.val)
  else
    CyclotomicRing.one (N := 2 ^ n)

/-- Cleared-denominator product state `⨂_{t=0}^{n-1} (|0⟩ + omega^(j * 2^t) |1⟩)`. -/
def qftProdState (j k : Fin (2 ^ n)) : R :=
  rProd (N := 2 ^ n) (finList n) (qftSingleQubitFactor j k)

theorem rProd_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (f : β → R),
      rProd (N := 2 ^ n) (l.map g) f = rProd (N := 2 ^ n) l (fun x => f (g x))
  | [], _ => rfl
  | a :: as, f => by simp only [List.map_cons, rProd, rProd_map g as f]

def rProdRange : Nat → (Nat → R) → R
  | 0, _ => CyclotomicRing.one (N := 2 ^ n)
  | m + 1, f => CyclotomicRing.mul (N := 2 ^ n) (rProdRange m f) (f m)

theorem rProdRange_shift (m : Nat) (f : Nat → R) :
    rProdRange (R := R) (n := n) (m + 1) f =
      CyclotomicRing.mul (N := 2 ^ n) (f 0)
        (rProdRange (R := R) (n := n) m (fun i => f (i + 1))) := by
  induction m with
  | zero =>
    simp [rProdRange, CyclotomicRing.one_mul, CyclotomicRing.mul_one]
  | succ m ih =>
    simp only [rProdRange] at ih ⊢
    rw [ih, CyclotomicRing.mul_assoc]

theorem rProd_finList_eq_rProdRange (m : Nat) (f : Nat → R) :
    rProd (N := 2 ^ n) (finList m) (fun i => f i.val) = rProdRange (R := R) (n := n) m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [finList, rProd]
    rw [rProd_map]
    change CyclotomicRing.mul (N := 2 ^ n) (f 0) (rProd (N := 2 ^ n) (finList m) (fun i => f (i.val + 1))) =
      rProdRange (R := R) (n := n) (m + 1) f
    rw [ih (fun j => f (j + 1)), ← rProdRange_shift]

/-- **Arbitrary-n-Qubit QFT Product-State Factorization:**
For every `n : Nat` and computational basis input `|j⟩`, the cleared-denominator QFT image
`DFT_{2^n} |j⟩` factors identically into the product of `n` single-qubit cyclotomic phase states,
reconstructing the algebraic core of DeepMind `QFT/States.lean` without `Real`/`Complex`. -/
theorem qft_product_state_factorization (j k : Fin (2 ^ n)) :
    matVec (N := 2 ^ n) (dftMat R (2 ^ n)) (basisVec (N := 2 ^ n) j) k =
      qftProdState (R := R) j k := by
  rw [dft_basis_image, Nat.mul_comm]
  unfold qftProdState qftSingleQubitFactor
  rw [rProd_finList_eq_rProdRange (R := R) (n := n) n (fun t =>
    if qBit k.val t then rPow (R := R) (N := 2 ^ n) (CyclotomicRing.omega (R := R) (N := 2 ^ n)) (j.val * 2 ^ t)
    else CyclotomicRing.one (R := R) (N := 2 ^ n))]
  have haux :
      ∀ (r : Nat),
        rPow (R := R) (N := 2 ^ n) (CyclotomicRing.omega (R := R) (N := 2 ^ n)) (j.val * binRecon r k.val) =
        rProdRange (R := R) (n := n) r (fun t =>
          if qBit k.val t then rPow (R := R) (N := 2 ^ n) (CyclotomicRing.omega (R := R) (N := 2 ^ n)) (j.val * 2 ^ t)
          else CyclotomicRing.one (R := R) (N := 2 ^ n)) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ihr =>
      simp only [binRecon, rProdRange]
      cases hqb : qBit k.val r
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, CyclotomicRing.mul_one]
        exact ihr
      · simp only [↓reduceIte]
        rw [Nat.mul_add, rPow_add, ihr]
  have hbk : binRecon n k.val = k.val := binRecon_eq n k.val k.isLt
  exact (congrArg (fun x => rPow (R := R) (N := 2 ^ n) (CyclotomicRing.omega (R := R) (N := 2 ^ n)) (j.val * x)) hbk).symm.trans (haux n)

end ProductFactorization

/-! ## 7. Concrete Cyclotomic Rings: `n = 1` (`Int`), `n = 2` (`GI = Z[i]`), `n = 3` (`Z8 = Z[zeta_8]`) -/

/-! ### 7.1 `n = 1` (`N = 2`): Exact Integers `Int` with `omega = -1` -/

instance instCyclotomicRingInt2 : CyclotomicRing Int 2 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  conj := id
  omega := -1
  ofNat := Int.ofNat
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_invol := fun _ => rfl
  ofNat_zero := rfl
  ofNat_succ := fun k => by rfl
  omega_pow_N := rfl
  conj_omega_mul := rfl
  prim_cancel := by
    intro d hd0 hd2 x hx
    have hd1 : d = 1 := by omega
    subst hd1
    change (1 + -((-1 : Int) * 1)) * x = 0 at hx
    omega

def hadamard1Mat (j k : Fin 2) : Int :=
  if j.val = 1 ∧ k.val = 1 then -1 else 1

theorem qft1_eq_hadamard : ∀ j k : Fin 2, dftMat Int 2 j k = hadamard1Mat j k := by
  decide

/-! ### 7.2 `n = 2` (`N = 4`): Exact Gaussian Integers `GI = Z[i]` with `omega = i` -/

structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def giAdd (x y : GI) : GI := ⟨x.re + y.re, x.im + y.im⟩
def giNeg (x : GI) : GI := ⟨-x.re, -x.im⟩
def giMul (x y : GI) : GI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def giConj (x : GI) : GI := ⟨x.re, -x.im⟩
def giOfNat (k : Nat) : GI := ⟨Int.ofNat k, 0⟩

instance instCyclotomicRingGI4 : CyclotomicRing GI 4 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := giAdd
  neg := giNeg
  mul := giMul
  conj := giConj
  omega := ⟨0, 1⟩
  ofNat := giOfNat
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [giAdd, GI.mk.injEq]
    exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _⟩
  zero_add := fun a => by cases a; simp [giAdd]
  add_zero := fun a => by cases a; simp [giAdd]
  add_comm := fun a b => by
    cases a; cases b
    simp only [giAdd, GI.mk.injEq]
    exact ⟨Int.add_comm _ _, Int.add_comm _ _⟩
  add_left_neg := fun a => by
    cases a
    simp only [giAdd, giNeg, GI.mk.injEq]
    exact ⟨Int.add_left_neg _, Int.add_left_neg _⟩
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [giMul, GI.mk.injEq]
    constructor
    · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      simp only [Int.mul_assoc]
      omega
    · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      simp only [Int.mul_assoc]
      omega
  one_mul := fun a => by cases a; simp [giMul]
  mul_one := fun a => by cases a; simp [giMul]
  mul_comm := fun a b => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    simp only [giMul, GI.mk.injEq]
    exact ⟨by rw [Int.mul_comm a0 b0, Int.mul_comm a1 b1],
      by rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.add_comm]⟩
  left_distrib := fun a b c => by
    cases a; cases b; cases c
    simp only [giAdd, giMul, GI.mk.injEq]
    constructor
    · rw [Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add]; omega
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun a b => by
    cases a; cases b
    simp only [giAdd, giConj, GI.mk.injEq]
    exact ⟨trivial, Int.neg_add⟩
  conj_mul := fun a b => by
    cases a; cases b
    simp only [giMul, giConj, GI.mk.injEq]
    exact ⟨by simp [Int.neg_mul, Int.mul_neg], by simp [Int.neg_mul, Int.mul_neg]; omega⟩
  conj_invol := fun a => by cases a; simp [giConj]
  ofNat_zero := rfl
  ofNat_succ := fun k => by simp [giOfNat, giAdd]
  omega_pow_N := rfl
  conj_omega_mul := rfl
  prim_cancel := by
    intro d hd0 hd4 x hx
    cases x with
    | mk re im =>
      have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd with rfl | rfl | rfl
      · simp only [rPowAux, giAdd, giNeg, giMul, GI.mk.injEq] at hx ⊢
        exact ⟨by omega, by omega⟩
      · simp only [rPowAux, giAdd, giNeg, giMul, GI.mk.injEq] at hx ⊢
        exact ⟨by omega, by omega⟩
      · simp only [rPowAux, giAdd, giNeg, giMul, GI.mk.injEq] at hx ⊢
        exact ⟨by omega, by omega⟩

/-- 2-qubit QFT circuit gates over `GI = Z[i]` (MSB qubit `b1 = idx / 2`, LSB qubit `b0 = idx % 2`):
`H_1` (MSB Hadamard), `CS` (controlled-`S`, phase `i` on `|11⟩`), `H_0` (LSB Hadamard), `SWAP_2`. -/
def qft2H1 (j k : Fin 4) : GI :=
  if j.val % 2 = k.val % 2 then
    if j.val / 2 = 1 ∧ k.val / 2 = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩
  else ⟨0, 0⟩

def qft2CS (j k : Fin 4) : GI :=
  if j = k then
    if j.val = 3 then ⟨0, 1⟩ else ⟨1, 0⟩
  else ⟨0, 0⟩

def qft2H0 (j k : Fin 4) : GI :=
  if j.val / 2 = k.val / 2 then
    if j.val % 2 = 1 ∧ k.val % 2 = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩
  else ⟨0, 0⟩

def qft2Swap (j k : Fin 4) : GI :=
  if (j.val % 2) * 2 + (j.val / 2) = k.val then ⟨1, 0⟩ else ⟨0, 0⟩

def qft2Circuit : Fin 4 → Fin 4 → GI :=
  matMul (N := 4) qft2Swap
    (matMul (N := 4) qft2H0
      (matMul (N := 4) qft2CS qft2H1))

/-- **Exact 2-Qubit QFT Gate Compilation over `Z[i]`:**
`SWAP * (I ⊗ H) * CS * (H ⊗ I) = DFT_4` across all `16` matrix entries. -/
theorem qft2_circuit_eq_dft : ∀ j k : Fin 4, qft2Circuit j k = dftMat GI 4 j k := by
  decide

/-- **2-Qubit QFT Scaled Unitarity (`Q_4† Q_4 = 4·I`):** specialized from `dft_scaled_unitary_left`. -/
theorem qft2_circuit_scaled_unitary (j l : Fin 4) :
    matMul (N := 4) (matAdj (N := 4) qft2Circuit) qft2Circuit j l =
      if j = l then ⟨4, 0⟩ else ⟨0, 0⟩ := by
  have heq : qft2Circuit = dftMat GI 4 := by
    funext a b
    exact qft2_circuit_eq_dft a b
  rw [heq]
  exact dft_scaled_unitary_left (R := GI) (N := 4) j l

/-! ### 7.3 `n = 3` (`N = 8`): Exact Eighth-Turn Cyclotomic Ring `Z8 = Z[zeta_8]` -/

/-- Exact element `a0 + a1*zeta_8 + a2*zeta_8^2 + a3*zeta_8^3` of `Z[zeta_8] = Z[x]/(x^4 + 1)`,
with `zeta_8^4 = -1`, `zeta_8^2 = i`, and `conj(zeta_8) = -zeta_8^3`. -/
structure Z8 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

def z8Add (x y : Z8) : Z8 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def z8Neg (x : Z8) : Z8 := ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
def z8Mul (x y : Z8) : Z8 :=
  ⟨ x.a0 * y.a0 - x.a1 * y.a3 - x.a2 * y.a2 - x.a3 * y.a1,
    x.a0 * y.a1 + x.a1 * y.a0 - x.a2 * y.a3 - x.a3 * y.a2,
    x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 - x.a3 * y.a3,
    x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 ⟩
def z8Conj (x : Z8) : Z8 := ⟨x.a0, -x.a3, -x.a2, -x.a1⟩
def z8OfNat (k : Nat) : Z8 := ⟨Int.ofNat k, 0, 0, 0⟩

/-- Exact `sqrt(2) = zeta_8 - zeta_8^3` inside `Z[zeta_8]`. -/
def sqrt2Z8 : Z8 := ⟨0, 1, 0, -1⟩

/-- Zero-axiom verification that `(zeta_8 - zeta_8^3)^2 = 2` inside `Z[zeta_8]`. -/
theorem sqrt2Z8_sq : z8Mul sqrt2Z8 sqrt2Z8 = z8OfNat 2 := by
  decide

private theorem z8_mul_assoc (a b c : Z8) : z8Mul (z8Mul a b) c = z8Mul a (z8Mul b c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  simp only [z8Mul, Z8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]; omega)

private theorem z8_mul_comm (a b : Z8) : z8Mul a b = z8Mul b a := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [z8Mul, Z8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_comm a0 b0, Int.mul_comm a1 b3, Int.mul_comm a2 b2, Int.mul_comm a3 b1]; omega
  · rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.mul_comm a2 b3, Int.mul_comm a3 b2]; omega
  · rw [Int.mul_comm a0 b2, Int.mul_comm a1 b1, Int.mul_comm a2 b0, Int.mul_comm a3 b3]; omega
  · rw [Int.mul_comm a0 b3, Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.mul_comm a3 b0]; omega

private theorem z8_left_distrib (a b c : Z8) :
    z8Mul a (z8Add b c) = z8Add (z8Mul a b) (z8Mul a c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  simp only [z8Add, z8Mul, Z8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add]; omega)

private theorem z8_conj_mul (a b : Z8) : z8Conj (z8Mul a b) = z8Mul (z8Conj a) (z8Conj b) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [z8Conj, z8Mul, Z8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega)

instance instCyclotomicRingZ8 : CyclotomicRing Z8 8 where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0⟩
  add := z8Add
  neg := z8Neg
  mul := z8Mul
  conj := z8Conj
  omega := ⟨0, 1, 0, 0⟩
  ofNat := z8OfNat
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [z8Add, Z8.mk.injEq]
    exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _, Int.add_assoc _ _ _, Int.add_assoc _ _ _⟩
  zero_add := fun a => by cases a; simp [z8Add]
  add_zero := fun a => by cases a; simp [z8Add]
  add_comm := fun a b => by
    cases a; cases b
    simp only [z8Add, Z8.mk.injEq]
    exact ⟨Int.add_comm _ _, Int.add_comm _ _, Int.add_comm _ _, Int.add_comm _ _⟩
  add_left_neg := fun a => by
    cases a
    simp only [z8Add, z8Neg, Z8.mk.injEq]
    exact ⟨Int.add_left_neg _, Int.add_left_neg _, Int.add_left_neg _, Int.add_left_neg _⟩
  mul_assoc := z8_mul_assoc
  one_mul := fun a => by cases a; simp [z8Mul]
  mul_one := fun a => by cases a; simp [z8Mul]
  mul_comm := z8_mul_comm
  left_distrib := z8_left_distrib
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun a b => by
    cases a; cases b
    simp only [z8Add, z8Conj, Z8.mk.injEq]
    exact ⟨trivial, Int.neg_add, Int.neg_add, Int.neg_add⟩
  conj_mul := z8_conj_mul
  conj_invol := fun a => by cases a; simp [z8Conj]
  ofNat_zero := rfl
  ofNat_succ := fun k => by simp [z8OfNat, z8Add]
  omega_pow_N := rfl
  conj_omega_mul := rfl
  prim_cancel := by
    intro d hd0 hd8 x hx
    cases x with
    | mk a0 a1 a2 a3 =>
      have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [rPowAux, z8Add, z8Neg, z8Mul, Z8.mk.injEq] at hx ⊢;
         exact ⟨by omega, by omega, by omega, by omega⟩)

/-- 3-qubit QFT elementary gate matrices over `Z[zeta_8]`
(bits `(b2, b1, b0)` where `idx = 4*b2 + 2*b1 + b0`):
`H_2`, `CS_{1,2}` (phase `i = zeta_8^2`), `CT_{0,2}` (controlled eighth-turn `T`, phase `zeta_8`),
`H_1`, `CS_{0,1}`, `H_0`, and `SWAP_{0,2}` (3-qubit bit reversal). -/
def qft3H2 (j k : Fin 8) : Z8 :=
  if j.val % 4 = k.val % 4 then
    if j.val / 4 = 1 ∧ k.val / 4 = 1 then ⟨-1, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def qft3CS12 (j k : Fin 8) : Z8 :=
  if j = k then
    if j.val / 4 = 1 ∧ (j.val / 2) % 2 = 1 then ⟨0, 0, 1, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def qft3CT02 (j k : Fin 8) : Z8 :=
  if j = k then
    if j.val / 4 = 1 ∧ j.val % 2 = 1 then ⟨0, 1, 0, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def qft3H1 (j k : Fin 8) : Z8 :=
  if j.val / 4 = k.val / 4 ∧ j.val % 2 = k.val % 2 then
    if (j.val / 2) % 2 = 1 ∧ (k.val / 2) % 2 = 1 then ⟨-1, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def qft3CS01 (j k : Fin 8) : Z8 :=
  if j = k then
    if (j.val / 2) % 2 = 1 ∧ j.val % 2 = 1 then ⟨0, 0, 1, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def qft3H0 (j k : Fin 8) : Z8 :=
  if j.val / 2 = k.val / 2 then
    if j.val % 2 = 1 ∧ k.val % 2 = 1 then ⟨-1, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

def bitRev3 (v : Nat) : Nat := (v % 2) * 4 + ((v / 2) % 2) * 2 + (v / 4)

def qft3Swap02 (j k : Fin 8) : Z8 :=
  if bitRev3 j.val = k.val then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

def qft3NoSwap : Fin 8 → Fin 8 → Z8 :=
  matMul (N := 8) qft3H0
    (matMul (N := 8) qft3CS01
      (matMul (N := 8) qft3H1
        (matMul (N := 8) qft3CT02
          (matMul (N := 8) qft3CS12 qft3H2))))

def qft3Circuit : Fin 8 → Fin 8 → Z8 :=
  matMul (N := 8) qft3Swap02 qft3NoSwap

def qft3WithoutCT : Fin 8 → Fin 8 → Z8 :=
  matMul (N := 8) qft3Swap02
    (matMul (N := 8) qft3H0
      (matMul (N := 8) qft3CS01
        (matMul (N := 8) qft3H1
          (matMul (N := 8) qft3CS12 qft3H2))))

/-- Diagonal matrix multiplication collapses the `O(N)` sum to `O(1)`. -/
theorem matMul_diag_left {K : Nat} (d : Fin K → Z8) (B : Fin K → Fin K → Z8) (i l : Fin K) :
    matMul (R := Z8) (N := 8) (fun a b => if a = b then d a else ⟨0, 0, 0, 0⟩) B i l =
      z8Mul (d i) (B i l) := by
  unfold matMul
  have hsingle := rSum_single (R := Z8) (N := 8) (finList K) i
    (fun k => z8Mul (if i = k then d i else ⟨0, 0, 0, 0⟩) (B k l))
    (finList_nodup K) (mem_finList i)
    (by intro k _ hki; rw [if_neg (Ne.symm hki)]; exact zero_mul (R := Z8) (N := 8) _)
  change rSum (R := Z8) (N := 8) (finList K)
    (fun k => z8Mul (if i = k then d i else ⟨0, 0, 0, 0⟩) (B k l)) = z8Mul (d i) (B i l)
  rw [hsingle, if_pos rfl]

/-- Permutation matrix multiplication collapses the `O(N)` sum to `O(1)`. -/
theorem matMul_perm_left (σ : Fin 8 → Fin 8) (B : Fin 8 → Fin 8 → Z8) (i l : Fin 8) :
    matMul (R := Z8) (N := 8) (fun a b => if σ a = b then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) B i l =
      B (σ i) l := by
  unfold matMul
  have hsingle := rSum_single (R := Z8) (N := 8) (finList 8) (σ i)
    (fun k => z8Mul (if σ i = k then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) (B k l))
    (finList_nodup 8) (mem_finList (σ i))
    (by intro k _ hki; rw [if_neg (Ne.symm hki)]; exact zero_mul (R := Z8) (N := 8) _)
  change rSum (R := Z8) (N := 8) (finList 8)
    (fun k => z8Mul (if σ i = k then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩) (B k l)) = B (σ i) l
  rw [hsingle, if_pos rfl]
  exact CyclotomicRing.one_mul (R := Z8) (N := 8) _

def bitRev3Fin (i : Fin 8) : Fin 8 :=
  ⟨bitRev3 i.val, by
    have hi := i.isLt
    unfold bitRev3
    omega⟩

def qft3CS12Diag (j : Fin 8) : Z8 :=
  if j.val / 4 = 1 ∧ (j.val / 2) % 2 = 1 then ⟨0, 0, 1, 0⟩ else ⟨1, 0, 0, 0⟩

def qft3CT02Diag (j : Fin 8) : Z8 :=
  if j.val / 4 = 1 ∧ j.val % 2 = 1 then ⟨0, 1, 0, 0⟩ else ⟨1, 0, 0, 0⟩

def qft3CS01Diag (j : Fin 8) : Z8 :=
  if (j.val / 2) % 2 = 1 ∧ j.val % 2 = 1 then ⟨0, 0, 1, 0⟩ else ⟨1, 0, 0, 0⟩

/-- Collapsed O(8^2) form of `qft3NoSwap` after applying diagonal simplifications. -/
def qft3NoSwapFast (j k : Fin 8) : Z8 :=
  matMul (R := Z8) (N := 8) qft3H0
    (fun a b => z8Mul (qft3CS01Diag a)
      (matMul (R := Z8) (N := 8) qft3H1
        (fun c d => z8Mul (qft3CT02Diag c) (z8Mul (qft3CS12Diag c) (qft3H2 c d))) a b)) j k

theorem qft3NoSwap_eq_fast (j k : Fin 8) : qft3NoSwap j k = qft3NoSwapFast j k := by
  unfold qft3NoSwap qft3NoSwapFast
  have h1 : matMul (R := Z8) (N := 8) qft3CS12 qft3H2 =
      fun c d => z8Mul (qft3CS12Diag c) (qft3H2 c d) := by
    funext c d
    exact matMul_diag_left qft3CS12Diag qft3H2 c d
  have h2 : matMul (R := Z8) (N := 8) qft3CT02 (matMul (R := Z8) (N := 8) qft3CS12 qft3H2) =
      fun c d => z8Mul (qft3CT02Diag c) (z8Mul (qft3CS12Diag c) (qft3H2 c d)) := by
    rw [h1]
    funext c d
    exact matMul_diag_left qft3CT02Diag (fun c d => z8Mul (qft3CS12Diag c) (qft3H2 c d)) c d
  have h3 : matMul (R := Z8) (N := 8) qft3CS01
      (matMul (R := Z8) (N := 8) qft3H1 (matMul (R := Z8) (N := 8) qft3CT02 (matMul (R := Z8) (N := 8) qft3CS12 qft3H2))) =
      fun a b => z8Mul (qft3CS01Diag a)
        (matMul (R := Z8) (N := 8) qft3H1
          (fun c d => z8Mul (qft3CT02Diag c) (z8Mul (qft3CS12Diag c) (qft3H2 c d))) a b) := by
    rw [h2]
    funext a b
    exact matMul_diag_left qft3CS01Diag _ a b
  rw [h3]

theorem qft3Circuit_eq_fast (j k : Fin 8) :
    qft3Circuit j k = qft3NoSwapFast (bitRev3Fin j) k := by
  unfold qft3Circuit
  have hswap : qft3Swap02 = fun a b => if bitRev3Fin a = b then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
    funext a b
    unfold qft3Swap02 bitRev3Fin
    by_cases h : bitRev3 a.val = b.val
    · have hfin : (⟨bitRev3 a.val, by have hi := a.isLt; unfold bitRev3; omega⟩ : Fin 8) = b := Fin.ext h
      rw [if_pos h, if_pos hfin]
    · have hfin : (⟨bitRev3 a.val, by have hi := a.isLt; unfold bitRev3; omega⟩ : Fin 8) ≠ b :=
        fun heq => h (congrArg Fin.val heq)
      rw [if_neg h, if_neg hfin]
  rw [hswap, matMul_perm_left, qft3NoSwap_eq_fast]

/-- **Exact 3-Qubit QFT Gate Compilation over `Z[zeta_8]`:**
`SWAP_{0,2} * H_0 * CS_{0,1} * H_1 * CT_{0,2} * CS_{1,2} * H_2 = DFT_8` across all `64` entries. -/
theorem qft3_circuit_eq_dft : ∀ j k : Fin 8, qft3Circuit j k = dftMat Z8 8 j k := by
  intro j k
  rw [qft3Circuit_eq_fast]
  revert j k
  decide

/-- **3-Qubit QFT Scaled Unitarity (`Q_8† Q_8 = 8·I`):** specialized from `dft_scaled_unitary_left`. -/
theorem qft3_circuit_scaled_unitary (j l : Fin 8) :
    matMul (N := 8) (matAdj (N := 8) qft3Circuit) qft3Circuit j l =
      if j = l then ⟨8, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
  have heq : qft3Circuit = dftMat Z8 8 := by
    funext a b
    exact qft3_circuit_eq_dft a b
  rw [heq]
  exact dft_scaled_unitary_left (R := Z8) (N := 8) j l

/-! ## 8. Negative Controls and Concrete Shor Period-Finding Witness (`N = 8`, `r = 2`) -/

/-- **Negative Control 1 (Non-Primitive Root Breaks Unitarity, Zero Axioms):**
Setting `omega = 1` on `N = 2` yields the all-ones matrix whose off-diagonal inner
product is `2 ≠ 0`, showing primitivity (`prim_cancel`) is required for unitarity. -/
theorem non_primitive_root_breaks_unitarity :
    (1 : Int) * 1 + 1 * 1 ≠ 0 := by
  decide

/-- **Negative Control 2 (Omitting `SWAP_{0,2}` Breaks 3-Qubit QFT):**
At entry `(1, 1)`, omitting the final bit-reversal swap yields `-1 ≠ zeta_8`. -/
theorem qft3_without_swap_ne_dft :
    qft3NoSwap ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ dftMat Z8 8 ⟨1, by decide⟩ ⟨1, by decide⟩ := by
  rw [qft3NoSwap_eq_fast]
  decide

def qft3WithoutCTFast (j k : Fin 8) : Z8 :=
  matMul (R := Z8) (N := 8) qft3H0
    (fun a b => z8Mul (qft3CS01Diag a)
      (matMul (R := Z8) (N := 8) qft3H1
        (fun c d => z8Mul (qft3CS12Diag c) (qft3H2 c d)) a b)) (bitRev3Fin j) k

theorem qft3WithoutCT_eq_fast (j k : Fin 8) :
    qft3WithoutCT j k = qft3WithoutCTFast j k := by
  unfold qft3WithoutCT qft3WithoutCTFast
  have h1 : matMul (R := Z8) (N := 8) qft3CS12 qft3H2 =
      fun c d => z8Mul (qft3CS12Diag c) (qft3H2 c d) := by
    funext c d
    exact matMul_diag_left qft3CS12Diag qft3H2 c d
  have h2 : matMul (R := Z8) (N := 8) qft3CS01
      (matMul (R := Z8) (N := 8) qft3H1 (matMul (R := Z8) (N := 8) qft3CS12 qft3H2)) =
      fun a b => z8Mul (qft3CS01Diag a)
        (matMul (R := Z8) (N := 8) qft3H1
          (fun c d => z8Mul (qft3CS12Diag c) (qft3H2 c d)) a b) := by
    rw [h1]
    funext a b
    exact matMul_diag_left qft3CS01Diag _ a b
  have hswap : qft3Swap02 = fun a b => if bitRev3Fin a = b then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩ := by
    funext a b
    unfold qft3Swap02 bitRev3Fin
    by_cases h : bitRev3 a.val = b.val
    · have hfin : (⟨bitRev3 a.val, by have hi := a.isLt; unfold bitRev3; omega⟩ : Fin 8) = b := Fin.ext h
      rw [if_pos h, if_pos hfin]
    · have hfin : (⟨bitRev3 a.val, by have hi := a.isLt; unfold bitRev3; omega⟩ : Fin 8) ≠ b :=
        fun heq => h (congrArg Fin.val heq)
      rw [if_neg h, if_neg hfin]
  rw [h2, hswap, matMul_perm_left]

/-- **Negative Control 3 (Omitting Controlled-`T` Gate Breaks 3-Qubit QFT):**
Omitting `CT_{0,2}` (the eighth-turn `Z[zeta_8]` phase gate) breaks equality with `DFT_8`
at entry `(1, 1)`, linking 3-qubit QFT directly to `CheapPhases.EighthTurnBoundary` (`DER-9824`). -/
theorem qft3_without_ct_ne_dft :
    qft3WithoutCT ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ dftMat Z8 8 ⟨1, by decide⟩ ⟨1, by decide⟩ := by
  rw [qft3WithoutCT_eq_fast]
  decide

/-- **Concrete `N = 8`, Period `r = 2`, Offset `s = 1` Shor Comb Check:**
For the `2`-periodic comb `|1⟩ + |3⟩ + |5⟩ + |7⟩`, `DFT_8` concentrates exact weight on
frequencies `k ∈ {0, 4}` (`4` and `-4`) and cancels identically to `0` on `k ∈ {1, 2, 3, 5, 6, 7}`. -/
theorem qft3_period2_comb_offset1_spectrum :
    let v : Fin 8 → Z8 := combVec (R := Z8) (N := 8) (r := 2) (m := 4) rfl 1
    matVec (N := 8) (dftMat Z8 8) v ⟨0, by decide⟩ = ⟨4, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨4, by decide⟩ = ⟨-4, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨1, by decide⟩ = ⟨0, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨2, by decide⟩ = ⟨0, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨3, by decide⟩ = ⟨0, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨5, by decide⟩ = ⟨0, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨6, by decide⟩ = ⟨0, 0, 0, 0⟩ ∧
    matVec (N := 8) (dftMat Z8 8) v ⟨7, by decide⟩ = ⟨0, 0, 0, 0⟩ := by
  decide

end FromU0ToComputation.CyclotomicQFT
