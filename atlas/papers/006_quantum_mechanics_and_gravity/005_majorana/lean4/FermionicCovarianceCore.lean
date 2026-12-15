/-
  FermionicCovarianceCore.lean

  Track A zero-Mathlib reconstruction of finite pieces of the fermionic
  covariance checks of the Majorana paper (paper.md, "Fermionic covariance
  checks"; claim ledger rows FL-COV-01, FL-COV-02, FL-COV-03, FL-COV-07,
  FL-COV-08).

  Blueprint: the vendored external library
  `fm/lean/External/FermionicLean-main` (Erickson Tjoa, FermionicLean,
  Apache-2.0), in particular `FermionicLean/Fock/Majorana.lean`
  (`majorana_anticommute` over Mathlib) and `FermionicLean/Gaussian/Defs.lean`
  (`IsAdmissible` via `Matrix.PosSemidef` over Mathlib). The paper's own
  independent Python calculations of the same definitions are
  `code/python/omega_engine_majorana/engines/gaussian_covariance.py` and
  `code/tests/test_gaussian_covariance.py`.

  Scope differences, per the Omega Codex intake policy
  (atlas/documentation/external_lean_sources.md, Track A): this module
  reconstructs the one-mode, two-mode, and three-mode Jordan-Wigner operator
  lists on explicit list matrices over the Gaussian integers `a + bi` with
  `Int` coordinates; the covariance clears the `i/2` prefactor to
  `Re(i * Tr(rho [c_a, c_b])) = 2 * Gamma_ab` so every entry stays an integer;
  admissibility is the 2x2 principal-minor totalization, which returns `false`
  where the Python raises `psd_check_only_for_2x2`. Init-only Lean 4.33.0, no
  Mathlib, no `sorry`, no `admit`, no custom axiom, no `Classical.choice`, no
  `native_decide`. It is not a replay of Tjoa's Mathlib proofs, not his all-n
  theorem, and `MajoranaPaper` still imports none of `FermionicLean`. The
  Python ceiling `fock_dimension_ceiling_n_3` stays the engine's ceiling.

  AuthorityEffect: None.
-/

namespace FermionicCovarianceCore

/-! ## Exact complex carrier on the Gaussian integers -/

structure C where
  re : Int
  im : Int
deriving DecidableEq, Repr

instance : Inhabited C := ⟨⟨0, 0⟩⟩

def cZero : C := ⟨0, 0⟩

def cOne : C := ⟨1, 0⟩

def cI : C := ⟨0, 1⟩

def cNegOne : C := ⟨-1, 0⟩

def cAdd (a b : C) : C := ⟨a.re + b.re, a.im + b.im⟩

def cSub (a b : C) : C := ⟨a.re - b.re, a.im - b.im⟩

def cMul (a b : C) : C :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add C := ⟨cAdd⟩

theorem cI_mul_cI : cMul cI cI = cNegOne := by
  decide

/-! ## List matrices over the exact carrier
These helpers operate on well-formed square matrices of matching positive
size. They are not a general rectangular matrix API; zip truncation and
out-of-range defaults are not evidence of valid input. -/

def matAddC (A B : List (List C)) : List (List C) :=
  A.zipWith (fun r s => r.zipWith cAdd s) B

def matSubC (A B : List (List C)) : List (List C) :=
  A.zipWith (fun r s => r.zipWith cSub s) B

def dotC (xs ys : List C) : C :=
  (xs.zipWith cMul ys).foldl cAdd cZero

/-- Column `j` of a list matrix. -/
def colC (B : List (List C)) (j : Nat) : List C :=
  B.map (fun r => r[j]!)

def matMulC (A B : List (List C)) : List (List C) :=
  A.map (fun r =>
    (List.finRange B.length).map (fun j => dotC r (colC B j.val)))

def eyeOfDim (n : Nat) : List (List C) :=
  (List.finRange n).map (fun i =>
    (List.finRange n).map (fun j => if i = j then cOne else cZero))

/-- The Kronecker product of two 2x2 matrices, with the block order of
    `gaussian_covariance.kron`. -/
def kron2 (A B : List (List C)) : List (List C) :=
  A.flatMap (fun r => B.map (fun s => r.flatMap (fun a => s.map (fun b => cMul a b))))

def traceC (A : List (List C)) : C :=
  (List.finRange A.length).foldl (fun acc i => cAdd acc ((A[i.val]!)[i.val]!)) cZero

def commC (A B : List (List C)) : List (List C) :=
  matSubC (matMulC A B) (matMulC B A)

/-! ## The Jordan-Wigner operator lists -/

def pauliXC : List (List C) := [[⟨0, 0⟩, ⟨1, 0⟩], [⟨1, 0⟩, ⟨0, 0⟩]]

def pauliYC : List (List C) := [[⟨0, 0⟩, ⟨0, -1⟩], [⟨0, 1⟩, ⟨0, 0⟩]]

def pauliZC : List (List C) := [[⟨1, 0⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨-1, 0⟩]]

def eyeC2 : List (List C) := [[⟨1, 0⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨1, 0⟩]]

/-- One-mode Jordan-Wigner list: `x_1, y_1`. -/
def majoranaOps1 : List (List (List C)) := [pauliXC, pauliYC]

/-- Two-mode interleaved Jordan-Wigner list:
    `X ⊗ I`, `Y ⊗ I`, `Z ⊗ X`, `Z ⊗ Y`. -/
def majoranaOps2 : List (List (List C)) :=
  [ kron2 pauliXC eyeC2
  , kron2 pauliYC eyeC2
  , kron2 pauliZC pauliXC
  , kron2 pauliZC pauliYC ]

/-- Two-mode block Jordan-Wigner list: `x_1, x_2, y_1, y_2`, the
    `majorana_ops(2, "block")` reordering of the interleaved list. -/
def majoranaOps2Block : List (List (List C)) :=
  [ kron2 pauliXC eyeC2
  , kron2 pauliZC pauliXC
  , kron2 pauliYC eyeC2
  , kron2 pauliZC pauliYC ]

/-- Three-mode interleaved Jordan-Wigner list, the engine ceiling instance:
    `X⊗I⊗I`, `Y⊗I⊗I`, `Z⊗X⊗I`, `Z⊗Y⊗I`, `Z⊗Z⊗X`, `Z⊗Z⊗Y`. -/
def majoranaOps3 : List (List (List C)) :=
  [ kron2 (kron2 pauliXC eyeC2) eyeC2
  , kron2 (kron2 pauliYC eyeC2) eyeC2
  , kron2 (kron2 pauliZC pauliXC) eyeC2
  , kron2 (kron2 pauliZC pauliYC) eyeC2
  , kron2 (kron2 pauliZC pauliZC) pauliXC
  , kron2 (kron2 pauliZC pauliZC) pauliYC ]

/-! ## The canonical anticommutation relations -/

/-- Positional CAR check, the `car_holds` of the engine: for operator indices
    `i, j`, the anticommutator is `2I` when `i = j` and `0` otherwise. -/
def carHoldsOn (ops : List (List (List C))) : Bool :=
  let dim := (ops.head?.getD []).length
  let twoEye := (eyeOfDim dim).map (fun row => row.map (fun c => cAdd c c))
  let zeroM := (eyeOfDim dim).map (fun row => row.map (fun _ => cZero))
  let n := ops.length
  if dim == 0 || ops.isEmpty || !(ops.all (fun M => M.length == dim && M.all (fun r => r.length == dim))) then false
  else (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      decide (
        matAddC (matMulC (ops.get i) (ops.get j))
                (matMulC (ops.get j) (ops.get i)) =
          (if i = j then twoEye else zeroM))))

theorem one_mode_car_holds : carHoldsOn majoranaOps1 = true := by
  decide

theorem two_mode_car_holds : carHoldsOn majoranaOps2 = true := by
  decide

theorem two_mode_block_car_holds : carHoldsOn majoranaOps2Block = true := by
  decide

theorem three_mode_car_holds : carHoldsOn majoranaOps3 = true := by
  decide

/-- The negative control of the engine: the list `(X, X)` does not satisfy
    the relation, because the off-diagonal positional anticommutator `{X, X} = 2I`
    is nonzero, whereas different indices require zero. -/
theorem duplicate_x_pair_fails : carHoldsOn [pauliXC, pauliXC] = false := by
  decide

theorem empty_ops_rejected : carHoldsOn [] = false := by decide

theorem zero_dimension_ops_rejected : carHoldsOn [[]] = false := by decide

theorem ragged_ops_rejected : carHoldsOn [[[cOne], []]] = false := by decide

/-! ## Vacuum covariance, cleared of the i/2 prefactor -/

/-- The zero state projector `|0><0|`. -/
def ket0C : List (List C) := [[⟨1, 0⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨0, 0⟩]]

/-- Cleared covariance: `Re(i * Tr(rho [c_a, c_b])) = 2 * Gamma_ab` on the
    integer carrier, so the `1/2` of the trace prefactor is a division of the
    recorded integers rather than a matrix entry. This raw trace expression
    assumes well-formed square matrices of matching size and does not validate
    density-matrix normalization, positivity, Hermiticity or the vanishing of
    the imaginary part. -/
def covScaled (rho : List (List C)) (ops : List (List (List C))) : List (List Int) :=
  ops.map (fun a =>
    ops.map (fun b =>
      (cMul cI (traceC (matMulC rho (commC a b)))).re))

def omega1R : List (List Int) := [[0, 1], [-1, 0]]

def scaleR (k : Int) (M : List (List Int)) : List (List Int) :=
  M.map (fun row => row.map (fun e => k * e))

/-- FL-COV-02, cleared: the vacuum covariance is `-Omega_1`, so the cleared
    covariance is `2 * (-Omega_1)` with entries `0, -2, 2, 0`. -/
theorem vacuum_covariance_is_minus_omega_cleared :
    covScaled ket0C majoranaOps1 = [[0, -2], [2, 0]] ∧
      [[0, -2], [2, 0]] = scaleR (-2) omega1R := by
  decide

/-- FL-COV-03, cleared: the doubled plus projector `I + X` and the doubled
    maximally mixed state `I` both have trace 2. Dividing both by the same
    scalar 2 recovers the distinct normalized density matrices in the paper.
    Their cleared covariances both vanish. The plus projector is outside the
    parity-preserving state sector; this is not a Gaussian uniqueness counterexample. -/
theorem plus_and_mixed_covariances_collide_cleared :
    covScaled (matAddC eyeC2 pauliXC) majoranaOps1 = [[0, 0], [0, 0]] ∧
      covScaled eyeC2 majoranaOps1 = [[0, 0], [0, 0]] ∧
      matAddC eyeC2 pauliXC ≠ eyeC2 := by
  decide

/-! ## Real matrices: block order and 2x2 admissibility -/

def negR (M : List (List Int)) : List (List Int) :=
  M.map (fun row => row.map (fun e => -e))

def dotR (xs ys : List Int) : Int :=
  (xs.zipWith (fun a b => a * b) ys).foldl (fun a b => a + b) 0

def colR (B : List (List Int)) (j : Nat) : List Int :=
  B.map (fun r => r[j]!)

def matMulR (A B : List (List Int)) : List (List Int) :=
  A.map (fun r =>
    (List.finRange B.length).map (fun j => dotR r (colR B j.val)))

def matSubR (A B : List (List Int)) : List (List Int) :=
  A.zipWith (fun r s => r.zipWith (fun a b => a - b) s) B

def eyeOfDimR (n : Nat) : List (List Int) :=
  (List.finRange n).map (fun i =>
    (List.finRange n).map (fun j => if i = j then 1 else 0))

/-- Row-major transpose of a square list matrix. -/
def transposeR (M : List (List Int)) : List (List Int) :=
  (List.finRange M.length).map (fun i =>
    (List.finRange M.length).map (fun j => (M[j.val]!)[i.val]!))

def isAntisymmetric (M : List (List Int)) : Bool :=
  decide (M = negR (transposeR M))

/-- `Omega_n = [[0, I], [-I, 0]]` in block order. -/
def omegaN (n : Nat) : List (List Int) :=
  (List.finRange (2 * n)).map (fun i =>
    (List.finRange (2 * n)).map (fun j =>
      if i.val < n ∧ j.val = i.val + n then 1
      else if j.val < n ∧ i.val = j.val + n then -1
      else 0))

def permuteR (M : List (List Int)) (perm : List Nat) : List (List Int) :=
  perm.map (fun i => perm.map (fun j => M[i]![j]!))

def directSumR (A B : List (List Int)) : List (List Int) :=
  (A.map (fun r => r ++ (List.replicate B.length 0))) ++
    (B.map (fun r => (List.replicate A.length 0) ++ r))

/-- FL-COV-07: block-order `Omega_2`, permuted by `(0, 2, 1, 3)`, equals
    `Omega_1 ⊕ Omega_1`. -/
theorem block_omega_and_interleaved_direct_sum_agree :
    permuteR (omegaN 2) [0, 2, 1, 3] = directSumR (omegaN 1) (omegaN 1) := by
  decide

/-- FL-COV-08: the 2x2 principal-minor totalization. Where the Python raises
    `psd_check_only_for_2x2`, this total predicate returns `false`. -/
def symmetric2x2Psd (M : List (List Int)) : Bool :=
  match M with
  | [[a, b], [c, d]] =>
      decide (a ≥ 0) && decide (d ≥ 0) && decide (a * d - b * c ≥ 0) && decide (b = c)
  | _ => false

def admissible2x2 (M : List (List Int)) : Bool :=
  match M with
  | [[_, _], [_, _]] =>
      isAntisymmetric M &&
        symmetric2x2Psd (matSubR (eyeOfDimR M.length) (matMulR (transposeR M) M))
  | _ => false

def squaresToNegId (M : List (List Int)) : Bool :=
  decide (matMulR M M = negR (eyeOfDimR M.length))

theorem omega1_is_admissible_and_squares :
    admissible2x2 (omegaN 1) = true ∧ squaresToNegId (omegaN 1) = true := by
  decide

theorem zero_is_admissible_but_not_pure :
    admissible2x2 [[0, 0], [0, 0]] = true ∧ squaresToNegId [[0, 0], [0, 0]] = false := by
  decide

/-- `2 * Omega_1` is antisymmetric yet not admissible: the Gram test fails. -/
theorem scaled_omega_not_admissible :
    isAntisymmetric (scaleR 2 (omegaN 1)) = true ∧
      admissible2x2 (scaleR 2 (omegaN 1)) = false := by
  decide

/-- Both diagonal entries enter the principal-minor test. -/
theorem negative_tail_is_not_psd :
    symmetric2x2Psd [[0, 0], [0, -1]] = false := by
  decide

/-- The 4x4 direct sum is outside the 2x2 test; the total predicate returns
    `false` where the Python raises. -/
theorem direct_sum_outside_the_2x2_test :
    isAntisymmetric (directSumR [[0, 0], [0, 0]] (scaleR 3 (omegaN 1))) = true ∧
      admissible2x2 (directSumR [[0, 0], [0, 0]] (scaleR 3 (omegaN 1))) = false := by
  decide

theorem zero3_outside_the_2x2_test :
    admissible2x2 [[0, 0, 0], [0, 0, 0], [0, 0, 0]] = false := by decide

theorem ragged_covariance_rejected :
    admissible2x2 [[0, 0], [0]] = false := by decide

end FermionicCovarianceCore
