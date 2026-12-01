import ComplexDimensionAndRungSymmetry

/-!
# Local tomography and tensor composition

Sources (read at the stated revisions; statements reconstructed, no proof text copied):

* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/rust/src/finite_probability/complex_selection.rs` (dimension identity, `Y ⊗ Y` witness),
  `code/python/src/qm/complex_selection.py`, `code/python/src/qm/axiom_selection.py`,
  `code/python/src/majorana/test_lift_classification_axioms.py`,
  `code/lean4/ComplexFieldSelection.lean`, `code/lean4/BilinearProduct.lean`,
  `lean4/TensorProductImport.lean`, `lean4/FrontierEntanglingPhase.lean`,
  `code/rust/src/qm/report_fiber.rs` (Pauli `Y`), `code/rust/src/qm/campaigns/import_bundle.rs`,
  `code/rust/src/qm/tower_walk.rs`, `code/python/src/qm/tensor_composition.py`,
  `code/python/src/qm/higher_entangle.py`,
  `dag/derivations/27_tensor_composition/` (`tfq_0410` to `tfq_0416`,
  `sources/qm_071_entanglement_as_a_separability_obstruction.md`,
  `sources/tensor_composition_proofs.md`),
  `dag/derivations/12_finite_qm_structure/sources/finite_quantum_foundations_proofs.md`
  (no signalling), `dag/derivations/12_finite_qm_structure/tfq_1018_fq_tensor_lu_rival_exclusion.md`,
  `dag/derivations/10_finite_qm_core/tfq_1048_fq_operational_local_tomography.md`,
  `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md`,
  `dag/derivations/08_l1_to_l2/tfq_1032_gp_import_tensor_product.md`,
  `dag/derivations/19_finite_qg/sources/frontier_finite_targets_proofs.md`,
  `dag/derivations/30_constructor_theory/tfq_2014_ct_entangling_phase_finite_target.md`,
  `dag/derivations/20_continuum_interface/sources/continuum_derivation_spine_note.md`.
* PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_quantum_physics/src/operational_axiom_selection.rs`,
  `code/rust/core_quantum_physics/src/composition_tomography.rs`,
  `code/rust/tests/core_quantum_physics/foundations/descent_census.rs`,
  `code/rust/tests/core_quantum_physics/interpretations/quantum_interface_descent_audit.rs`,
  `code/rust/tests/core_quantum_physics/entanglement/product_non_factorization.rs`.

Layer. Part A is a formal distinction (an integer polynomial identity and its zero set).
Parts B to D are structural obstructions and countermodels: finite integer or Gaussian-integer
matrices whose trace pairings separate states that local data cannot. Part E and the
countermodels of D3 are an operational specification: each drops one premise of a
composition interface and exhibits a rival that keeps the rest. No minimum, bound, cost or
optimality claim is made anywhere in this module.

Admissions, by name:
* `S0_lean_core_host`: the Lean 4 core kernel and its `Int`, `Nat` and `decide`.
* `composite_tensor_pairing_admission`: a composite of two finite systems is read through the
  Kronecker product and the trace pairing `tr(ρ (A ⊗ B))`. Parts B to D take this pairing as
  given; Part E states which interface laws single out the Kronecker product on
  `Bool × Bool` and which laws can be dropped. The module does not derive the tensor product
  from operational premises.

Contents.
* A. `K d n = n + d * C(n, 2)` equals `carrierDimK` of DER-72 (`K_eq_carrierDimK`).
  `dimension_identity`: `4 (K_d(nm) - K_d(n) K_d(m)) = d (2 - d) n m (n - 1)(m - 1)` for all
  `n, m`. `K_mul_iff`: for `n, m ≥ 2`, multiplicativity holds exactly at `d = 0` or `d = 2`
  (the source states the selection for multiplicativity over all `n, m ≥ 2` (via
  `n = m = 2`); `K_mul_iff` adds the iff for each fixed pair and the explicit identity);
  `positive_parameter_selects_two` and `der72_case` re-derive DER-72's statement. The real
  deficit `C(n,2) C(m,2)` and quaternionic excess `8 C(n,2) C(m,2)` are exact; for two real
  qutrits the deficit is `45 - 36 = 9` (`real_qutrit_deficit`). For `d ∈ {1, 2}` the Kronecker
  map of local Hermitian spaces into the composite one is injective, so the product span has
  dimension `K_d(n) K_d(m)` and the count equality is equivalent to the products filling the
  composite (the real `2 x 2` case is `hidden_direction_unique`, codimension one; this
  equivalence is cited, not stated here). For `d = 4` local products are not Hermitian and the
  count is not the relevant test.
* B. The real witness `Δ = Y ⊗ Y`: orthogonal to `A ⊗ B` whenever `A` is real symmetric (one
  symmetric factor suffices); `4 ρ± = I ± Δ` are real positive semidefinite (explicit Gram
  identity), agree on all such products and differ on `Δ`; on symmetric `4 x 4` matrices the
  products miss exactly the direction `Δ`.
* C. An integer `2 x 2` matrix anticommuting with `X` and `Z` is skew, so its square is
  `-b^2 I`; hence no integer matrix squares to `k^2 I` (`k ≠ 0`) and anticommutes with `X` and
  `Z` (`no_real_pauli_y`, the cleared form of the rational statement, with no symmetry
  assumed); dropping the `X` condition leaves the real solution `X`.
* D. Over `Z[i]` (the cleared numerators of `Q(i)`): `σ_y ⊗ σ_y = -Δ`; the scaled witness
  `witness2` is a Lagrange sum of squares on product vectors, nonnegative on product mixtures and
  negative on the Bell state, which is therefore no positive multiple of a product mixture; the
  Bell state and the dephased mixture share their computational table; the coefficient
  determinant detects entanglement and the uniform-table state `(|00⟩ + |01⟩ + |10⟩ - |11⟩)/2`;
  premise countermodels (partial transpose, twisted and dephased gates); no signalling for
  local maps with `V† V = s I` and for Kraus families; the diagonal phase gate `diag(1,1,1,u)`
  entangles `ψ_1` exactly when `u ≠ 1`, and local maps keep a zero coefficient determinant.
* E. On `Bool × Bool`, an additive map that sends Kronecker deltas to Kronecker deltas is the
  Kronecker product; over `Int` homogeneity follows from additivity. Rivals drop left
  additivity (`gateLeft`), the delta law (`dumpRight`) or covariance (`sumRival`).

Restatements. Rational data are carried through cleared denominators: states scaled by 2, 4
or 8, unitaries over `Q(i)` as `V† V = s I` with `V` over `Z[i]`, phases `u = p / q` as the
pair `(p, q)`, product vectors up to a nonzero integer multiple (a Gaussian multiple `λ`
reduces to the integer `|λ|^2` by replacing `a` with `conj λ · a`; this reduction is cited, not
stated). Separability is over `Q(i)`: a state is separable here when a positive integer multiple
of it is a nonnegative integer mixture of `Z[i]` product projectors, the cleared form of a
`Q(i)`-rational separable decomposition; this is weaker than separability over `C`. Nothing
here is a statement about real-valued or complex-valued (as opposed to Gaussian-rational)
data. The witness on the dephased Bell mixture reads `0` (`bell_mixture_collision`); the `1/4`
of the source's displayed computation is an arithmetic slip that its own note corrects.

What this module is NOT. It does not state the conditional reconstruction of the tensor
product from tomographic coordinates, cone, gate, effect and measurement premises (a documented
note under IMG-05); it does not carry the quaternion span ranks, the product fiducial frames,
the two-qubit tomographic basis or the Tiles certificate (checked exactly in
`scripts/check_local_tomography.py`); it states no continuity, cone-closure or real-analytic
result, no contraction of local stochastic maps, no basis independence of the product
defect, and the open part (d) of the entangling-phase target is not carried.
-/

namespace WitnessedDifference.LocalTomographyTensor

/-- Commutative-ring normalisation over `Int` by simp with associativity and commutativity,
literal folding, then `omega` on the remaining monomial atoms. Used on identities whose
atoms are variables. -/
macro "ltt_ring" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceNeg]) <;> try omega))

/-- Ring normalisation for larger expansions: distribute, then `ac_nf` on sums and
products, then `omega` on the monomial atoms. -/
macro "ltt_acring" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg, Int.neg_add,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.reduceMul, Int.reduceAdd, Int.reduceNeg]) <;> (try ac_nf) <;>
    try omega))

/-! ## Part A. The dimension identity for `K_d(n) = n + d * C(n, 2)` -/

/-- `tri n = C(n, 2) = n (n - 1) / 2`, the number of off-diagonal pairs. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

/-- Real dimension of `n x n` Hermitian matrices over the algebra of real dimension `d`
(`d = 1` real symmetric, `d = 2` complex Hermitian, `d = 4` quaternionic Hermitian). -/
def K (d n : Nat) : Nat := n + d * tri n

theorem two_tri_int (n : Nat) : (2 : Int) * (tri n : Int) = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (2 : Int) * ((tri k + k : Nat) : Int) = ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1)
    simp only [Int.natCast_add, Int.mul_add, ih]
    ltt_ring

theorem two_tri (n : Nat) : 2 * tri n = n * (n - 1) := by
  have h := two_tri_int n
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel]
    have e : ((2 * tri (k + 1) : Nat) : Int) = (((k + 1) * k : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, h]
      simp only [Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, Int.add_sub_cancel]
    exact Int.ofNat.inj e

/-- `K` is the carrier dimension `carrierDimK` of DER-72 (`WdpBatch10`). -/
theorem K_eq_carrierDimK (d n : Nat) : K d n = WitnessedDifference.WdpBatch10.carrierDimK d n := by
  have h : n * (n - 1) / 2 = tri n := by
    rw [← two_tri n, Nat.mul_div_cancel_left _ (by decide)]
  simp only [K, WitnessedDifference.WdpBatch10.carrierDimK, h]

theorem poly_identity (d n m t s u : Int) (h1 : 2 * t = n * m * (n * m - 1))
    (h2 : 2 * s = n * (n - 1)) (h3 : 2 * u = m * (m - 1)) :
    4 * ((n * m + d * t) - (n + d * s) * (m + d * u)) =
      d * (2 - d) * n * m * (n - 1) * (m - 1) := by
  have e : 4 * ((n * m + d * t) - (n + d * s) * (m + d * u)) =
      4 * n * m + 2 * d * (2 * t) - (2 * n + d * (2 * s)) * (2 * m + d * (2 * u)) := by
    ltt_ring
  rw [e, h1, h2, h3]
  ltt_ring

/-- The dimension identity `4 (K_d(nm) - K_d(n) K_d(m)) = d (2 - d) n m (n - 1)(m - 1)`, for
every `d, n, m`. -/
theorem dimension_identity (d n m : Nat) :
    4 * ((K d (n * m) : Int) - (K d n : Int) * (K d m : Int)) =
      (d : Int) * (2 - d) * n * m * (n - 1) * (m - 1) := by
  have h := poly_identity d n m (tri (n * m)) (tri n) (tri m)
    (by have := two_tri_int (n * m); simp only [Int.natCast_mul] at this; exact this)
    (two_tri_int n) (two_tri_int m)
  simp only [K, Int.natCast_add, Int.natCast_mul]
  exact h

theorem int_d_two_sub (d : Int) : d * (2 - d) = 0 ↔ d = 0 ∨ d = 2 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  · intro h
    rcases h with h0 | h0
    · subst h0; decide
    · subst h0; decide

/-- For `n, m >= 2`, `K_d(nm) = K_d(n) K_d(m)` exactly when `d = 0` or `d = 2`. -/
theorem K_mul_iff (d n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    K d (n * m) = K d n * K d m ↔ d = 0 ∨ d = 2 := by
  have hid := dimension_identity d n m
  have hn0 : (n : Int) ≠ 0 := by omega
  have hm0 : (m : Int) ≠ 0 := by omega
  have hn1 : (n : Int) - 1 ≠ 0 := by omega
  have hm1 : (m : Int) - 1 ≠ 0 := by omega
  have key : K d (n * m) = K d n * K d m ↔ (d : Int) * (2 - d) = 0 := by
    constructor
    · intro h
      have h' : (K d (n * m) : Int) = (K d n : Int) * (K d m : Int) := by
        rw [h, Int.natCast_mul]
      rw [h', Int.sub_self, Int.mul_zero] at hid
      have z := hid.symm
      rcases Int.mul_eq_zero.mp z with z | z
      · rcases Int.mul_eq_zero.mp z with z | z
        · rcases Int.mul_eq_zero.mp z with z | z
          · rcases Int.mul_eq_zero.mp z with z | z
            · exact z
            · exact absurd z hn0
          · exact absurd z hm0
        · exact absurd z hn1
      · exact absurd z hm1
    · intro h
      rw [h] at hid
      simp only [Int.zero_mul] at hid
      have h4 : (K d (n * m) : Int) - (K d n : Int) * (K d m : Int) = 0 := by omega
      have h5 : (K d (n * m) : Int) = ((K d n * K d m : Nat) : Int) := by
        rw [Int.natCast_mul]; omega
      exact Int.ofNat.inj h5
  rw [key, int_d_two_sub]
  constructor
  · intro h; rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro h; rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- A one-level factor never tests anything: `K_d(1 * m) = K_d(1) K_d(m)`. -/
theorem K_trivial_factor (d m : Nat) : K d (1 * m) = K d 1 * K d m := by
  simp only [Nat.one_mul, K, tri, Nat.mul_zero, Nat.add_zero]
  all_goals omega

/-- Among positive parameters, multiplicativity for all `n, m >= 2` holds only at `d = 2`. -/
theorem positive_parameter_selects_two (d : Nat) (hd : 0 < d) :
    (∀ n m, 2 ≤ n → 2 ≤ m → K d (n * m) = K d n * K d m) ↔ d = 2 := by
  constructor
  · intro h
    rcases (K_mul_iff d 2 2 (by decide) (by decide)).mp (h 2 2 (by decide) (by decide)) with h0 | h0
    · omega
    · exact h0
  · intro h n m hn hm
    exact (K_mul_iff d n m hn hm).mpr (Or.inr h)

/-- DER-72 (`composite_dimension_multiplicativity_selects_d_eq_two`) is the case
`n = m = 2` of `K_mul_iff`. -/
theorem der72_case (d : Nat) (hd : 0 < d) :
    WitnessedDifference.WdpBatch10.carrierDimK d 4 =
        WitnessedDifference.WdpBatch10.carrierDimK d 2 *
          WitnessedDifference.WdpBatch10.carrierDimK d 2 ↔ d = 2 := by
  rw [← K_eq_carrierDimK, ← K_eq_carrierDimK]
  have := K_mul_iff d 2 2 (by decide) (by decide)
  constructor
  · intro h
    rcases this.mp h with h0 | h0
    · omega
    · exact h0
  · intro h; exact this.mpr (Or.inr h)

/-- Complex count: `K_2(n) = n^2`. -/
theorem complex_K (n : Nat) : K 2 n = n * n := by
  unfold K
  rw [two_tri]
  cases n with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel, Nat.mul_add_one]; omega

/-- Complex counts multiply for any number of parties (three shown). -/
theorem complex_three_party (n m k : Nat) : K 2 (n * m * k) = K 2 n * K 2 m * K 2 k := by
  rw [complex_K, complex_K, complex_K, complex_K]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Real deficit: `K_1(nm) = K_1(n) K_1(m) + C(n,2) C(m,2)` (the skew-tensor-skew sector). -/
theorem real_deficit (n m : Nat) : K 1 (n * m) = K 1 n * K 1 m + tri n * tri m := by
  have hid := dimension_identity 1 n m
  have h2 := two_tri_int n
  have h3 := two_tri_int m
  rw [show ((1 : Nat) : Int) = 1 from rfl] at hid
  have e : (1 : Int) * (2 - 1) * n * m * (n - 1) * (m - 1) =
      (2 * (tri n : Int)) * (2 * (tri m : Int)) := by
    rw [h2, h3]; ltt_ring
  rw [e] at hid
  have h5 : (K 1 (n * m) : Int) = ((K 1 n * K 1 m + tri n * tri m : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    have : (2 * (tri n : Int)) * (2 * (tri m : Int)) = 4 * ((tri n : Int) * (tri m : Int)) := by
      ltt_ring
    omega
  exact Int.ofNat.inj h5

/-- Quaternionic excess: `K_4(n) K_4(m) = K_4(nm) + 8 C(n,2) C(m,2)`. -/
theorem quaternion_excess (n m : Nat) : K 4 n * K 4 m = K 4 (n * m) + 8 * tri n * tri m := by
  have hid := dimension_identity 4 n m
  have h2 := two_tri_int n
  have h3 := two_tri_int m
  rw [show ((4 : Nat) : Int) = 4 from rfl] at hid
  have e : (4 : Int) * (2 - 4) * n * m * (n - 1) * (m - 1) =
      -8 * ((2 * (tri n : Int)) * (2 * (tri m : Int))) := by
    rw [h2, h3]; ltt_ring
  rw [e] at hid
  have h5 : ((K 4 n * K 4 m : Nat) : Int) = ((K 4 (n * m) + 8 * tri n * tri m : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]
    have : -8 * ((2 * (tri n : Int)) * (2 * (tri m : Int))) =
        -4 * (8 * (tri n : Int) * (tri m : Int)) := by ltt_ring
    omega
  exact Int.ofNat.inj h5

/-- The count table: two qubits (`d = 2`: 16 = 16), two rebits (9 against 10), two
quaternionic bits (36 against 28), three parties (64 = 64, 27 against 36, 216 against 120)
and two qutrits (81 = 81, 36 against 45, 225 against 153). -/
theorem count_table :
    K 2 2 * K 2 2 = 16 ∧ K 2 4 = 16 ∧ K 1 2 * K 1 2 = 9 ∧ K 1 4 = 10 ∧
    K 4 2 * K 4 2 = 36 ∧ K 4 4 = 28 ∧
    K 2 2 * K 2 2 * K 2 2 = 64 ∧ K 2 8 = 64 ∧ K 1 2 * K 1 2 * K 1 2 = 27 ∧ K 1 8 = 36 ∧
    K 4 2 * K 4 2 * K 4 2 = 216 ∧ K 4 8 = 120 ∧
    K 2 3 * K 2 3 = 81 ∧ K 2 9 = 81 ∧ K 1 3 * K 1 3 = 36 ∧ K 1 9 = 45 ∧
    K 4 3 * K 4 3 = 225 ∧ K 4 9 = 153 := by decide

theorem K_ge (d n : Nat) : n ≤ K d n := Nat.le_add_right n (d * tri n)

/-- The product count of two rebits is no real carrier dimension: `K_1(n) ≠ 9` for all `n`. -/
theorem no_real_carrier_of_dim_nine (n : Nat) : K 1 n ≠ 9 := by
  intro h
  have hb : n < 10 := by have := K_ge 1 n; omega
  have : ∀ k, k < 10 → K 1 k ≠ 9 := by decide
  exact this n hb h

/-- The product count of two quaternionic bits is no quaternionic carrier dimension:
`K_4(n) ≠ 36` for all `n`. -/
theorem no_quaternion_carrier_of_dim_36 (n : Nat) : K 4 n ≠ 36 := by
  intro h
  have hb : n < 37 := by have := K_ge 4 n; omega
  have : ∀ k, k < 37 → K 4 k ≠ 36 := by decide
  exact this n hb h

/-- Real qutrit deficit: the composite of two real qutrits has `K_1(9) = 45` parameters, the
local products give `K_1(3)^2 = 36`, and the deficit is `C(3,2)^2 = 9`; so the count equality
fails for two real qutrits. -/
theorem real_qutrit_deficit :
    K 1 (3 * 3) ≠ K 1 3 * K 1 3 ∧ K 1 9 = K 1 3 * K 1 3 + tri 3 * tri 3 ∧ tri 3 * tri 3 = 9 :=
  ⟨by decide, real_deficit 3 3, by decide⟩

/-! ## Part B. The real witness `Y ⊗ Y` -/

/-- Real `2 x 2` and `4 x 4` integer matrices. The `4 x 4` index `i` is the pair
`(hi i, lo i)`. -/
abbrev Mat2 := Fin 2 → Fin 2 → Int
abbrev Mat4 := Fin 4 → Fin 4 → Int

def hi : Fin 4 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
def lo : Fin 4 → Fin 2
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1

def row2 (a b : Int) : Fin 2 → Int
  | 0 => a | 1 => b
def mat2 (r0 r1 : Fin 2 → Int) : Mat2
  | 0 => r0 | 1 => r1
def row4 (a b c d : Int) : Fin 4 → Int
  | 0 => a | 1 => b | 2 => c | 3 => d
def mat4 (r0 r1 r2 r3 : Fin 4 → Int) : Mat4
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3

def kron (A B : Mat2) : Mat4 := fun i j => A (hi i) (hi j) * B (lo i) (lo j)
def sum2 (f : Fin 2 → Int) : Int := f 0 + f 1
def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3
/-- Trace pairings `tr(A B)`. -/
def tr2 (A B : Mat2) : Int := sum2 fun i => sum2 fun j => A i j * B j i
def tr4 (A B : Mat4) : Int := sum4 fun i => sum4 fun j => A i j * B j i
def mul4 (A B : Mat4) : Mat4 := fun i j => sum4 fun k => A i k * B k j
def id4 : Mat4 := mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 1 0) (row4 0 0 0 1)
def add4 (A B : Mat4) : Mat4 := fun i j => A i j + B i j
def sub4 (A B : Mat4) : Mat4 := fun i j => A i j - B i j
def smul4 (c : Int) (A : Mat4) : Mat4 := fun i j => c * A i j
def Sym2 (A : Mat2) : Prop := A 0 1 = A 1 0
def Sym4 (A : Mat4) : Prop := ∀ i j, A i j = A j i
/-- The real quadratic form `x^T A x` and the squared norm of `A x`. -/
def quadR (A : Mat4) (x : Fin 4 → Int) : Int := sum4 fun i => sum4 fun j => x i * A i j * x j
def normSqR (x : Fin 4 → Int) : Int := sum4 fun i => x i * x i
def mulVecR (A : Mat4) (x : Fin 4 → Int) : Fin 4 → Int := fun i => sum4 fun j => A i j * x j

/-- `Y = [[0, -1], [1, 0]]` (the real skew generator `J` up to sign). -/
def Ymat : Mat2 := mat2 (row2 0 (-1)) (row2 1 0)
/-- The hidden real direction `Δ = Y ⊗ Y`. -/
def delta : Mat4 := kron Ymat Ymat
/-- Scaled states `4 ρ± = I ± Δ`. -/
def rhoP : Mat4 := add4 id4 delta
def rhoM : Mat4 := sub4 id4 delta

/-- Trace pairings of Kronecker products factor: `tr((A⊗B)(C⊗D)) = tr(AC) tr(BD)`. -/
theorem trace_kron (A B C D : Mat2) : tr4 (kron A B) (kron C D) = tr2 A C * tr2 B D := by
  simp only [tr4, tr2, sum4, sum2, kron, hi, lo]
  ltt_ring

/-- `Y` is orthogonal to every real symmetric `2 x 2` matrix: `tr(Y A) = 0`. -/
theorem trace_Y_symmetric (A : Mat2) (hA : Sym2 A) : tr2 Ymat A = 0 := by
  unfold Sym2 at hA
  simp only [tr2, sum2, Ymat, mat2, row2]
  omega

theorem delta_symmetric_involution :
    Sym4 delta ∧ (∀ i j, mul4 delta delta i j = id4 i j) ∧ delta 0 3 = 1 := by
  unfold Sym4; decide

/-- `Δ` is orthogonal to every product `A ⊗ B` with `A` real symmetric (no condition on `B`
is needed; in particular to every product of real symmetric local observables). -/
theorem real_product_orthogonality (A B : Mat2) (hA : Sym2 A) :
    tr4 delta (kron A B) = 0 := by
  rw [delta, trace_kron, trace_Y_symmetric A hA, Int.zero_mul]

/-- Gram certificates: `x^T (I ± Δ) x + x^T (I ± Δ) x = |(I ± Δ) x|^2`, so both scaled states are
positive semidefinite on integer (hence, by clearing denominators, rational) vectors. -/
theorem rho_gram (x : Fin 4 → Int) :
    quadR rhoP x + quadR rhoP x = normSqR (mulVecR rhoP x) ∧
      quadR rhoM x + quadR rhoM x = normSqR (mulVecR rhoM x) := by
  constructor <;>
  simp only [quadR, normSqR, mulVecR, sum4, rhoP, rhoM, add4, sub4, id4, delta, kron, Ymat,
    mat2, row2, mat4, row4, hi, lo] <;>
  ltt_acring

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem normSqR_nonneg (x : Fin 4 → Int) : 0 ≤ normSqR x := by
  simp only [normSqR, sum4]
  have h0 := int_sq_nonneg (x 0)
  have h1 := int_sq_nonneg (x 1)
  have h2 := int_sq_nonneg (x 2)
  have h3 := int_sq_nonneg (x 3)
  omega

theorem rho_psd (x : Fin 4 → Int) : 0 ≤ quadR rhoP x ∧ 0 ≤ quadR rhoM x := by
  have h := rho_gram x
  have hp := normSqR_nonneg (mulVecR rhoP x)
  have hm := normSqR_nonneg (mulVecR rhoM x)
  exact ⟨by omega, by omega⟩

/-- The two real states give equal expectations on every product `A ⊗ B` with `A` real
symmetric, so on every product of real symmetric local observables. -/
theorem rho_same_product_statistics (A B : Mat2) (hA : Sym2 A) :
    tr4 rhoP (kron A B) = tr4 rhoM (kron A B) := by
  have h := real_product_orthogonality A B hA
  simp only [tr4, sum4, rhoP, rhoM, add4, sub4] at h ⊢
  simp only [Int.add_mul, Int.sub_mul]
  omega

/-- Both states are symmetric with trace `4 ρ = 4`; on `Δ` they give `4 tr(ρ± Δ) = ± 4`
(expectations `+1` and `-1`). The effect `P = (I + Δ)/2` is a projector (`(I+Δ)^2 = 2(I+Δ)`)
with `tr(P ρ+) = 1`, `tr(P ρ-) = 0` (scaled: `8` and `0`). -/
theorem rho_separated :
    Sym4 rhoP ∧ Sym4 rhoM ∧ tr4 id4 rhoP = 4 ∧ tr4 id4 rhoM = 4 ∧
    tr4 rhoP delta = 4 ∧ tr4 rhoM delta = -4 ∧
    (∀ i j, mul4 rhoP rhoP i j = 2 * rhoP i j) ∧ tr4 rhoP rhoP = 8 ∧ tr4 rhoP rhoM = 0 := by
  unfold Sym4; decide

/-- The second copy of the witness (`ρ± = I/4 ± Δ/8`, scaled by 8: `2I ± Δ`): same product
statistics by `real_product_orthogonality`, and `tr(P ρ±) = 3/4, 1/4` (scaled by 16: `12`, `4`). -/
theorem rho_eighth_pair :
    tr4 rhoP (add4 (smul4 2 id4) delta) = 12 ∧ tr4 rhoP (sub4 (smul4 2 id4) delta) = 4 := by
  decide

/-- The real local symmetric basis `E00, E11, E01 + E10`. -/
def symBasis : Fin 3 → Mat2
  | 0 => mat2 (row2 1 0) (row2 0 0)
  | 1 => mat2 (row2 0 0) (row2 0 1)
  | 2 => mat2 (row2 0 1) (row2 1 0)

/-- The products of real symmetric local observables miss exactly one symmetric direction:
a symmetric `4 x 4` integer matrix orthogonal to the nine basis products is a multiple of
`Δ`. So the product span has codimension one in `Sym_4` (rank 9 against 10). -/
theorem hidden_direction_unique (S : Mat4) (hS : Sym4 S)
    (h : ∀ a b : Fin 3, tr4 S (kron (symBasis a) (symBasis b)) = 0) :
    ∀ i j, S i j = S 0 3 * delta i j := by
  have e00 := h 0 0; have e01 := h 0 1; have e02 := h 0 2
  have e10 := h 1 0; have e11 := h 1 1; have e12 := h 1 2
  have e20 := h 2 0; have e21 := h 2 1; have e22 := h 2 2
  have s01 := hS 0 1; have s02 := hS 0 2; have s03 := hS 0 3
  have s12 := hS 1 2; have s13 := hS 1 3; have s23 := hS 2 3
  simp only [tr4, sum4, kron, symBasis, mat2, row2, hi, lo, Int.mul_zero, Int.mul_one,
    Int.add_zero, Int.zero_add] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  intro i j
  match i, j with
  | 0, 0 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 0, 1 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 0, 2 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 0, 3 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 1, 0 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 1, 1 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 1, 2 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 1, 3 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 2, 0 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 2, 1 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 2, 2 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 2, 3 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 3, 0 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 3, 1 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 3, 2 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega
  | 3, 3 => simp only [delta, kron, Ymat, mat2, row2, hi, lo]; omega

/-! ## Part C. A Pauli `Y` needs `i` -/

def mul2 (A B : Mat2) : Mat2 := fun i j => sum2 fun k => A i k * B k j
def Xmat : Mat2 := mat2 (row2 0 1) (row2 1 0)
def Zmat : Mat2 := mat2 (row2 1 0) (row2 0 (-1))
def id2 : Mat2 := mat2 (row2 1 0) (row2 0 1)
def Anticommute (R S : Mat2) : Prop := ∀ i j, mul2 R S i j + mul2 S R i j = 0

/-- An integer `2 x 2` matrix anticommuting with `X` and `Z` has zero diagonal and is skew:
`R = b [[0, 1], [-1, 0]]`. -/
theorem anticommute_XZ_forces_skew (R : Mat2) (hX : Anticommute R Xmat) (hZ : Anticommute R Zmat) :
    R 0 0 = 0 ∧ R 1 1 = 0 ∧ R 1 0 = -R 0 1 := by
  have x00 := hX 0 0; have x01 := hX 0 1
  have z00 := hZ 0 0; have z11 := hZ 1 1
  simp only [mul2, sum2, Xmat, Zmat, mat2, row2] at x00 x01 z00 z11
  exact ⟨by omega, by omega, by omega⟩

/-- No integer `2 x 2` matrix, symmetric or not, squares to `k^2 I` with `k ≠ 0` and
anticommutes with both `X` and `Z`. With `k` a common denominator this is the cleared form of:
no rational (so no real-rational) matrix `R` has `R^2 = I` and anticommutes with `X` and `Z`. -/
theorem no_real_pauli_y (k : Int) (hk : k ≠ 0) :
    ¬ ∃ R : Mat2, (∀ i j, mul2 R R i j = k * k * id2 i j) ∧ Anticommute R Xmat ∧
      Anticommute R Zmat := by
  rintro ⟨R, hsq, hX, hZ⟩
  obtain ⟨h0, _, h2⟩ := anticommute_XZ_forces_skew R hX hZ
  have e := hsq 0 0
  simp only [mul2, sum2, id2, mat2, row2] at e
  rw [h0, h2] at e
  have hb := int_sq_nonneg (R 0 1)
  have hkk : k * k ≠ 0 := Int.mul_ne_zero hk hk
  have hk2 := int_sq_nonneg k
  simp only [Int.mul_neg, Int.mul_zero, Int.zero_add, Int.mul_one] at e
  omega

/-- Dropping the `X` condition leaves a real solution: `X` itself squares to `I` and
anticommutes with `Z`. -/
theorem real_solution_without_X :
    Sym2 Xmat ∧ (∀ i j, mul2 Xmat Xmat i j = id2 i j) ∧ Anticommute Xmat Zmat := by
  unfold Sym2 Anticommute; decide

/-! ## Part D. Gaussian integers and `4 x 4` Gaussian matrices -/

/-- `Z[i]`, the exact numerators of `Q(i)` after clearing denominators. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GI
def add (z w : GI) : GI := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GI) : GI := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GI) : GI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def neg (z : GI) : GI := ⟨-z.re, -z.im⟩
def conj (z : GI) : GI := ⟨z.re, -z.im⟩
def normSq (z : GI) : Int := z.re * z.re + z.im * z.im
def ofInt (n : Int) : GI := ⟨n, 0⟩
def zero : GI := ⟨0, 0⟩

theorem gi_ext {z w : GI} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all
end GI

open GI

local infixl:65 " +ᵍ " => GI.add
local infixl:65 " -ᵍ " => GI.sub
local infixl:70 " *ᵍ " => GI.mul

abbrev GV2 := Fin 2 → GI
abbrev GV4 := Fin 4 → GI
abbrev GM2 := Fin 2 → Fin 2 → GI
abbrev GM4 := Fin 4 → Fin 4 → GI

def gsum2 (f : Fin 2 → GI) : GI := f 0 +ᵍ f 1
def gsum4 (f : Fin 4 → GI) : GI := f 0 +ᵍ f 1 +ᵍ f 2 +ᵍ f 3
def ofIntM (A : Mat4) : GM4 := fun i j => ofInt (A i j)
def ofIntM2 (A : Mat2) : GM2 := fun i j => ofInt (A i j)
def gkron (A B : GM2) : GM4 := fun i j => A (hi i) (hi j) *ᵍ B (lo i) (lo j)
def vkron (a b : GV2) : GV4 := fun i => a (hi i) *ᵍ b (lo i)
def gtr4 (A B : GM4) : GI := gsum4 fun i => gsum4 fun j => A i j *ᵍ B j i
def gmul2 (A B : GM2) : GM2 := fun i j => gsum2 fun k => A i k *ᵍ B k j
def gmul4 (A B : GM4) : GM4 := fun i j => gsum4 fun k => A i k *ᵍ B k j
def gadd4 (A B : GM4) : GM4 := fun i j => A i j +ᵍ B i j
def gnsmul4 (c : Nat) (A : GM4) : GM4 := fun i j => ofInt (c : Int) *ᵍ A i j
def gzero4 : GM4 := fun _ _ => zero
/-- `v† M v` and the rank-one matrix `v v†`. -/
def quad4 (M : GM4) (v : GV4) : GI := gsum4 fun i => gsum4 fun j => conj (v i) *ᵍ M i j *ᵍ v j
def outer4 (v : GV4) : GM4 := fun i j => v i *ᵍ conj (v j)
def grow2 (a b : GI) : Fin 2 → GI
  | 0 => a | 1 => b
def gmat2 (r0 r1 : Fin 2 → GI) : GM2
  | 0 => r0 | 1 => r1

/-! ### D1. Complex local observables see the real hidden direction -/

/-- `σ_y = [[0, -i], [i, 0]]`. -/
def sigmaY : GM2 := gmat2 (grow2 zero ⟨0, -1⟩) (grow2 ⟨0, 1⟩ zero)

/-- `σ_y` is Hermitian, squares to `I`, anticommutes with `X` and `Z`, and has imaginary
entries; `σ_y ⊗ σ_y = -Δ`, so the complex local product `σ_y ⊗ σ_y` gives
`tr(Δ σ_y⊗σ_y) = -4 ≠ 0` on the direction that every real product misses. -/
theorem sigmaY_complex_witness :
    (∀ i j, sigmaY i j = conj (sigmaY j i)) ∧
    (∀ i j, gmul2 sigmaY sigmaY i j = ofIntM2 id2 i j) ∧
    (∀ i j, gmul2 sigmaY (ofIntM2 Xmat) i j +ᵍ gmul2 (ofIntM2 Xmat) sigmaY i j = zero) ∧
    (∀ i j, gmul2 sigmaY (ofIntM2 Zmat) i j +ᵍ gmul2 (ofIntM2 Zmat) sigmaY i j = zero) ∧
    (sigmaY 0 1).im ≠ 0 ∧
    (∀ i j, gkron sigmaY sigmaY i j = ofIntM (smul4 (-1) delta) i j) ∧
    gtr4 (ofIntM delta) (gkron sigmaY sigmaY) = ofInt (-4) := by
  decide

/-! ### D2. An entanglement witness separating the Bell state from its dephased mixture -/

/-- `2 ρ_B = |00 + 11⟩⟨00 + 11|`, `2 ρ_C = |00⟩⟨00| + |11⟩⟨11|` and the scaled witness
`2 F = I - 2 ρ_B` (`F = I/2 - ρ_B`, the partial transpose of the singlet projector). -/
def bell2 : Mat4 := mat4 (row4 1 0 0 1) (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 0 0 1)
def mixC2 : Mat4 := mat4 (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 1)
def witness2 : Mat4 := mat4 (row4 0 0 0 (-1)) (row4 0 1 0 0) (row4 0 0 1 0) (row4 (-1) 0 0 0)

/-- Lagrange identity: on an unnormalised product vector `a ⊗ b` over `Z[i]`,
`⟨a⊗b| 2F |a⊗b⟩ = |conj(a0) b1 - conj(a1) b0|^2 ≥ 0`. -/
theorem witness_on_product (a b : GV2) :
    quad4 (ofIntM witness2) (vkron a b) =
      ofInt (normSq (conj (a 0) *ᵍ b 1 -ᵍ conj (a 1) *ᵍ b 0)) := by
  apply GI.gi_ext <;>
  simp only [quad4, gsum4, vkron, witness2, ofIntM, ofInt, mat4, row4, hi, lo, normSq, conj,
    GI.add, GI.mul, GI.sub] <;>
  ltt_acring

theorem gtr4_outer (M : GM4) (v : GV4) : gtr4 M (outer4 v) = quad4 M v := by
  apply GI.gi_ext <;>
  simp only [gtr4, quad4, outer4, gsum4, conj, GI.add, GI.mul] <;>
  ltt_acring

theorem gtr4_add (M A B : GM4) : gtr4 M (gadd4 A B) = gtr4 M A +ᵍ gtr4 M B := by
  apply GI.gi_ext <;>
  simp only [gtr4, gadd4, gsum4, GI.add, GI.mul] <;>
  ltt_acring

theorem gtr4_nsmul (M A : GM4) (c : Nat) :
    gtr4 M (gnsmul4 c A) = ofInt (c : Int) *ᵍ gtr4 M A := by
  apply GI.gi_ext <;>
  simp only [gtr4, gnsmul4, gsum4, ofInt, GI.add, GI.mul] <;>
  ltt_acring

/-- A nonnegative integer mixture of unnormalised product projectors `|a⊗b⟩⟨a⊗b|`. Any
finite separable decomposition over `Q(i)` with nonnegative rational weights becomes one of
these after clearing denominators. -/
def mixture : List (Nat × GV2 × GV2) → GM4
  | [] => gzero4
  | (c, a, b) :: L => gadd4 (gnsmul4 c (outer4 (vkron a b))) (mixture L)

theorem witness_nonneg_on_mixtures (L : List (Nat × GV2 × GV2)) :
    0 ≤ (gtr4 (ofIntM witness2) (mixture L)).re := by
  induction L with
  | nil => simp only [mixture, gtr4, gzero4, gsum4, zero, GI.add, GI.mul]; decide
  | cons x L ih =>
    obtain ⟨c, a, b⟩ := x
    simp only [mixture, gtr4_add, gtr4_nsmul, gtr4_outer, witness_on_product]
    generalize (conj (a 0) *ᵍ b 1 -ᵍ conj (a 1) *ᵍ b 0) = z
    simp only [GI.add, GI.mul, ofInt, normSq, Int.mul_zero, Int.sub_zero]
    have hn := int_sq_nonneg z.re
    have hm := int_sq_nonneg z.im
    have hc : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
    have := Int.mul_nonneg hc (Int.add_nonneg hn hm)
    omega

/-- The Bell state is not a nonnegative mixture of product projectors: no positive integer
multiple of `2 ρ_B` equals a `mixture`, because the witness gives `tr(2F · 2ρ_B) = -2 < 0`
and is nonnegative on every mixture. -/
theorem bell_not_separable (c : Nat) (hc : 0 < c) (L : List (Nat × GV2 × GV2)) :
    gnsmul4 c (ofIntM bell2) ≠ mixture L := by
  intro h
  have h1 := witness_nonneg_on_mixtures L
  rw [← h, gtr4_nsmul] at h1
  have hv : gtr4 (ofIntM witness2) (ofIntM bell2) = ofInt (-2) := by decide
  rw [hv] at h1
  simp only [GI.mul, ofInt, Int.mul_zero, Int.sub_zero] at h1
  omega

/-- The Bell state and the classical mixture give the same computational-basis table, the
mixture is an explicit product mixture, and the witness gives `0` on it. The displayed
computation in the source (`qm_071`, line 225) gives `1/4`, an arithmetic slip; the source's own
note on the next lines gives `0`, as here. -/
theorem bell_mixture_collision :
    (∀ i, bell2 i i = mixC2 i i) ∧
    (∀ i j, ofIntM mixC2 i j = mixture [(1, grow2 ⟨1, 0⟩ zero, grow2 ⟨1, 0⟩ zero),
      (1, grow2 zero ⟨1, 0⟩, grow2 zero ⟨1, 0⟩)] i j) ∧
    gtr4 (ofIntM witness2) (ofIntM mixC2) = zero ∧ (∃ i j, bell2 i j ≠ mixC2 i j) := by
  refine ⟨by decide, by decide, by decide, ⟨0, 3, by decide⟩⟩

/-- Coefficient determinant of a two-qubit vector `(x00, x01, x10, x11)`. -/
def coeffDet (x : GV4) : GI := x 0 *ᵍ x 3 -ᵍ x 1 *ᵍ x 2

theorem product_coeffDet_zero (a b : GV2) : coeffDet (vkron a b) = zero := by
  apply GI.gi_ext <;>
  simp only [coeffDet, vkron, hi, lo, zero, GI.sub, GI.mul] <;>
  ltt_acring

/-- `(|00⟩ + |01⟩ + |10⟩ - |11⟩)/2` has a uniform computational-basis table but coefficient
determinant `-1/2 ≠ 0` (scaled: `-2 k^2`), so no nonzero integer multiple is a product. -/
def psiUniform : GV4 := fun i => ofInt (row4 1 1 1 (-1) i)

theorem uniform_table_entangled :
    (∀ i, normSq (psiUniform i) = 1) ∧
    ∀ (k : Int), k ≠ 0 → ∀ a b : GV2, vkron a b ≠ fun i => ofInt k *ᵍ psiUniform i := by
  refine ⟨by decide, ?_⟩
  intro k hk a b h
  have h0 := product_coeffDet_zero a b
  rw [h] at h0
  have h1 : (coeffDet fun i => ofInt k *ᵍ psiUniform i).re = -(k * k) - k * k := by
    simp only [coeffDet, psiUniform, row4, ofInt, GI.sub, GI.mul]
    ltt_ring
  rw [h0] at h1
  have h2 : k * k = 0 := by simp only [zero] at h1; omega
  rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> exact hk h3

/-- A finite catalogue is not the product set: `φ(ρ) = -Re ρ_{00,11}` is `0` on the four
computational product projectors and `-1/4` on `|++⟩⟨++|` (scaled by 4: `-1`), which is a
product state. -/
def plusPlus4 : Mat4 := mat4 (row4 1 1 1 1) (row4 1 1 1 1) (row4 1 1 1 1) (row4 1 1 1 1)
def basisProj (k : Fin 4) : Mat4 := fun i j => if i = k ∧ j = k then 1 else 0

theorem catalogue_exclusion_not_entanglement :
    (∀ k, -(basisProj k 0 3) = 0) ∧ -(plusPlus4 0 3) = -1 ∧
    (∀ i j, plusPlus4 i j = kron (mat2 (row2 1 1) (row2 1 1)) (mat2 (row2 1 1) (row2 1 1)) i j) := by
  decide

/-- Product defect of a `2 x 2` weight table: `W w_ab - r_a c_b = ± det w` at every cell,
with `W` the total, `r` the row sums and `c` the column sums. So the defect vanishes exactly
when the determinant does. -/
theorem table_defect (w00 w01 w10 w11 : Int) :
    let W := w00 + w01 + w10 + w11
    let det := w00 * w11 - w01 * w10
    W * w00 - (w00 + w01) * (w00 + w10) = det ∧
    W * w01 - (w00 + w01) * (w01 + w11) = -det ∧
    W * w10 - (w10 + w11) * (w00 + w10) = -det ∧
    W * w11 - (w10 + w11) * (w01 + w11) = det := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ltt_ring

/-! ### D3. Countermodels for the tensor-reconstruction premises -/

/-- Partial transpose on the first factor: `Γ(M)_{(a,b),(a',b')} = M_{(a',b),(a,b')}`. -/
def idx : Fin 2 → Fin 2 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3
def ptA (M : Mat4) : Mat4 := fun i j => M (idx (hi j) (lo i)) (idx (hi i) (lo j))
def swapM : Mat4 := mat4 (row4 1 0 0 0) (row4 0 0 1 0) (row4 0 1 0 0) (row4 0 0 0 1)
/-- Controlled shift `C|a,b⟩ = |a, a + b mod 2⟩`. -/
def cshift : Mat4 := mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 0 1) (row4 0 0 1 0)
def transpose4 (A : Mat4) : Mat4 := fun i j => A j i
def conjBy (U A : Mat4) : Mat4 := mul4 (mul4 U A) (transpose4 U)
/-- Scaled seed `2 (|+⟩⟨+| ⊗ |0⟩⟨0|)`. -/
def seed2 : Mat4 := kron (mat2 (row2 1 1) (row2 1 1)) (mat2 (row2 1 0) (row2 0 0))
def twisted (A : Mat4) : Mat4 := ptA (conjBy cshift (ptA A))
def dephase (A : Mat4) : Mat4 := fun i j => if i = j then A i j else 0

/-- `Γ(2 ρ_B) = SWAP` (so `W = Γ(B) = SWAP/2`), and the singlet direction gives
`⟨01 - 10| SWAP |01 - 10⟩ = -2` (for `W`: `-1`): the partial transpose of `B` is not
positive. `C` is a permutation (`C^T C = I`) mapping the separable seed to `2 ρ_B`, and
`C^T SWAP C` is negative on `|-, 1⟩`: the separable cone fails forward closure and the
block-positive cone fails inverse closure. -/
theorem cone_countermodels :
    (∀ i j, ptA bell2 i j = swapM i j) ∧
    quadR swapM (row4 0 1 (-1) 0) = -2 ∧
    (∀ i j, mul4 (transpose4 cshift) cshift i j = id4 i j) ∧
    (∀ i j, conjBy cshift seed2 i j = bell2 i j) ∧
    quadR (conjBy (transpose4 cshift) swapM) (row4 0 1 0 (-1)) = -2 := by
  decide

/-- `SWAP` is block positive: `⟨a⊗b| SWAP |a⊗b⟩ = |⟨a, b⟩|^2` on product vectors over `Z[i]`. -/
theorem swap_block_positive (a b : GV2) :
    quad4 (ofIntM swapM) (vkron a b) = ofInt (normSq (conj (a 0) *ᵍ b 0 +ᵍ conj (a 1) *ᵍ b 1)) := by
  apply GI.gi_ext <;>
  simp only [quad4, gsum4, vkron, swapM, ofIntM, ofInt, mat4, row4, hi, lo, normSq, conj,
    GI.add, GI.mul] <;>
  ltt_acring

/-- `2 |+i⟩⟨+i| = [[1, -i], [i, 1]]`. -/
def plusI2 : GM2 := gmat2 (grow2 ⟨1, 0⟩ ⟨0, -1⟩) (grow2 ⟨0, 1⟩ ⟨1, 0⟩)

/-- The twisted gate `Γ ∘ Ad_C ∘ Γ` and the dephased gate agree with `Ad_C` on every
computational-basis input, yet coherent product tests separate them: on the seed,
`|+i⟩⟨+i| ⊗ |+i⟩⟨+i|` gives `0` for `Ad_C` and `1/2` for the twisted gate (scaled by 8: `0`
and `4`), and `|+⟩⟨+| ⊗ |+⟩⟨+|` gives `1/2` before dephasing and `1/4` after (scaled by 8:
`4` and `2`). Dephasing is not injective: it identifies `2 ρ_B` with `2 ρ_C`. -/
theorem calibration_countermodels :
    (∀ k i j, twisted (basisProj k) i j = conjBy cshift (basisProj k) i j) ∧
    (∀ k i j, dephase (conjBy cshift (basisProj k)) i j = conjBy cshift (basisProj k) i j) ∧
    gtr4 (gkron plusI2 plusI2) (ofIntM (conjBy cshift seed2)) = ofInt 0 ∧
    gtr4 (gkron plusI2 plusI2) (ofIntM (twisted seed2)) = ofInt 4 ∧
    tr4 plusPlus4 (conjBy cshift seed2) = 4 ∧
    tr4 plusPlus4 (dephase (conjBy cshift seed2)) = 2 ∧
    (∀ i j, dephase bell2 i j = dephase mixC2 i j) := by
  decide

/-! ### D4. Local operations on `B` do not signal to `A` -/

def gidx (a b : Fin 2) : Fin 4 := idx a b
/-- Partial trace over `B`. -/
def ptraceB (ρ : GM4) : GM2 := fun a a' => gsum2 fun b => ρ (gidx a b) (gidx a' b)
/-- `(I ⊗ V) ρ (I ⊗ V)†`. -/
def localB (V : GM2) (ρ : GM4) : GM4 := fun i j =>
  gsum2 fun b1 => gsum2 fun b2 =>
    V (lo i) b1 *ᵍ ρ (gidx (hi i) b1) (gidx (hi j) b2) *ᵍ conj (V (lo j) b2)
/-- Partial trace weighted by a `2 x 2` matrix `M`: `Σ M_{b2 b1} ρ_{(a,b1),(a',b2)}`. -/
def ptraceW (M : GM2) (ρ : GM4) : GM2 := fun a a' =>
  gsum2 fun b1 => gsum2 fun b2 => M b2 b1 *ᵍ ρ (gidx a b1) (gidx a' b2)
def gadj2 (V : GM2) : GM2 := fun i j => conj (V j i)

theorem ptrace_localB (V : GM2) (ρ : GM4) :
    ∀ a a', ptraceB (localB V ρ) a a' = ptraceW (gmul2 (gadj2 V) V) ρ a a' := by
  intro a a'
  apply GI.gi_ext <;>
  simp only [ptraceB, localB, ptraceW, gmul2, gadj2, gsum2, gidx, idx, hi, lo, conj, GI.add,
    GI.mul] <;>
  (match a, a' with
   | 0, 0 => ltt_acring
   | 0, 1 => ltt_acring
   | 1, 0 => ltt_acring
   | 1, 1 => ltt_acring)

theorem ptraceW_scalar (s : Int) (ρ : GM4) :
    ∀ a a', ptraceW (ofIntM2 (fun i j => s * id2 i j)) ρ a a' = ofInt s *ᵍ ptraceB ρ a a' := by
  intro a a'
  apply GI.gi_ext <;>
  simp only [ptraceW, ptraceB, ofIntM2, ofInt, id2, mat2, row2, gsum2, GI.add, GI.mul] <;>
  ltt_acring

/-- No signalling: if `V† V = s I` (a unitary when `s = 1`; a rational unitary scaled by its
common denominator `k` has `s = k^2`), then `tr_B((I⊗V) ρ (I⊗V)†) = s tr_B ρ` for every
`4 x 4` matrix `ρ` over `Z[i]`. -/
theorem no_signalling (V : GM2) (s : Int) (hV : ∀ i j, gmul2 (gadj2 V) V i j = ofInt (s * id2 i j))
    (ρ : GM4) : ∀ a a', ptraceB (localB V ρ) a a' = ofInt s *ᵍ ptraceB ρ a a' := by
  intro a a'
  rw [ptrace_localB]
  have hM : gmul2 (gadj2 V) V = ofIntM2 (fun i j => s * id2 i j) := by
    funext i j; exact hV i j
  rw [hM, ptraceW_scalar]

def gadd2 (A B : GM2) : GM2 := fun i j => A i j +ᵍ B i j
def kraus : List GM2 → GM4 → GM4
  | [], _ => gzero4
  | V :: L, ρ => gadd4 (localB V ρ) (kraus L ρ)
def krausSum : List GM2 → GM2
  | [] => fun _ _ => zero
  | V :: L => gadd2 (gmul2 (gadj2 V) V) (krausSum L)

theorem ptraceB_add (A B : GM4) (a a' : Fin 2) :
    ptraceB (gadd4 A B) a a' = ptraceB A a a' +ᵍ ptraceB B a a' := by
  apply GI.gi_ext <;> simp only [ptraceB, gadd4, gsum2, GI.add] <;> ltt_acring

theorem ptraceW_add (M N : GM2) (ρ : GM4) (a a' : Fin 2) :
    ptraceW (gadd2 M N) ρ a a' = ptraceW M ρ a a' +ᵍ ptraceW N ρ a a' := by
  apply GI.gi_ext <;> simp only [ptraceW, gadd2, gsum2, GI.add, GI.mul] <;> ltt_acring

theorem ptraceB_kraus (L : List GM2) (ρ : GM4) (a a' : Fin 2) :
    ptraceB (kraus L ρ) a a' = ptraceW (krausSum L) ρ a a' := by
  induction L with
  | nil =>
    apply GI.gi_ext <;> simp only [kraus, krausSum, ptraceB, ptraceW, gzero4, zero, gsum2,
      GI.add, GI.mul] <;> ltt_acring
  | cons V L ih =>
    simp only [kraus, krausSum, ptraceB_add, ptraceW_add, ih, ptrace_localB]

/-- No signalling for a channel on `B` with Kraus operators `L` and `Σ V† V = s I`. -/
theorem no_signalling_channel (L : List GM2) (s : Int)
    (hL : ∀ i j, krausSum L i j = ofInt (s * id2 i j)) (ρ : GM4) :
    ∀ a a', ptraceB (kraus L ρ) a a' = ofInt s *ᵍ ptraceB ρ a a' := by
  intro a a'
  rw [ptraceB_kraus]
  have hM : krausSum L = ofIntM2 (fun i j => s * id2 i j) := by
    funext i j; exact hL i j
  rw [hM, ptraceW_scalar]

/-! ### D5. One diagonal phase entangles; local operations keep the determinant zero -/

def det2 (M : GM2) : GI := M 0 0 *ᵍ M 1 1 -ᵍ M 0 1 *ᵍ M 1 0
def transpose2 (M : GM2) : GM2 := fun i j => M j i
/-- `2 q M_u` for `u = p / q` (`p ∈ Z[i]`, `q ∈ Z`): `[[q, q], [q, p]]`, the scaled
coefficient matrix of `ψ_u = (1, 1, 1, u)/2`. -/
def coeffU (p : GI) (q : Int) : GM2 := gmat2 (grow2 (ofInt q) (ofInt q)) (grow2 (ofInt q) p)
def IsProduct (M : GM2) : Prop := ∃ a b : GV2, ∀ i j, M i j = a i *ᵍ b j
def gsmul2 (k : Int) (M : GM2) : GM2 := fun i j => ofInt k *ᵍ M i j
/-- The scaled phase gate `q diag(1, 1, 1, u) = diag(q, q, q, p)` on coefficient matrices. -/
def phaseGate (p : GI) (q : Int) (M : GM2) : GM2 :=
  gmat2 (grow2 (ofInt q *ᵍ M 0 0) (ofInt q *ᵍ M 0 1)) (grow2 (ofInt q *ᵍ M 1 0) (p *ᵍ M 1 1))

/-- `det(2q M_u) = q (p - q)`, i.e. `det M_u = (u - 1)/4`. -/
theorem det_coeffU (p : GI) (q : Int) : det2 (coeffU p q) = ofInt q *ᵍ (p -ᵍ ofInt q) := by
  apply GI.gi_ext <;>
  simp only [det2, coeffU, gmat2, grow2, ofInt, GI.sub, GI.mul] <;> ltt_acring

theorem product_det_zero (M : GM2) (h : IsProduct M) : det2 M = zero := by
  obtain ⟨a, b, hab⟩ := h
  simp only [det2, hab]
  apply GI.gi_ext <;> simp only [zero, GI.sub, GI.mul] <;> ltt_acring

theorem det_gsmul (k : Int) (M : GM2) : det2 (gsmul2 k M) = ofInt (k * k) *ᵍ det2 M := by
  apply GI.gi_ext <;> simp only [det2, gsmul2, ofInt, GI.sub, GI.mul] <;> ltt_acring

/-- `ψ_u` is a product (some nonzero integer multiple of its scaled coefficient matrix
factors over `Z[i]`, equivalently it factors over `Q(i)`) exactly when `u = 1`. -/
theorem psiU_product_iff (p : GI) (q : Int) (hq : q ≠ 0) :
    (∃ k : Int, k ≠ 0 ∧ IsProduct (gsmul2 k (coeffU p q))) ↔ p = ofInt q := by
  constructor
  · rintro ⟨k, hk, hprod⟩
    have h := product_det_zero _ hprod
    rw [det_gsmul, det_coeffU] at h
    have hre := congrArg GI.re h
    have him := congrArg GI.im h
    simp only [ofInt, zero, GI.sub, GI.mul, Int.zero_mul, Int.sub_zero, Int.add_zero] at hre him
    have hkq : k * k * q ≠ 0 := by
      intro e
      rcases Int.mul_eq_zero.mp e with e | e
      · rcases Int.mul_eq_zero.mp e with e | e <;> exact hk e
      · exact hq e
    have r1 : k * k * (q * (p.re - q)) = (k * k * q) * (p.re - q) := by ltt_ring
    have r2 : k * k * (q * p.im) = (k * k * q) * p.im := by ltt_ring
    rw [r1] at hre
    rw [r2] at him
    have e1 : p.re - q = 0 := by
      rcases Int.mul_eq_zero.mp hre with e | e
      · exact absurd e hkq
      · exact e
    have e2 : p.im = 0 := by
      rcases Int.mul_eq_zero.mp him with e | e
      · exact absurd e hkq
      · exact e
    apply GI.gi_ext
    · simp only [ofInt]; omega
    · simp only [ofInt]; exact e2
  · intro h
    refine ⟨1, by decide, grow2 (ofInt 1) (ofInt 1), grow2 (ofInt q) (ofInt q), ?_⟩
    intro i j
    rw [h]
    match i, j with
    | 0, 0 => apply GI.gi_ext <;> simp only [gsmul2, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 0, 1 => apply GI.gi_ext <;> simp only [gsmul2, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 1, 0 => apply GI.gi_ext <;> simp only [gsmul2, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 1, 1 => apply GI.gi_ext <;> simp only [gsmul2, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring

/-- Squared concurrence `4 |det M_u|^2 = |u - 1|^2 / 4`: scaled, `|det(2q M_u)|^2 =
q^2 |p - q|^2`. At `u = (3 + 4i)/5` (`|u| = 1`): `|det(2q M)|^2 = 500` and
`4 |det M_u|^2 = 4 * 500 / (4 q^2)^2 = 1/5`. -/
theorem concurrence_formula (p : GI) (q : Int) :
    normSq (det2 (coeffU p q)) = q * q * normSq (p -ᵍ ofInt q) := by
  rw [det_coeffU]
  simp only [normSq, GI.mul, GI.sub, ofInt]
  ltt_acring

theorem pythagorean_phase :
    normSq ⟨3, 4⟩ = 5 * 5 ∧ normSq (det2 (coeffU ⟨3, 4⟩ 5)) = 500 ∧
    4 * 500 * 5 = (4 * 5 * 5) * (4 * 5 * 5) := by
  decide

theorem det2_mul (X Y : GM2) : det2 (gmul2 X Y) = det2 X *ᵍ det2 Y := by
  apply GI.gi_ext <;> simp only [det2, gmul2, gsum2, GI.sub, GI.mul, GI.add] <;> ltt_acring

theorem det2_transpose (M : GM2) : det2 (transpose2 M) = det2 M := by
  apply GI.gi_ext <;> simp only [det2, transpose2, GI.sub, GI.mul] <;> ltt_acring

theorem gmul_comm (z w : GI) : z *ᵍ w = w *ᵍ z := by
  apply GI.gi_ext <;> simp only [GI.mul] <;> ltt_ring

theorem gmul_assoc (x y z : GI) : x *ᵍ y *ᵍ z = x *ᵍ (y *ᵍ z) := by
  apply GI.gi_ext <;> simp only [GI.mul] <;> ltt_acring

/-- `det(A M B^T) = det A det M det B` for all `2 x 2` matrices over `Z[i]`, so local
operations `A ⊗ B` keep `det M = 0`. -/
theorem det_local_action (A M B : GM2) :
    det2 (gmul2 A (gmul2 M (transpose2 B))) = det2 A *ᵍ det2 M *ᵍ det2 B := by
  rw [det2_mul, det2_mul, det2_transpose, gmul_assoc]

theorem local_ops_keep_product_det (A M B : GM2) (h : det2 M = zero) :
    det2 (gmul2 A (gmul2 M (transpose2 B))) = zero := by
  rw [det_local_action, h]
  apply GI.gi_ext <;> simp only [zero, GI.mul] <;> ltt_ring

/-- The scaled diagonal phase gate maps the product vector `ψ_1` (`coeffU (ofInt 1) 1`, all
ones) to `2q ψ_u`, whose determinant `q (p - q)` is nonzero for `u ≠ 1`. -/
theorem phase_gate_entangles (p : GI) (q : Int) :
    (∀ i j, phaseGate p q (coeffU (ofInt 1) 1) i j = coeffU p q i j) ∧
    det2 (coeffU (ofInt 1) 1) = zero ∧
    (q ≠ 0 → p ≠ ofInt q → det2 (coeffU p q) ≠ zero) := by
  refine ⟨?_, by decide, ?_⟩
  · intro i j
    match i, j with
    | 0, 0 => apply GI.gi_ext <;> simp only [phaseGate, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 0, 1 => apply GI.gi_ext <;> simp only [phaseGate, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 1, 0 => apply GI.gi_ext <;> simp only [phaseGate, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
    | 1, 1 => apply GI.gi_ext <;> simp only [phaseGate, coeffU, gmat2, grow2, ofInt, GI.mul] <;> ltt_ring
  · intro hq hp hdet
    apply hp
    have hre := congrArg GI.re hdet
    have him := congrArg GI.im hdet
    rw [det_coeffU] at hre him
    simp only [ofInt, zero, GI.sub, GI.mul, Int.zero_mul, Int.sub_zero, Int.add_zero] at hre him
    have e1 : p.re - q = 0 := by
      rcases Int.mul_eq_zero.mp hre with e | e
      · exact absurd e hq
      · exact e
    have e2 : p.im = 0 := by
      rcases Int.mul_eq_zero.mp him with e | e
      · exact absurd e hq
      · exact e
    apply GI.gi_ext
    · simp only [ofInt]; omega
    · simp only [ofInt]; exact e2

/-! ## Part E. The bilinear Kronecker interface on `Bool × Bool` -/

/-- Kronecker deltas on `Bool` and on `Bool × Bool`. -/
def dlt (i q : Bool) : Int := if i = q then 1 else 0
def dlt2 (i q : Bool × Bool) : Int := if i = q then 1 else 0
/-- The pointwise product `(u ⊗ v)(a, b) = u a * v b`. -/
def tensor (u v : Bool → Int) : Bool × Bool → Int := fun p => u p.1 * v p.2

/-- A combining rule that is additive in each argument and sends Kronecker deltas to
Kronecker deltas (`E(δ_i, δ_j) = δ_(i,j)`). No homogeneity is assumed. -/
structure AdditiveKronecker where
  embed : (Bool → Int) → (Bool → Int) → (Bool × Bool → Int)
  add_left : ∀ u1 u2 v p, embed (fun q => u1 q + u2 q) v p = embed u1 v p + embed u2 v p
  add_right : ∀ u v1 v2 p, embed u (fun q => v1 q + v2 q) p = embed u v1 p + embed u v2 p
  kronecker : ∀ i j p, embed (dlt i) (dlt j) p = dlt2 (i, j) p

/-- An additive map `Int → Int` is multiplication by its value at `1`. -/
theorem additive_int_linear (f : Int → Int) (h : ∀ a b, f (a + b) = f a + f b) (c : Int) :
    f c = c * f 1 := by
  have h0 : f 0 = 0 := by have := h 0 0; simp only [Int.add_zero] at this; omega
  have hnat : ∀ n : Nat, f n = n * f 1 := by
    intro n
    induction n with
    | zero => rw [Int.natCast_zero, h0, Int.zero_mul]
    | succ k ih =>
      rw [Int.natCast_succ, h, ih, Int.add_mul, Int.one_mul]
  cases c with
  | ofNat n => exact hnat n
  | negSucc n =>
    have e2 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [e2]
    have hs := h (-((n + 1 : Nat) : Int)) ((n + 1 : Nat) : Int)
    have e : -((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) = 0 := by omega
    rw [e, h0, hnat] at hs
    rw [Int.neg_mul]
    omega

/-- Over `Int`, additivity in the left argument already gives `Int`-homogeneity. -/
theorem smul_left_of_add (E : AdditiveKronecker) (c : Int) (u v : Bool → Int) (p : Bool × Bool) :
    E.embed (fun q => c * u q) v p = c * E.embed u v p := by
  have := additive_int_linear (fun c => E.embed (fun q => c * u q) v p) (by
    intro a b
    have e : (fun q => (a + b) * u q) = (fun q => a * u q + b * u q) := by
      funext q; exact Int.add_mul a b (u q)
    simp only [e]; exact E.add_left _ _ v p) c
  simp only [Int.one_mul] at this
  exact this

theorem smul_right_of_add (E : AdditiveKronecker) (c : Int) (u v : Bool → Int) (p : Bool × Bool) :
    E.embed u (fun q => c * v q) p = c * E.embed u v p := by
  have := additive_int_linear (fun c => E.embed u (fun q => c * v q) p) (by
    intro a b
    have e : (fun q => (a + b) * v q) = (fun q => a * v q + b * v q) := by
      funext q; exact Int.add_mul a b (v q)
    simp only [e]; exact E.add_right u _ _ p) c
  simp only [Int.one_mul] at this
  exact this

theorem bool_expand (u : Bool → Int) :
    u = fun q => u false * dlt false q + u true * dlt true q := by
  funext q; cases q <;> simp [dlt]

/-- Uniqueness: an additive Kronecker-normalised rule is the pointwise product. -/
theorem additive_kronecker_unique (E : AdditiveKronecker) (u v : Bool → Int) (p : Bool × Bool) :
    E.embed u v p = tensor u v p := by
  rw [bool_expand u, bool_expand v]
  rw [E.add_left, smul_left_of_add, smul_left_of_add, E.add_right, E.add_right,
    smul_right_of_add, smul_right_of_add, smul_right_of_add, smul_right_of_add,
    E.kronecker, E.kronecker, E.kronecker, E.kronecker]
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> simp [tensor, dlt, dlt2]

/-- The source interface (additivity, homogeneity and Kronecker tags in both arguments)
determines the product too; its homogeneity fields are implied by additivity. -/
structure BilinearKroneckerEmbed extends AdditiveKronecker where
  smul_left : ∀ (c : Int) u v p, embed (fun q => c * u q) v p = c * embed u v p
  smul_right : ∀ (c : Int) u v p, embed u (fun q => c * v q) p = c * embed u v p

theorem embed_eq_tensor (E : BilinearKroneckerEmbed) (u v : Bool → Int) (p : Bool × Bool) :
    E.embed u v p = tensor u v p :=
  additive_kronecker_unique E.toAdditiveKronecker u v p

/-- The tensor product itself satisfies the interface. -/
def tensorEmbed : BilinearKroneckerEmbed where
  embed := tensor
  add_left := fun u1 u2 v p => Int.add_mul (u1 p.1) (u2 p.1) (v p.2)
  add_right := fun u v1 v2 p => Int.mul_add (u p.1) (v1 p.2) (v2 p.2)
  kronecker := fun i j p => by
    obtain ⟨a, b⟩ := p
    cases i <;> cases j <;> cases a <;> cases b <;> decide
  smul_left := fun c u v p => by
    show c * u p.1 * v p.2 = c * (u p.1 * v p.2)
    exact Int.mul_assoc _ _ _
  smul_right := fun c u v p => by
    show u p.1 * (c * v p.2) = c * (u p.1 * v p.2)
    rw [← Int.mul_assoc, Int.mul_comm (u p.1) c, Int.mul_assoc]

/-- Rival with a collapsed tag: `dumpRight(u, v)(a, false) = u a (v false + v true)`,
`(a, true) ↦ 0`. -/
def dumpRight (u v : Bool → Int) : Bool × Bool → Int
  | (a, false) => u a * (v false + v true)
  | (_, true) => 0

/-- `dumpRight` is additive and homogeneous in both arguments, its tag collapses the second
factor (`E(δ_i, δ_j) = δ_(i, false)`), and it differs from the product at `(δ_0, δ_1)` on
`(false, true)` (`0` against `1`). So the Kronecker tag cannot be weakened to a collapsed
tag. -/
theorem dumpRight_rival :
    (∀ u1 u2 v p, dumpRight (fun q => u1 q + u2 q) v p = dumpRight u1 v p + dumpRight u2 v p) ∧
    (∀ u v1 v2 p, dumpRight u (fun q => v1 q + v2 q) p = dumpRight u v1 p + dumpRight u v2 p) ∧
    (∀ (c : Int) u v p, dumpRight (fun q => c * u q) v p = c * dumpRight u v p) ∧
    (∀ (c : Int) u v p, dumpRight u (fun q => c * v q) p = c * dumpRight u v p) ∧
    (∀ i j p, dumpRight (dlt i) (dlt j) p = dlt2 (i, false) p) ∧
    dumpRight (dlt false) (dlt true) (false, true) = 0 ∧
    tensor (dlt false) (dlt true) (false, true) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro u1 u2 v p; obtain ⟨a, b⟩ := p
    cases b
    · exact Int.add_mul (u1 a) (u2 a) _
    · rfl
  · intro u v1 v2 p; obtain ⟨a, b⟩ := p
    cases b
    · show u a * ((v1 false + v2 false) + (v1 true + v2 true)) =
        u a * (v1 false + v1 true) + u a * (v2 false + v2 true)
      ltt_ring
    · rfl
  · intro c u v p; obtain ⟨a, b⟩ := p
    cases b
    · exact Int.mul_assoc c (u a) _
    · exact (Int.mul_zero c).symm
  · intro c u v p; obtain ⟨a, b⟩ := p
    cases b
    · show u a * (c * v false + c * v true) = c * (u a * (v false + v true))
      ltt_ring
    · exact (Int.mul_zero c).symm
  · intro i j p; obtain ⟨a, b⟩ := p
    cases i <;> cases j <;> cases a <;> cases b <;> decide

/-- Rival without left additivity: `gateLeft(u, v)(a, b) = (if u (!a) = 0 then u a else 0) v b`.
It is homogeneous in both arguments, additive on the right and Kronecker-normalised, and it
differs from the product at `u = (1, 1)`, `v = δ_false`. So left additivity cannot be
dropped. -/
def gateLeft (u v : Bool → Int) : Bool × Bool → Int :=
  fun p => (if u (!p.1) = 0 then u p.1 else 0) * v p.2

theorem gateLeft_rival :
    (∀ u v1 v2 p, gateLeft u (fun q => v1 q + v2 q) p = gateLeft u v1 p + gateLeft u v2 p) ∧
    (∀ (c : Int) u v p, gateLeft (fun q => c * u q) v p = c * gateLeft u v p) ∧
    (∀ (c : Int) u v p, gateLeft u (fun q => c * v q) p = c * gateLeft u v p) ∧
    (∀ i j p, gateLeft (dlt i) (dlt j) p = dlt2 (i, j) p) ∧
    gateLeft (fun _ => 1) (dlt false) (false, false) = 0 ∧
    tensor (fun _ => 1) (dlt false) (false, false) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro u v1 v2 p
    simp only [gateLeft]
    exact Int.mul_add _ _ _
  · intro c u v p
    simp only [gateLeft]
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases hu : u (!p.1) = 0
      · have : c * u (!p.1) = 0 := by rw [hu, Int.mul_zero]
        rw [if_pos this, if_pos hu]
        exact Int.mul_assoc c (u p.1) (v p.2)
      · have : c * u (!p.1) ≠ 0 := by
          intro e; rcases Int.mul_eq_zero.mp e with e | e
          · exact hc e
          · exact hu e
        rw [if_neg this, if_neg hu, Int.zero_mul, Int.mul_zero]
  · intro c u v p
    simp only [gateLeft]
    ltt_ring
  · intro i j p; obtain ⟨a, b⟩ := p
    cases i <;> cases j <;> cases a <;> cases b <;> decide

/-- The rival `u ⊠' v = (v_0 + v_1) u` into `Z^2` is not covariant under the local unitary
`Z` on the second factor: no map `W` satisfies `u ⊠' (Z v) = W (u ⊠' v)` for all `u, v`. -/
def sumRival (u v : Bool → Int) : Bool → Int := fun a => (v false + v true) * u a
def zflip (v : Bool → Int) : Bool → Int := fun q => if q then -v q else v q

theorem sumRival_not_covariant :
    ¬ ∃ W : (Bool → Int) → (Bool → Int), ∀ u v, sumRival u (zflip v) = W (sumRival u v) := by
  rintro ⟨W, hW⟩
  have h0 := congrFun (hW (dlt false) (dlt false)) false
  have h1 := congrFun (hW (dlt false) (dlt true)) false
  have e : sumRival (dlt false) (dlt true) = sumRival (dlt false) (dlt false) := by
    funext a; cases a <;> decide
  rw [e] at h1
  have v0 : sumRival (dlt false) (zflip (dlt false)) false = 1 := by decide
  have v1 : sumRival (dlt false) (zflip (dlt true)) false = -1 := by decide
  rw [v0] at h0
  rw [v1] at h1
  omega

/-- The product is covariant: `u ⊗ (Z v) = (I ⊗ Z)(u ⊗ v)`. -/
theorem tensor_covariant (u v : Bool → Int) (p : Bool × Bool) :
    tensor u (zflip v) p = (if p.2 then -tensor u v p else tensor u v p) := by
  obtain ⟨a, b⟩ := p
  cases b <;> simp [tensor, zflip, Int.mul_neg]

end WitnessedDifference.LocalTomographyTensor
