import WitnessedDifference.ClassicalCorner

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ShadowPhaseBlindDescent.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Classical shadow and phase-blind descent

Sources (read only, reconstructed here, not copied):
* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `dag/derivations/09_finite_hilbert/sources/qm_122_finite_hilbert_boundary_from_primitive_difference.md`
  (Theorem 3.2, sections 4.1 and 4.2, 5.2),
  `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md` (sections 1.4, 1.6),
  `dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics.md` (section 11.1),
  `dag/derivations/08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md`
  (Theorems 1, 2a, 3, 4, 5, 7), `dag/derivations/08_l1_to_l2/sources/hilbert_walk.yaml` (H010),
  `dag/derivations/08_l1_to_l2/tfq_0300_descent_compatible_maps_stay_row_sparse.md`,
  `dag/derivations/08_l1_to_l2/tfq_0302_phase_averaged_shadow_under_declared_phases.md`,
  `dag/derivations/11_finite_qm_dynamics/tfq_0248_finite_history_decoherence_matrix.md`,
  `dag/derivations/12_finite_qm_structure/sources/qm_043_gellmann_hartle_cochain_decoherence.md`
  (sections 2 to 5), `dag/derivations/12_finite_qm_structure/sources/finite_quantum_foundations_proofs.md`
  (sections 3.3, 3.4), `lean4/DerivationDagQMClosure.lean`, `code/rust/src/finite_probability/classical_instrument.rs`.
* PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`, under `code/rust/`:
  `core_quantum_physics/src/phase_blind_quotient.rs`, `core_quantum_physics/src/phase_averaged_shadow.rs`,
  `core_quantum_physics/src/population_shadow.rs`, `core_finite_probability/src/classical_instrument.rs`,
  `core_finite_probability/src/signed_representation.rs`, `core_wdp/src/stochastic_package.rs`, and the tests
  `tests/core_finite_probability/signed_representation_classification.rs`,
  `tests/core_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs`,
  `tests/core_quantum_physics/channels/channels_as_stochastic_kernels.rs`,
  `tests/core_quantum_physics/channels/trace_norm_transport_audit.rs`,
  `tests/core_quantum_physics/representation/gell_mann_hartle_decoherence.rs`.

Layer: structural obstruction (which linear maps descend to the classical report, and which
summaries fail to compose) together with formal distinction on decided fixtures. It is not an
operational specification and not a performed witnessing; no physical reading is given to
phases, populations or histories.

Content.
1. Row-intensity descent. Over `Int`, `descendsSq_iff_rowSparse`: the population report
   `(Mu)_i^2` is a function of `(u_j^2)_j` exactly when every row of `M` has at most one nonzero
   entry (necessity from `e_j + e_k` against `e_j - e_k`, a cross term `4 m_ij m_ik`). Over
   `Z[i]` (the carrier `GaussInt` of `ClassicalCorner`), `descendsG_iff_rowSparseG`, whose
   necessity also uses `e_j + i e_k` against `e_j - i e_k`; `i_twist_needed` shows the real pair
   alone does not separate `[[1, i]]`. Projective form: `descendsRay_iff_rowSparse` for the
   normalised report with the zero vector retained as its own point;
   `onesMat_descendsCross_not_rowSparse` shows the characterisation fails without that point
   (`[[1, 1], [1, 1]]` sends every input it does not annihilate to one ray). The two-row
   mixing fixture is `hadamard_not_descends` (`(1, 1)`, `(1, -1)` to `(4, 0)`, `(0, 4)`).
2. Population kernels. `population_action`: the diagonal of `A Diag(p) A^T` is `K_A p` with
   `K_A(j | i) = A_ji^2`. `popK_mul_of_colSparse`: kernels compose when the first map is
   column-sparse. Without that hypothesis they do not: `hadamard_population_composition_fails`
   (`K_H` idempotent, `K_(H^2) = I`) and `rotation_population_composition_fails`
   (`R` then `R^T` is the identity, the kernel product is `[[337, 288], [288, 337]] / 625`).
3. Sign and phase averages. `rademacher_sign_average`: summing `(sum_i s_i A_i)^2` over all
   `2^n` sign vectors gives `2^n sum A_i^2`. For a declared `PhaseList` (unit Gaussian
   integers with zero sum, for example `mu2` and `mu4`), `phase_average_readout` and
   `phase_average_inner_product` give `sum_D |<u, D c>|^2 = |G|^n sum_j |u_j|^2 |c_j|^2`,
   `phase_coefficient` gives `sum_g g_j conj(g_k) = |G|^n [j = k]`, and
   `phase_average_dephases`: the sum of `D rho D*` over the `|G|^n` diagonal unitaries is
   `|G|^n` times the diagonal part of `rho` (a sum, not an average, so no division).
   `correlated_phase_keeps_cross_terms`: with one common phase the cross term `96` survives.
4. The l1 additivity locus. `l1_additive_iff`: `||x + y||_1 = ||x||_1 + ||y||_1` exactly when
   `x_i y_i >= 0` for every `i` (scalar form `iabs_add_eq_iff`).
5. Stochastic l1 contraction. `stochastic_l1_contraction`: a nonnegative matrix with column
   sums `d` has `||T x||_1 <= d ||x||_1` on signed vectors; `averaging_kernel_strict`.
6. Coarse-graining residual. `coarse_grain_residual`: for a Hermitian `D` over `Z[i]` and real
   weights `c`, `sum c_j c_k D_jk` is real and exceeds `sum c_j^2 D_jj` by twice the upper sum of
   `c_j c_k Re D_jk`; `weak_decoherence_additive`; `weak_decoherence_not_tensor_stable`
   (only the Gaussian product `(i b)(i b') = - b b'`; no Kronecker composite is formed).
7. Classical instruments. `forget_law`: `U(L o K) = U(L) U(K)` for nonadaptive composition;
   `colsum_mmul`; `local_instrument_keeps_marginal`. Countermodels:
   `adaptive_differs_from_each_continuation` (the source fixture),
   `adaptive_not_of_product_form` (no matrix `L` gives `L U(K)` equal to the adaptive map),
   `postselection_changes_marginal`.
8. Mixtures of deterministic maps, any size. `funWeight_total` and
   `mixture_of_functions_general`: with `w_f = prod_j T[f(j)][j]` over all `f : Fin n -> Fin m`,
   the weights sum to `d^n` and `sum_f w_f [f(j0) = i0] = T[i0][j0]` (Int-scaled by `d`).
9. Signed hidden models. `blockMass_total`, `report_state_iff` (bookkeeping),
   `descends_iff_lumpable` (a signed transfer matrix descends to the report blocks exactly
   when it is lumpable), `descends_markov_iff` (to a report map with nonnegative transitions
   exactly when lumpable with nonnegative block row sums), `quotient_forgetting_markov` (for an
   instrument whose outcomes are lumpable with nonnegative block row sums and whose hidden rows
   have mass `d`, the forgotten report map is nonnegative with row mass `d` on hit blocks;
   `blockRow_row_mass` is the sum regrouping), `signed_expectation_bound`
   (`|sum w f| <= B (W + 2 N)`), fixtures `shear_report_fixtures`,
   `column_shear_mass_not_stochastic`, `badLump_not_lumpable`, `signed_hidden_fair_report`.
10. Normalisation fibres. `normalisation_fibres_are_rays` (fibres of direct normalisation are
   positive scalar rays), `same_normalisation_same_total`, `same_norm_iff_unit_factor`
   (equal `|.|^2` exactly when the amplitudes differ by a unit of `Q(i)`, in cleared form).

Admissions: `S0_lean_core_host`; the chosen carriers (vectors `Fin n -> Int`, Gaussian
integers as `ClassicalCorner.GaussInt`, finite sums written by hand); rational data enter
only after clearing denominators (an Int-scaled matrix with column sums `d` stands for the
rational matrix divided by `d`), so nothing is claimed over the reals or the complex numbers;
the declared sector basis and the quadratic readout `|.|^2`; the declared phase list; the
report map (lumpability descent needs no block representatives: the first member of
each hit block is found by search); `DecidableEq` on `Fin`, `Int` and `GaussInt`.

Restated relative to the sources: (1) the forgetting law is `U(L o K) = U(L) U(K)` in the
column convention; (2) the source adaptive fixture is only different from each declared
continuation and from their average, since the reset continuation reproduces it; the module
adds `adaptive_not_of_product_form`; (3) the fibres of the normalised shadow are phase classes
times positive scalars, and exact phase classes only at equal totals; (4) the projective
row-sparsity claim holds only with the zero point retained; (5) the phase average is stated for
any unit list with zero sum, which covers `{1, -1}` and `{1, i, -1, -i}`, and only as a
sufficient condition; (6) the decoherence residual is stated for a Hermitian form with real
coarse-graining weights, the trace form `D_jk = Tr(C_j rho C_k*)`, its positivity and the
completeness premise are checked in exact Python, not here.

Not carried here: descent through the normalised ray over `Z[i]` (`descendsRay_iff_rowSparse`
is over Int); the weak-decoherence tensor example on actual decoherence matrices with a
Kronecker product and its composite residual `- 2 b b'`; the Haar (continuous) phase average; the claim that a stochastic matrix has a
stochastic left inverse only when it is a permutation for general `n` (on main only for the
2 x 2 fixtures of `ClassicalCorner`); the classical instrument word laws beyond `ClassicalPackage`;
the conditional-expectation laws of the diagonal map, the channel shadow fixtures, the
measure-and-prepare lift and the Gaussian or rational preimage tests of simplex points, which are
exact Python checks (`scripts/check_shadow_descent.py`).

No minimum or bound is claimed except the two inequalities `stochastic_l1_contraction` and
`signed_expectation_bound`, both upper bounds over all inputs of the stated carrier, with no
optimality claim.
-/

namespace WitnessedDifference.ShadowPhaseBlindDescent

open WitnessedDifference.ClassicalCorner

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-! ## Finite sums and products over `Fin n`, written by hand -/

/-- `fsum n f = f 0 + ... + f (n-1)`, peeling the last index. -/
def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

/-- `fprod n f = f 0 * ... * f (n-1)`. -/
def fprod : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => fprod n (fun i => f i.castSucc) * f (Fin.last n)

theorem fsum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  have : f = g := funext h
  rw [this]

theorem fprod_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    fprod n f = fprod n g := by
  have : f = g := funext h
  rw [this]

theorem fsum_add (n : Nat) (f g : Fin n → Int) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem fsum_neg (n : Nat) (f : Fin n → Int) :
    fsum n (fun i => - f i) = - fsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem fsum_sub (n : Nat) (f g : Fin n → Int) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  have h := fsum_add n f (fun i => - g i)
  rw [fsum_neg] at h
  rw [show (fun i => f i - g i) = (fun i => f i + - g i) from funext (fun i => by omega), h]
  omega

theorem fsum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem fsum_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) from funext (fun i => Int.mul_comm _ _),
    fsum_mul_left, Int.mul_comm]

theorem fsum_zero (n : Nat) (f : Fin n → Int) (h : ∀ i, f i = 0) : fsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => h _), h]
    rfl

theorem fsum_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [fsum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last n)
    omega

theorem fsum_le (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : fsum n f ≤ fsum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [fsum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _)
    have h2 := h (Fin.last n)
    omega

/-- A sum of nonnegative terms is zero exactly when every term is zero. -/
theorem fsum_eq_zero_iff (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    fsum n f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · induction n with
    | zero => intro _ i; exact i.elim0
    | succ n ih =>
      intro hs i
      simp only [fsum] at hs
      have h1 := fsum_nonneg n (fun i => f i.castSucc) (fun i => h _)
      have h2 := h (Fin.last n)
      have hl : f (Fin.last n) = 0 := by omega
      have hr : fsum n (fun i => f i.castSucc) = 0 := by omega
      have hall := ih (fun i => f i.castSucc) (fun i => h _) hr
      by_cases hi : i.val < n
      · have := hall ⟨i.val, hi⟩
        have heq : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [heq] at this
        exact this
      · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [heq]; exact hl
  · intro h0
    exact fsum_zero n f h0

theorem single_le_fsum (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ fsum n f := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [fsum]
    have h1 := fsum_nonneg n (fun i => f i.castSucc) (fun i => h _)
    by_cases hj : j.val < n
    · have := ih (fun i => f i.castSucc) (fun i => h _) ⟨j.val, hj⟩
      have heq : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
      rw [heq] at this
      have h2 := h (Fin.last n)
      omega
    · have heq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      rw [heq]; omega

/-- Indicator sums on the value of the index. -/
theorem fsum_ite_val (n k : Nat) (a : Int) :
    fsum n (fun i => if i.val = k then a else 0) = if k < n then a else 0 := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases h1 : k < n
    · have h2 : n ≠ k := by omega
      have h3 : k < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n = k
      · subst h2; simp
      · have h3 : ¬ k < n + 1 := by omega
        simp [h1, h2, h3]

/-- `sum_i [i = j] a = a`. -/
theorem fsum_single (n : Nat) (j : Fin n) (a : Int) :
    fsum n (fun i => if i = j then a else 0) = a := by
  have h := fsum_ite_val n j.val a
  rw [if_pos j.isLt] at h
  refine Eq.trans (fsum_congr ?_) h
  intro i
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (congrArg Fin.val hij)]
  · rw [if_neg hij, if_neg (fun hv => hij (Fin.ext hv))]

/-- `sum_i [i = j] f i = f j`. -/
theorem fsum_pick (n : Nat) (j : Fin n) (f : Fin n → Int) :
    fsum n (fun i => if i = j then f i else 0) = f j := by
  refine Eq.trans (fsum_congr ?_) (fsum_single n j (f j))
  intro i
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, hij]
  · rw [if_neg hij, if_neg hij]

/-- Interchange of a finite double sum. -/
theorem fsum_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    exact (fsum_zero n _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [fsum_add n (fun j => fsum m (fun i => f i.castSucc j)) (fun j => f (Fin.last m) j)]

theorem fprod_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ fprod n f := by
  induction n with
  | zero => show (0 : Int) ≤ 1; decide
  | succ n ih =>
    simp only [fprod]
    exact Int.mul_nonneg (ih _ (fun i => h _)) (h _)

theorem fprod_mul (n : Nat) (f g : Fin n → Int) :
    fprod n (fun i => f i * g i) = fprod n f * fprod n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fprod]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    int_ring

theorem fprod_const (n : Nat) (c : Int) : fprod n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [fprod]
  | succ n ih =>
    simp only [fprod]
    rw [ih, Int.pow_succ]

/-- A product with one marked factor `a` and every other factor `d`, times `d`, is `a * d^n`. -/
theorem fprod_mark (n : Nat) (j : Fin n) (a d : Int) :
    fprod n (fun i => if i = j then a else d) * d = a * d ^ n := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [fprod]
    by_cases hj : j.val < n
    · have hne : Fin.last n ≠ j := fun h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      rw [if_neg hne]
      have e : (fun i : Fin n => if i.castSucc = j then a else d) =
          (fun i : Fin n => if i = ⟨j.val, hj⟩ then a else d) := by
        funext i
        have : (i.castSucc = j) ↔ (i = ⟨j.val, hj⟩) :=
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa using this),
           fun h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩
        by_cases hi : i = ⟨j.val, hj⟩
        · rw [if_pos (this.2 hi), if_pos hi]
        · rw [if_neg (fun h => hi (this.1 h)), if_neg hi]
      rw [e]
      calc fprod n (fun i => if i = ⟨j.val, hj⟩ then a else d) * d * d
          = (fprod n (fun i => if i = ⟨j.val, hj⟩ then a else d) * d) * d := rfl
        _ = a * d ^ n * d := by rw [ih ⟨j.val, hj⟩]
        _ = a * d ^ (n + 1) := by rw [Int.pow_succ, Int.mul_assoc]
    · have heq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      subst heq
      rw [if_pos rfl]
      have e : (fun i : Fin n => if i.castSucc = Fin.last n then a else d) = (fun _ => d) := by
        funext i
        rw [if_neg (fun h => by have := congrArg Fin.val h; simp [Fin.last] at this; omega)]
      rw [e, fprod_const, Int.pow_succ]
      int_ring

/-- A product with one factor zero is zero. -/
theorem fprod_eq_zero (n : Nat) (f : Fin n → Int) (j : Fin n) (h : f j = 0) : fprod n f = 0 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [fprod]
    by_cases hj : j.val < n
    · have := ih (fun i => f i.castSucc) ⟨j.val, hj⟩
        (by have heq : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
            simp only [heq]; exact h)
      rw [this, Int.zero_mul]
    · have heq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      rw [← heq, h, Int.mul_zero]

/-! ## Sums over a declared finite list and over all functions into it -/

/-- `lsum L φ = sum_{t in L} φ t`. -/
def lsum {β : Type} : List β → (β → Int) → Int
  | [], _ => 0
  | t :: L, φ => φ t + lsum L φ

theorem lsum_add {β : Type} (L : List β) (φ ψ : β → Int) :
    lsum L (fun t => φ t + ψ t) = lsum L φ + lsum L ψ := by
  induction L with
  | nil => rfl
  | cons t L ih => simp only [lsum]; rw [ih]; omega

theorem lsum_mul_left {β : Type} (L : List β) (c : Int) (φ : β → Int) :
    lsum L (fun t => c * φ t) = c * lsum L φ := by
  induction L with
  | nil => simp [lsum]
  | cons t L ih => simp only [lsum]; rw [ih, Int.mul_add]

theorem lsum_mul_right {β : Type} (L : List β) (c : Int) (φ : β → Int) :
    lsum L (fun t => φ t * c) = lsum L φ * c := by
  rw [show (fun t => φ t * c) = (fun t => c * φ t) from funext (fun t => Int.mul_comm _ _),
    lsum_mul_left, Int.mul_comm]

theorem lsum_const {β : Type} (L : List β) (c : Int) :
    lsum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [lsum]
  | cons t L ih =>
    simp only [lsum, List.length_cons]
    rw [ih]; push_cast; int_ring

theorem lsum_congr {β : Type} (L : List β) (φ ψ : β → Int) (h : ∀ t ∈ L, φ t = ψ t) :
    lsum L φ = lsum L ψ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [lsum]
    rw [h t (List.mem_cons_self), ih (fun s hs => h s (List.mem_cons_of_mem t hs))]

/-- Extend `g : Fin n → β` by the value `t` at the new last index. -/
def ext {β : Type} {n : Nat} (g : Fin n → β) (t : β) : Fin (n + 1) → β :=
  fun i => if h : i.val < n then g ⟨i.val, h⟩ else t

theorem ext_castSucc {β : Type} {n : Nat} (g : Fin n → β) (t : β) (i : Fin n) :
    ext g t i.castSucc = g i := by
  simp [ext]

theorem ext_last {β : Type} {n : Nat} (g : Fin n → β) (t : β) :
    ext g t (Fin.last n) = t := by
  simp [ext]

/-- The sum of `F g` over all `g : Fin n → β` with every value in the list `L`
(each function enumerated once per choice of list positions). -/
def fnSum {β : Type} (L : List β) : (n : Nat) → ((Fin n → β) → Int) → Int
  | 0, F => F (fun i => i.elim0)
  | n + 1, F => fnSum L n (fun g => lsum L (fun t => F (ext g t)))

theorem fnSum_congr {β : Type} (L : List β) (n : Nat) (F G : (Fin n → β) → Int)
    (h : ∀ g, F g = G g) : fnSum L n F = fnSum L n G := by
  have : F = G := funext h
  rw [this]

theorem fnSum_add {β : Type} (L : List β) (n : Nat) (F G : (Fin n → β) → Int) :
    fnSum L n (fun g => F g + G g) = fnSum L n F + fnSum L n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fnSum]
    rw [← ih]
    apply fnSum_congr
    intro g
    exact lsum_add L _ _

theorem fnSum_mul_left {β : Type} (L : List β) (n : Nat) (c : Int) (F : (Fin n → β) → Int) :
    fnSum L n (fun g => c * F g) = c * fnSum L n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fnSum]
    rw [← ih]
    apply fnSum_congr
    intro g
    exact lsum_mul_left L c _

theorem fnSum_const {β : Type} (L : List β) (n : Nat) (c : Int) :
    fnSum L n (fun _ => c) = (L.length : Int) ^ n * c := by
  induction n generalizing c with
  | zero => simp [fnSum]
  | succ n ih =>
    simp only [fnSum]
    rw [show (fun (_ : Fin n → β) => lsum L (fun _ => c)) = (fun _ => (L.length : Int) * c) from
      funext (fun _ => lsum_const L c), ih, Int.pow_succ]
    int_ring

/-- Sum over all functions of a product of coordinate factors is the product of the
coordinate sums. -/
theorem fnSum_prod {β : Type} (L : List β) (n : Nat) (φ : Fin n → β → Int) :
    fnSum L n (fun g => fprod n (fun j => φ j (g j))) = fprod n (fun j => lsum L (φ j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fnSum, fprod]
    have e : ∀ g : Fin n → β,
        lsum L (fun t => fprod n (fun i => φ i.castSucc (ext g t i.castSucc)) *
          φ (Fin.last n) (ext g t (Fin.last n))) =
        fprod n (fun i => φ i.castSucc (g i)) * lsum L (φ (Fin.last n)) := by
      intro g
      simp only [ext_castSucc, ext_last]
      exact lsum_mul_left L _ _
    rw [fnSum_congr L n _ _ e]
    have h2 := fnSum_mul_left L n (lsum L (φ (Fin.last n)))
      (fun g => fprod n (fun i => φ i.castSucc (g i)))
    rw [show (fun g : Fin n → β => fprod n (fun i => φ i.castSucc (g i)) *
        lsum L (φ (Fin.last n))) = (fun g => lsum L (φ (Fin.last n)) *
        fprod n (fun i => φ i.castSucc (g i))) from funext (fun _ => Int.mul_comm _ _), h2,
      ih (fun i => φ i.castSucc), Int.mul_comm]

/-- Matrix-vector product over `Int`. -/
def mv {m n : Nat} (M : Fin m → Fin n → Int) (u : Fin n → Int) : Fin m → Int :=
  fun i => fsum n (fun j => M i j * u j)

/-- Matrix product over `Int`. -/
def mmul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    Fin m → Fin n → Int :=
  fun i j => fsum k (fun l => A i l * B l j)

/-- The basis vector `e_j`. -/
def basisVec {n : Nat} (j : Fin n) : Fin n → Int := fun l => if l = j then 1 else 0

/-- `c e_j + d e_k`. -/
def pairVec {n : Nat} (j k : Fin n) (c d : Int) : Fin n → Int :=
  fun l => c * basisVec j l + d * basisVec k l

theorem fsum_mul_basis (n : Nat) (f : Fin n → Int) (j : Fin n) :
    fsum n (fun l => f l * basisVec j l) = f j := by
  refine Eq.trans (fsum_congr ?_) (fsum_pick n j f)
  intro l
  simp only [basisVec]
  by_cases h : l = j
  · rw [if_pos h, if_pos h, Int.mul_one]
  · rw [if_neg h, if_neg h, Int.mul_zero]

theorem mv_pairVec {m n : Nat} (M : Fin m → Fin n → Int) (j k : Fin n) (c d : Int) (i : Fin m) :
    mv M (pairVec j k c d) i = M i j * c + M i k * d := by
  simp only [mv, pairVec]
  have e : ∀ l, M i l * (c * basisVec j l + d * basisVec k l) =
      (c * M i l) * basisVec j l + (d * M i l) * basisVec k l := by intro l; int_ring
  rw [fsum_congr e, fsum_add, fsum_mul_basis n (fun l => c * M i l) j,
    fsum_mul_basis n (fun l => d * M i l) k]
  int_ring

/-! ## Row-sparse descent of the population report over `Int` -/

/-- Every row has at most one nonzero entry. -/
def RowSparse {m n : Nat} (M : Fin m → Fin n → Int) : Prop :=
  ∀ i j k, M i j ≠ 0 → M i k ≠ 0 → j = k

/-- Equal populations: `u_j^2 = v_j^2` for every coordinate. -/
def SameSquares {n : Nat} (u v : Fin n → Int) : Prop := ∀ j, u j * u j = v j * v j

/-- `M` descends to the population report: equal input populations give equal output
populations. -/
def DescendsSq {m n : Nat} (M : Fin m → Fin n → Int) : Prop :=
  ∀ u v : Fin n → Int, SameSquares u v → SameSquares (mv M u) (mv M v)

/-- For a row with at most one nonzero entry, the square of the output is the
population-weighted sum `sum_j a_j^2 u_j^2`. -/
theorem sq_sum_of_sparse (n : Nat) (a u : Fin n → Int)
    (ha : ∀ j k, a j ≠ 0 → a k ≠ 0 → j = k) :
    fsum n (fun j => a j * u j) * fsum n (fun j => a j * u j) =
      fsum n (fun j => a j * a j * (u j * u j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    by_cases hl : a (Fin.last n) = 0
    · rw [hl]
      simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
      exact ih (fun j => a j.castSucc) (fun j => u j.castSucc)
        (fun j k hj hk => Fin.ext (by have := congrArg Fin.val (ha _ _ hj hk); simpa using this))
    · have hz : ∀ i : Fin n, a i.castSucc = 0 := by
        intro i
        by_cases hi : a i.castSucc = 0
        · exact hi
        · have := congrArg Fin.val (ha _ _ hi hl)
          simp [Fin.last] at this; omega
      rw [fsum_zero n (fun j => a j.castSucc * u j.castSucc) (fun j => by rw [hz j]; int_ring),
        fsum_zero n (fun j => a j.castSucc * a j.castSucc * (u j.castSucc * u j.castSucc))
          (fun j => by rw [hz j]; int_ring)]
      int_ring

theorem descendsSq_of_rowSparse {m n : Nat} (M : Fin m → Fin n → Int) (h : RowSparse M) :
    DescendsSq M := by
  intro u v huv i
  simp only [mv]
  rw [sq_sum_of_sparse n (M i) u (h i), sq_sum_of_sparse n (M i) v (h i)]
  exact fsum_congr (fun j => by rw [huv j])

theorem pairVec_sameSquares {n : Nat} (j k : Fin n) (hjk : j ≠ k) (c d : Int) :
    SameSquares (pairVec j k c d) (pairVec j k c (-d)) := by
  intro l
  simp only [pairVec, basisVec]
  by_cases h1 : l = j
  · have h2 : l ≠ k := fun h => hjk (h1 ▸ h)
    rw [if_pos h1, if_neg h2]; int_ring
  · by_cases h2 : l = k
    · rw [if_neg h1, if_pos h2]; int_ring
    · rw [if_neg h1, if_neg h2]; simp

theorem rowSparse_of_descendsSq {m n : Nat} (M : Fin m → Fin n → Int) (h : DescendsSq M) :
    RowSparse M := by
  intro i j k hj hk
  by_cases hjk : j = k
  · exact hjk
  · exfalso
    have e := h _ _ (pairVec_sameSquares j k hjk 1 1) i
    rw [mv_pairVec, mv_pairVec] at e
    have hab : M i j * M i k = 0 := by
      have e1 : (M i j * 1 + M i k * 1) * (M i j * 1 + M i k * 1) =
          M i j * M i j + M i j * M i k + M i j * M i k + M i k * M i k := by int_ring
      have e2 : (M i j * 1 + M i k * (-1)) * (M i j * 1 + M i k * (-1)) =
          M i j * M i j - M i j * M i k - M i j * M i k + M i k * M i k := by int_ring
      omega
    rcases Int.mul_eq_zero.mp hab with h0 | h0
    · exact hj h0
    · exact hk h0

/-- Row-intensity descent over `Int`: the population report of `M u` is a function of the
population report of `u` exactly when every row of `M` has at most one nonzero entry. -/
theorem descendsSq_iff_rowSparse {m n : Nat} (M : Fin m → Fin n → Int) :
    DescendsSq M ↔ RowSparse M :=
  ⟨rowSparse_of_descendsSq M, descendsSq_of_rowSparse M⟩

/-- The integer Hadamard mixing map `[[1, 1], [1, -1]]`. -/
def hadamard : Fin 2 → Fin 2 → Int := fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1

/-- The two-row mixing map: equal populations `(1, 1)` and `(1, -1)` go to `(4, 0)` and
`(0, 4)`, so it does not descend. -/
theorem hadamard_not_descends :
    SameSquares (fun _ : Fin 2 => (1 : Int)) (fun j : Fin 2 => if j.val = 1 then -1 else 1) ∧
    (∀ i, mv hadamard (fun _ => 1) i * mv hadamard (fun _ => 1) i = if i.val = 0 then 4 else 0) ∧
    (∀ i, mv hadamard (fun j : Fin 2 => if j.val = 1 then -1 else 1) i *
      mv hadamard (fun j : Fin 2 => if j.val = 1 then -1 else 1) i = if i.val = 0 then 0 else 4) ∧
    ¬ DescendsSq hadamard := by
  refine ⟨by unfold SameSquares; decide, by decide, by decide, fun h => ?_⟩
  have := (descendsSq_iff_rowSparse hadamard).1 h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide)
  exact absurd this (by decide)

/-! ## Row-sparse descent over the Gaussian integers -/

/-- `GaussInt.norm z = 0` forces `z = 0`. -/
theorem gauss_norm_eq_zero (z : GaussInt) (h : GaussInt.norm z = 0) : z.re = 0 ∧ z.im = 0 := by
  simp only [GaussInt.norm] at h
  have h1 := int_sq_nonneg z.re
  have h2 := int_sq_nonneg z.im
  have h3 : z.re * z.re = 0 := by omega
  have h4 : z.im * z.im = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp h3).elim id id, (Int.mul_eq_zero.mp h4).elim id id⟩

theorem gauss_norm_mul (z w : GaussInt) :
    GaussInt.norm (GaussInt.mul z w) = GaussInt.norm z * GaussInt.norm w := by
  simp only [GaussInt.norm, GaussInt.mul]; int_ring

/-- Gaussian matrix-vector product, by real and imaginary parts. -/
def mvG {m n : Nat} (M : Fin m → Fin n → GaussInt) (u : Fin n → GaussInt) : Fin m → GaussInt :=
  fun i => ⟨fsum n (fun j => (GaussInt.mul (M i j) (u j)).re),
            fsum n (fun j => (GaussInt.mul (M i j) (u j)).im)⟩

/-- Every row has at most one entry of nonzero norm. -/
def RowSparseG {m n : Nat} (M : Fin m → Fin n → GaussInt) : Prop :=
  ∀ i j k, GaussInt.norm (M i j) ≠ 0 → GaussInt.norm (M i k) ≠ 0 → j = k

def SameNorms {n : Nat} (u v : Fin n → GaussInt) : Prop :=
  ∀ j, GaussInt.norm (u j) = GaussInt.norm (v j)

def DescendsG {m n : Nat} (M : Fin m → Fin n → GaussInt) : Prop :=
  ∀ u v : Fin n → GaussInt, SameNorms u v → SameNorms (mvG M u) (mvG M v)

theorem norm_sum_of_sparse (n : Nat) (a u : Fin n → GaussInt)
    (ha : ∀ j k, GaussInt.norm (a j) ≠ 0 → GaussInt.norm (a k) ≠ 0 → j = k) :
    GaussInt.norm ⟨fsum n (fun j => (GaussInt.mul (a j) (u j)).re),
                   fsum n (fun j => (GaussInt.mul (a j) (u j)).im)⟩ =
      fsum n (fun j => GaussInt.norm (a j) * GaussInt.norm (u j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun j => a j.castSucc) (fun j => u j.castSucc)
      (fun j k hj hk => Fin.ext (by have := congrArg Fin.val (ha _ _ hj hk); simpa using this))
    simp only [GaussInt.norm] at ih' ⊢
    simp only [fsum]
    by_cases hl : GaussInt.norm (a (Fin.last n)) = 0
    · obtain ⟨h1, h2⟩ := gauss_norm_eq_zero _ hl
      simp only [GaussInt.mul, GaussInt.norm, h1, h2] at ih' ⊢
      rw [show (0 * (u (Fin.last n)).re - 0 * (u (Fin.last n)).im) = 0 by int_ring,
        show (0 * (u (Fin.last n)).im + 0 * (u (Fin.last n)).re) = 0 by int_ring,
        Int.add_zero, Int.add_zero, ih']
      int_ring
    · have hz : ∀ i : Fin n, (a i.castSucc).re = 0 ∧ (a i.castSucc).im = 0 := by
        intro i
        apply gauss_norm_eq_zero
        by_cases hi : GaussInt.norm (a i.castSucc) = 0
        · exact hi
        · have := congrArg Fin.val (ha _ _ hi hl)
          simp [Fin.last] at this; omega
      rw [fsum_zero n (fun j => (GaussInt.mul (a j.castSucc) (u j.castSucc)).re)
          (fun j => by simp only [GaussInt.mul, (hz j).1, (hz j).2]; int_ring),
        fsum_zero n (fun j => (GaussInt.mul (a j.castSucc) (u j.castSucc)).im)
          (fun j => by simp only [GaussInt.mul, (hz j).1, (hz j).2]; int_ring),
        fsum_zero n (fun j => ((a j.castSucc).re * (a j.castSucc).re +
            (a j.castSucc).im * (a j.castSucc).im) *
            ((u j.castSucc).re * (u j.castSucc).re + (u j.castSucc).im * (u j.castSucc).im))
          (fun j => by simp only [(hz j).1, (hz j).2]; int_ring)]
      simp only [GaussInt.mul]
      int_ring

theorem descendsG_of_rowSparseG {m n : Nat} (M : Fin m → Fin n → GaussInt) (h : RowSparseG M) :
    DescendsG M := by
  intro u v huv i
  simp only [mvG]
  rw [norm_sum_of_sparse n (M i) u (h i), norm_sum_of_sparse n (M i) v (h i)]
  exact fsum_congr (fun j => by rw [huv j])

/-- The Gaussian vector `c e_j + d e_k`. -/
def pairVecG {n : Nat} (j k : Fin n) (c d : GaussInt) : Fin n → GaussInt :=
  fun l => if l = j then c else if l = k then d else ⟨0, 0⟩

theorem mvG_pairVecG {m n : Nat} (M : Fin m → Fin n → GaussInt) (j k : Fin n) (hjk : j ≠ k)
    (c d : GaussInt) (i : Fin m) :
    mvG M (pairVecG j k c d) i =
      ⟨(GaussInt.mul (M i j) c).re + (GaussInt.mul (M i k) d).re,
       (GaussInt.mul (M i j) c).im + (GaussInt.mul (M i k) d).im⟩ := by
  simp only [mvG]
  have hre : ∀ l, (GaussInt.mul (M i l) (pairVecG j k c d l)).re =
      (if l = j then (GaussInt.mul (M i l) c).re else 0) +
      (if l = k then (GaussInt.mul (M i l) d).re else 0) := by
    intro l
    simp only [pairVecG]
    by_cases h1 : l = j
    · have h2 : l ≠ k := fun h => hjk (h1 ▸ h)
      rw [if_pos h1, if_pos h1, if_neg h2, Int.add_zero]
    · by_cases h2 : l = k
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Int.zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp [GaussInt.mul]
  have him : ∀ l, (GaussInt.mul (M i l) (pairVecG j k c d l)).im =
      (if l = j then (GaussInt.mul (M i l) c).im else 0) +
      (if l = k then (GaussInt.mul (M i l) d).im else 0) := by
    intro l
    simp only [pairVecG]
    by_cases h1 : l = j
    · have h2 : l ≠ k := fun h => hjk (h1 ▸ h)
      rw [if_pos h1, if_pos h1, if_neg h2, Int.add_zero]
    · by_cases h2 : l = k
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Int.zero_add]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp [GaussInt.mul]
  rw [fsum_congr hre, fsum_congr him, fsum_add, fsum_add,
    fsum_pick n j (fun l => (GaussInt.mul (M i l) c).re),
    fsum_pick n k (fun l => (GaussInt.mul (M i l) d).re),
    fsum_pick n j (fun l => (GaussInt.mul (M i l) c).im),
    fsum_pick n k (fun l => (GaussInt.mul (M i l) d).im)]

theorem pairVecG_sameNorms {n : Nat} (j k : Fin n) (c d d' : GaussInt)
    (hd : GaussInt.norm d = GaussInt.norm d') :
    SameNorms (pairVecG j k c d) (pairVecG j k c d') := by
  intro l
  simp only [pairVecG]
  by_cases h1 : l = j
  · rw [if_pos h1, if_pos h1]
  · by_cases h2 : l = k
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; exact hd
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

theorem rowSparseG_of_descendsG {m n : Nat} (M : Fin m → Fin n → GaussInt) (h : DescendsG M) :
    RowSparseG M := by
  intro i j k hj hk
  by_cases hjk : j = k
  · exact hjk
  · exfalso
    have e1 := h _ _ (pairVecG_sameNorms j k ⟨1, 0⟩ ⟨1, 0⟩ ⟨-1, 0⟩ (by decide)) i
    have e2 := h _ _ (pairVecG_sameNorms j k ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, -1⟩ (by decide)) i
    rw [mvG_pairVecG M j k hjk, mvG_pairVecG M j k hjk] at e1 e2
    generalize M i j = a at e1 e2 hj
    generalize M i k = b at e1 e2 hk
    obtain ⟨ar, ai⟩ := a
    obtain ⟨br, bi⟩ := b
    simp only [GaussInt.norm, GaussInt.mul] at e1 e2 hj hk
    have hP : ar * br + ai * bi = 0 := by
      have q1 : (ar * 1 - ai * 0 + (br * 1 - bi * 0)) * (ar * 1 - ai * 0 + (br * 1 - bi * 0)) +
          (ar * 0 + ai * 1 + (br * 0 + bi * 1)) * (ar * 0 + ai * 1 + (br * 0 + bi * 1)) =
          ar * ar + ai * ai + br * br + bi * bi + (ar * br + ai * bi) + (ar * br + ai * bi) := by int_ring
      have q2 : (ar * 1 - ai * 0 + (br * -1 - bi * 0)) * (ar * 1 - ai * 0 + (br * -1 - bi * 0)) +
          (ar * 0 + ai * 1 + (br * 0 + bi * -1)) * (ar * 0 + ai * 1 + (br * 0 + bi * -1)) =
          ar * ar + ai * ai + br * br + bi * bi - (ar * br + ai * bi) - (ar * br + ai * bi) := by int_ring
      omega
    have hQ : ai * br - ar * bi = 0 := by
      have q1 : (ar * 1 - ai * 0 + (br * 0 - bi * 1)) * (ar * 1 - ai * 0 + (br * 0 - bi * 1)) +
          (ar * 0 + ai * 1 + (br * 1 + bi * 0)) * (ar * 0 + ai * 1 + (br * 1 + bi * 0)) =
          ar * ar + ai * ai + br * br + bi * bi + (ai * br - ar * bi) + (ai * br - ar * bi) := by int_ring
      have q2 : (ar * 1 - ai * 0 + (br * 0 - bi * -1)) * (ar * 1 - ai * 0 + (br * 0 - bi * -1)) +
          (ar * 0 + ai * 1 + (br * -1 + bi * 0)) * (ar * 0 + ai * 1 + (br * -1 + bi * 0)) =
          ar * ar + ai * ai + br * br + bi * bi - (ai * br - ar * bi) - (ai * br - ar * bi) := by int_ring
      omega
    have lag : (ar * ar + ai * ai) * (br * br + bi * bi) =
        (ar * br + ai * bi) * (ar * br + ai * bi) + (ai * br - ar * bi) * (ai * br - ar * bi) := by
      int_ring
    rw [hP, hQ] at lag
    rcases Int.mul_eq_zero.mp (by rw [lag]; rfl) with h0 | h0
    · exact hj h0
    · exact hk h0

/-- Row-intensity descent over `Z[i]`: `|(M u)_i|^2` is a function of `(|u_j|^2)_j` exactly
when every row has at most one nonzero entry. The necessity uses `e_j + e_k` against
`e_j - e_k` and `e_j + i e_k` against `e_j - i e_k`. -/
theorem descendsG_iff_rowSparseG {m n : Nat} (M : Fin m → Fin n → GaussInt) :
    DescendsG M ↔ RowSparseG M :=
  ⟨rowSparseG_of_descendsG M, descendsG_of_rowSparseG M⟩

/-- With real test vectors only, the Gaussian map `[[1, i]]` would pass: `e_0 + e_1` and
`e_0 - e_1` have equal output norm `2`. The `i`-twisted pair separates it. -/
theorem i_twist_needed :
    let M : Fin 1 → Fin 2 → GaussInt := fun _ j => if j.val = 0 then ⟨1, 0⟩ else ⟨0, 1⟩
    GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨1, 0⟩) 0) =
      GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨-1, 0⟩) 0) ∧
    GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨0, 1⟩) 0) ≠
      GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨0, -1⟩) 0) ∧
    ¬ DescendsG M := by
  intro M
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := (descendsG_iff_rowSparseG M).1 h 0 0 1 (by decide) (by decide)
  exact absurd this (by decide)

/-! ## The projective report needs a retained zero point -/

/-- The unnormalised population report `q(u)_j = u_j^2`. -/
def pop {n : Nat} (u : Fin n → Int) : Fin n → Int := fun j => u j * u j

/-- Same normalised report, with denominators cleared: `x_j / sum x = y_j / sum y`. With no
zero point retained, a zero vector is related to every vector. -/
def CrossEq {n : Nat} (x y : Fin n → Int) : Prop := ∀ j, x j * fsum n y = y j * fsum n x

/-- The normalised report with the zero vector retained as its own point. -/
def RayEq {n : Nat} (x y : Fin n → Int) : Prop :=
  CrossEq x y ∧ (fsum n x = 0 ↔ fsum n y = 0)

/-- `M` descends through the zero-retaining normalised population report. -/
def DescendsRay {m n : Nat} (M : Fin m → Fin n → Int) : Prop :=
  ∀ u v : Fin n → Int, RayEq (pop u) (pop v) → RayEq (pop (mv M u)) (pop (mv M v))

/-- `M` descends through the normalised population report without a zero point. -/
def DescendsCross {m n : Nat} (M : Fin m → Fin n → Int) : Prop :=
  ∀ u v : Fin n → Int, CrossEq (pop u) (pop v) → CrossEq (pop (mv M u)) (pop (mv M v))

theorem pop_nonneg {n : Nat} (u : Fin n → Int) (j : Fin n) : 0 ≤ pop u j := int_sq_nonneg _

/-- A nonnegative linear map carries zero-retaining ray equivalence of nonnegative vectors
to ray equivalence. -/
theorem rayEq_mv {m n : Nat} (A : Fin m → Fin n → Int) (x y : Fin n → Int)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (h : RayEq x y) : RayEq (mv A x) (mv A y) := by
  obtain ⟨hc, hz⟩ := h
  by_cases h0 : fsum n x = 0
  · have hx0 := (fsum_eq_zero_iff n x hx).1 h0
    have hy0 := (fsum_eq_zero_iff n y hy).1 (hz.1 h0)
    have ex : ∀ i, mv A x i = 0 := fun i => fsum_zero n _ (fun j => by rw [hx0 j, Int.mul_zero])
    have ey : ∀ i, mv A y i = 0 := fun i => fsum_zero n _ (fun j => by rw [hy0 j, Int.mul_zero])
    refine ⟨fun i => by rw [ex i, ey i, Int.zero_mul, Int.zero_mul], ?_⟩
    rw [fsum_zero m _ ex, fsum_zero m _ ey]
  · have hb0 : fsum n y ≠ 0 := fun e => h0 (hz.2 e)
    -- X_i * beta = Y_i * alpha
    have key : ∀ i, mv A x i * fsum n y = mv A y i * fsum n x := by
      intro i
      simp only [mv]
      rw [← fsum_mul_right, ← fsum_mul_right]
      exact fsum_congr (fun j => by rw [Int.mul_assoc, hc j, Int.mul_assoc])
    have tkey : fsum m (mv A x) * fsum n y = fsum m (mv A y) * fsum n x := by
      rw [← fsum_mul_right, ← fsum_mul_right]
      exact fsum_congr key
    refine ⟨fun i => ?_, ?_⟩
    · apply Int.eq_of_mul_eq_mul_right h0
      calc mv A x i * fsum m (mv A y) * fsum n x
          = mv A x i * (fsum m (mv A y) * fsum n x) := by rw [Int.mul_assoc]
        _ = mv A x i * (fsum m (mv A x) * fsum n y) := by rw [tkey]
        _ = (mv A x i * fsum n y) * fsum m (mv A x) := by int_ring
        _ = (mv A y i * fsum n x) * fsum m (mv A x) := by rw [key i]
        _ = mv A y i * fsum m (mv A x) * fsum n x := by int_ring
    · constructor
      · intro e
        rw [e, Int.zero_mul] at tkey
        rcases Int.mul_eq_zero.mp tkey.symm with h1 | h1
        · exact h1
        · exact absurd h1 h0
      · intro e
        rw [e, Int.zero_mul] at tkey
        rcases Int.mul_eq_zero.mp tkey with h1 | h1
        · exact h1
        · exact absurd h1 hb0

/-- Entrywise squares. -/
def sqEntries {m n : Nat} (M : Fin m → Fin n → Int) : Fin m → Fin n → Int :=
  fun i j => M i j * M i j

theorem pop_mv_of_rowSparse {m n : Nat} (M : Fin m → Fin n → Int) (h : RowSparse M)
    (u : Fin n → Int) (i : Fin m) : pop (mv M u) i = mv (sqEntries M) (pop u) i := by
  simp only [pop, mv, sqEntries]
  exact sq_sum_of_sparse n (M i) u (h i)

theorem descendsRay_of_rowSparse {m n : Nat} (M : Fin m → Fin n → Int) (h : RowSparse M) :
    DescendsRay M := by
  intro u v huv
  have e1 : pop (mv M u) = mv (sqEntries M) (pop u) := funext (pop_mv_of_rowSparse M h u)
  have e2 : pop (mv M v) = mv (sqEntries M) (pop v) := funext (pop_mv_of_rowSparse M h v)
  rw [e1, e2]
  exact rayEq_mv _ _ _ (pop_nonneg u) (pop_nonneg v) huv

theorem rowSparse_of_descendsRay {m n : Nat} (M : Fin m → Fin n → Int) (h : DescendsRay M) :
    RowSparse M := by
  intro i j k hj hk
  by_cases hjk : j = k
  · exact hjk
  · exfalso
    -- u = a_k e_j + a_j e_k and v = a_k e_j - a_j e_k: row i gives 2 a_j a_k and 0.
    have hs := pairVec_sameSquares j k hjk (M i k) (M i j)
    have hpop : pop (pairVec j k (M i k) (M i j)) = pop (pairVec j k (M i k) (-(M i j))) :=
      funext hs
    have hin : RayEq (pop (pairVec j k (M i k) (M i j))) (pop (pairVec j k (M i k) (-(M i j)))) := by
      rw [hpop]; exact ⟨fun _ => rfl, Iff.rfl⟩
    obtain ⟨hc, hz⟩ := h _ _ hin
    have hv : pop (mv M (pairVec j k (M i k) (-(M i j)))) i = 0 := by
      simp only [pop]; rw [mv_pairVec]
      have : M i j * M i k + M i k * -M i j = 0 := by int_ring
      rw [this]; rfl
    have hu : pop (mv M (pairVec j k (M i k) (M i j))) i ≠ 0 := by
      simp only [pop]; rw [mv_pairVec]
      have hp : M i j * M i k ≠ 0 := Int.mul_ne_zero hj hk
      have : M i j * M i k + M i k * M i j = M i j * M i k + M i j * M i k := by int_ring
      rw [this]
      intro e
      rcases Int.mul_eq_zero.mp e with e' | e' <;> omega
    have c := hc i
    rw [hv, Int.zero_mul] at c
    rcases Int.mul_eq_zero.mp c with c' | c'
    · exact hu c'
    · have tot := hz.2 c'
      have le := single_le_fsum m (pop (mv M (pairVec j k (M i k) (M i j)))) (pop_nonneg _) i
      rw [tot] at le
      have nn := pop_nonneg (mv M (pairVec j k (M i k) (M i j))) i
      exact hu (by omega)

/-- Projective row-sparse descent: through the normalised population report with the zero
vector retained as a separate point, `M` descends exactly when it is row-sparse. -/
theorem descendsRay_iff_rowSparse {m n : Nat} (M : Fin m → Fin n → Int) :
    DescendsRay M ↔ RowSparse M :=
  ⟨rowSparse_of_descendsRay M, descendsRay_of_rowSparse M⟩

/-- The rank-one map `[[1, 1], [1, 1]]`. -/
def onesMat : Fin 2 → Fin 2 → Int := fun _ _ => 1

/-- Without the zero point the characterisation fails: `[[1, 1], [1, 1]]` sends every input
it does not annihilate to the ray `(1/2, 1/2)`, so it descends through the cross-multiplied
report, yet it is not row-sparse. -/
theorem onesMat_descendsCross_not_rowSparse :
    DescendsCross onesMat ∧ ¬ RowSparse onesMat ∧ ¬ DescendsRay onesMat := by
  refine ⟨?_, fun h => absurd (h 0 0 1 (by decide) (by decide)) (by decide), fun h =>
    absurd ((descendsRay_iff_rowSparse onesMat).1 h 0 0 1 (by decide) (by decide)) (by decide)⟩
  intro u v _ j
  have e : ∀ w : Fin 2 → Int, ∀ i, mv onesMat w i = w 0 + w 1 := by
    intro w i; simp [mv, onesMat, fsum]
  have t : ∀ w : Fin 2 → Int, fsum 2 (pop (mv onesMat w)) =
      (w 0 + w 1) * (w 0 + w 1) + (w 0 + w 1) * (w 0 + w 1) := by
    intro w; simp only [fsum, pop, e]; simp
  rw [t, t]
  simp only [pop, e]
  int_ring

/-! ## Population kernels of single Kraus operators and their composition -/

/-- The population kernel of one real Kraus operator, `K(j | i) = A_ji^2` (unnormalised). -/
def popK {m n : Nat} (A : Fin m → Fin n → Int) : Fin m → Fin n → Int := sqEntries A

def diagM {n : Nat} (p : Fin n → Int) : Fin n → Fin n → Int := fun i j => if i = j then p i else 0

def transposeM {m n : Nat} (A : Fin m → Fin n → Int) : Fin n → Fin m → Int := fun i j => A j i

/-- Population action: the diagonal of `A Diag(p) A^T` is `K_A p`. -/
theorem population_action {m n : Nat} (A : Fin m → Fin n → Int) (p : Fin n → Int) (j : Fin m) :
    mmul (mmul A (diagM p)) (transposeM A) j j = mv (popK A) p j := by
  simp only [mmul, diagM, transposeM, mv, popK, sqEntries]
  apply fsum_congr
  intro i
  have : fsum n (fun l => A j l * (if l = i then p l else 0)) = A j i * p i := by
    rw [← fsum_pick n i (fun l => A j l * p l)]
    exact fsum_congr (fun l => by by_cases h : l = i <;> simp [h])
  rw [this]; int_ring

/-- Every column has at most one nonzero entry. -/
def ColSparse {m n : Nat} (A : Fin m → Fin n → Int) : Prop :=
  ∀ i k k', A k i ≠ 0 → A k' i ≠ 0 → k = k'

/-- Population kernels compose when the first map is column-sparse (it moves populations
without creating coherence between them). -/
theorem popK_mul_of_colSparse {m k n : Nat} (B : Fin m → Fin k → Int) (A : Fin k → Fin n → Int)
    (hA : ColSparse A) (j : Fin m) (i : Fin n) :
    popK (mmul B A) j i = mmul (popK B) (popK A) j i := by
  simp only [popK, sqEntries, mmul]
  have e1 : fsum k (fun l => B j l * A l i) = fsum k (fun l => A l i * B j l) :=
    fsum_congr (fun l => Int.mul_comm _ _)
  rw [e1, sq_sum_of_sparse k (fun l => A l i) (fun l => B j l) (fun a b ha hb => hA i a b ha hb)]
  exact fsum_congr (fun l => by int_ring)

/-- The Hadamard countermodel, scaled by 2: `K_H = J / 2` with `J` the all-ones matrix, so
`K_H K_H = 2 J / 4 = K_H`, while `H^2 = 2 I` gives `K_(H^2) = 4 I / 4 = I`. -/
theorem hadamard_population_composition_fails :
    (∀ j i, mmul (popK hadamard) (popK hadamard) j i = 2 * popK hadamard j i) ∧
    (∀ j i, popK (mmul hadamard hadamard) j i = if j = i then 4 else 0) ∧
    popK (mmul hadamard hadamard) 0 1 ≠ mmul (popK hadamard) (popK hadamard) 0 1 ∧
    ¬ ColSparse hadamard := by
  refine ⟨by decide, by decide, by decide, fun h => absurd (h 0 0 1 (by decide) (by decide))
    (by decide)⟩

/-- The rotation `R = [[3, -4], [4, 3]] / 5` followed by `R^T` is the identity channel, while
the product of the population kernels is `[[337, 288], [288, 337]] / 625`. -/
def rot : Fin 2 → Fin 2 → Int := fun i j =>
  if i.val = j.val then 3 else if i.val = 0 then -4 else 4

theorem rotation_population_composition_fails :
    (∀ j i, mmul (transposeM rot) rot j i = if j = i then 25 else 0) ∧
    (∀ j i, popK (mmul (transposeM rot) rot) j i = if j = i then 625 else 0) ∧
    (∀ j i, mmul (popK (transposeM rot)) (popK rot) j i = if j = i then 337 else 288) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Sign and phase averages -/

theorem two_mul_helper (P S c : Int) : P * S + P * S + P * (c + c) = P * 2 * (S + c) := by
  rw [Int.mul_assoc, show (2 : Int) * (S + c) = S + c + (S + c) by omega]
  simp only [Int.mul_add]; omega

theorem int_one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih]; rfl

/-- The two signs. -/
def signs : List Int := [1, -1]

/-- Rademacher sign average: summing `(sum_i s_i A_i)^2` over all `2^n` sign vectors gives
`2^n sum_i A_i^2`; the cross terms cancel exactly. -/
theorem rademacher_sign_average (n : Nat) (A : Fin n → Int) :
    fnSum signs n (fun s => fsum n (fun j => s j * A j) * fsum n (fun j => s j * A j)) =
      2 ^ n * fsum n (fun j => A j * A j) := by
  induction n with
  | zero => simp [fnSum, fsum]
  | succ n ih =>
    simp only [fnSum, fsum, ext_castSucc, ext_last]
    have e : ∀ g : Fin n → Int,
        lsum signs (fun t => (fsum n (fun j => g j * A j.castSucc) + t * A (Fin.last n)) *
          (fsum n (fun j => g j * A j.castSucc) + t * A (Fin.last n))) =
        (fsum n (fun j => g j * A j.castSucc) * fsum n (fun j => g j * A j.castSucc) +
          fsum n (fun j => g j * A j.castSucc) * fsum n (fun j => g j * A j.castSucc)) +
          (A (Fin.last n) * A (Fin.last n) + A (Fin.last n) * A (Fin.last n)) := by
      intro g
      simp only [signs, lsum]
      int_ring
    rw [fnSum_congr signs n _ _ e, fnSum_add, fnSum_add, ih (fun j => A j.castSucc),
      fnSum_const]
    simp only [signs, List.length_cons, List.length_nil]
    have hp := two_mul_helper ((2 : Int) ^ n) (fsum n (fun j => A j.castSucc * A j.castSucc))
      (A (Fin.last n) * A (Fin.last n))
    rw [Int.pow_succ]
    push_cast
    omega

/-- A declared finite phase list in `Z[i]`: unit entries whose sum is zero. -/
structure PhaseList where
  elems : List GaussInt
  sum_re : lsum elems (fun t => t.re) = 0
  sum_im : lsum elems (fun t => t.im) = 0
  unit : ∀ t ∈ elems, GaussInt.norm t = 1

/-- `|sum_j g_j a_j|^2` for a phase vector `g`. -/
def phasedNorm {n : Nat} (g : Fin n → GaussInt) (a : Fin n → GaussInt) : Int :=
  GaussInt.norm ⟨fsum n (fun j => (GaussInt.mul (g j) (a j)).re),
                 fsum n (fun j => (GaussInt.mul (g j) (a j)).im)⟩

/-- Independent phase average: summing `|sum_j g_j a_j|^2` over all `|G|^n` phase vectors
with entries in a declared phase list `G` gives `|G|^n sum_j |a_j|^2`. -/
theorem phase_average_readout (G : PhaseList) (n : Nat) (a : Fin n → GaussInt) :
    fnSum G.elems n (fun g => phasedNorm g a) =
      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (a j)) := by
  induction n with
  | zero => simp [fnSum, fsum, phasedNorm, GaussInt.norm]
  | succ n ih =>
    simp only [fnSum, phasedNorm, fsum, ext_castSucc, ext_last]
    have e : ∀ g : Fin n → GaussInt, lsum G.elems (fun t =>
        GaussInt.norm ⟨fsum n (fun j => (GaussInt.mul (g j) (a j.castSucc)).re) +
            (GaussInt.mul t (a (Fin.last n))).re,
          fsum n (fun j => (GaussInt.mul (g j) (a j.castSucc)).im) +
            (GaussInt.mul t (a (Fin.last n))).im⟩) =
        (G.elems.length : Int) * (phasedNorm g (fun j => a j.castSucc) +
          GaussInt.norm (a (Fin.last n))) := by
      intro g
      simp only [phasedNorm]
      generalize fsum n (fun j => (GaussInt.mul (g j) (a j.castSucc)).re) = X
      generalize fsum n (fun j => (GaussInt.mul (g j) (a j.castSucc)).im) = Y
      generalize a (Fin.last n) = y
      have hpt : ∀ t ∈ G.elems, GaussInt.norm ⟨X + (GaussInt.mul t y).re,
          Y + (GaussInt.mul t y).im⟩ =
          (X * X + Y * Y + GaussInt.norm y) +
            ((X * y.re + Y * y.im) + (X * y.re + Y * y.im)) * t.re +
            ((Y * y.re - X * y.im) + (Y * y.re - X * y.im)) * t.im := by
        intro t ht
        have hn := G.unit t ht
        simp only [GaussInt.norm] at hn ⊢
        simp only [GaussInt.mul]
        have : (X + (t.re * y.re - t.im * y.im)) * (X + (t.re * y.re - t.im * y.im)) +
            (Y + (t.re * y.im + t.im * y.re)) * (Y + (t.re * y.im + t.im * y.re)) =
            X * X + Y * Y + (t.re * t.re + t.im * t.im) * (y.re * y.re + y.im * y.im) +
            ((X * y.re + Y * y.im) + (X * y.re + Y * y.im)) * t.re +
            ((Y * y.re - X * y.im) + (Y * y.re - X * y.im)) * t.im := by int_ring
        rw [this, hn, Int.one_mul]
      rw [lsum_congr _ _ _ hpt, lsum_add, lsum_add, lsum_const, lsum_mul_left, lsum_mul_left,
        G.sum_re, G.sum_im]
      simp only [phasedNorm, GaussInt.norm]
      int_ring
    rw [fnSum_congr G.elems n _ _ e, fnSum_mul_left, fnSum_add, ih (fun j => a j.castSucc),
      fnSum_const, Int.pow_succ]
    int_ring

/-- The fourth roots of unity `{1, i, -1, -i}`. -/
def mu4 : PhaseList := ⟨[⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], by decide, by decide, by decide⟩

/-- The signs `{1, -1}` inside `Z[i]`. -/
def mu2 : PhaseList := ⟨[⟨1, 0⟩, ⟨-1, 0⟩], by decide, by decide, by decide⟩

/-- Phase-averaged readout of a lift: for amplitudes `c` and a test vector `u`,
`sum_D |<u, D c>|^2 = |G|^n sum_j |u_j|^2 |c_j|^2`. -/
theorem phase_average_inner_product (G : PhaseList) (n : Nat) (u c : Fin n → GaussInt) :
    fnSum G.elems n (fun g => phasedNorm g (fun j => GaussInt.mul (GaussInt.conj (u j)) (c j))) =
      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (u j) * GaussInt.norm (c j)) := by
  rw [phase_average_readout]
  congr 1
  apply fsum_congr
  intro j
  rw [gauss_norm_mul]
  simp only [GaussInt.norm, GaussInt.conj]
  int_ring

/-- Independence of the phases is needed. With one common phase for all coordinates
(the correlated subgroup `{t I : t in mu4}`) the cross terms survive: at amplitudes `(3, 4)`
and test vector `(1, 1)` the sum is `4 * 49 = 196`, not `4 * 25 = 100`; the gap is
`4 * (2 * 3 * 4) = 96`. The trivial list `{1}` also fails: it averages nothing. -/
theorem correlated_phase_keeps_cross_terms :
    let c : Fin 2 → GaussInt := fun j => if j.val = 0 then ⟨3, 0⟩ else ⟨4, 0⟩
    lsum mu4.elems (fun t => phasedNorm (fun _ => t) c) = 196 ∧
    (mu4.elems.length : Int) * fsum 2 (fun j => GaussInt.norm (c j)) = 100 ∧
    lsum mu4.elems (fun t => phasedNorm (fun _ => t) c) -
      (mu4.elems.length : Int) * fsum 2 (fun j => GaussInt.norm (c j)) = 4 * (2 * 3 * 4) ∧
    fnSum [⟨1, 0⟩] 2 (fun g => phasedNorm g c) ≠ 1 ^ 2 * fsum 2 (fun j => GaussInt.norm (c j)) := by
  intro c
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `fprod` with one marked factor is linear in that factor. -/
theorem fprod_mark_scale (n : Nat) (j : Fin n) (a b d : Int) :
    fprod n (fun i => if i = j then a * b else d) = a * fprod n (fun i => if i = j then b else d) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [fprod]
    by_cases hj : j.val < n
    · have hne : Fin.last n ≠ j := fun h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      rw [if_neg hne, if_neg hne]
      have conv : ∀ x : Int, (fun i : Fin n => if i.castSucc = j then x else d) =
          (fun i : Fin n => if i = ⟨j.val, hj⟩ then x else d) := by
        intro x
        funext i
        have : (i.castSucc = j) ↔ (i = ⟨j.val, hj⟩) :=
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa using this),
           fun h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩
        by_cases hi : i = ⟨j.val, hj⟩
        · rw [if_pos (this.2 hi), if_pos hi]
        · rw [if_neg (fun h => hi (this.1 h)), if_neg hi]
      rw [conv (a * b), conv b, ih ⟨j.val, hj⟩, Int.mul_assoc]
    · have heq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      subst heq
      rw [if_pos rfl, if_pos rfl]
      have e : ∀ x : Int, (fun i : Fin n => if i.castSucc = Fin.last n then x else d) =
          (fun _ => d) := by
        intro x
        funext i
        rw [if_neg (fun h => by have := congrArg Fin.val h; simp [Fin.last] at this; omega)]
      rw [e (a * b), e b]
      int_ring

/-- `prod_l [l = j] x = x`. -/
theorem fprod_pick (n : Nat) (j : Fin n) (x : Int) :
    fprod n (fun i => if i = j then x else 1) = x := by
  have h := fprod_mark n j x 1
  rw [Int.mul_one, int_one_pow, Int.mul_one] at h
  exact h

theorem fprod_pick2 (n : Nat) (j k : Fin n) (x y : Fin n → Int) :
    fprod n (fun l => (if l = j then x l else 1) * (if l = k then y l else 1)) = x j * y k := by
  rw [fprod_mul]
  have e1 : fprod n (fun l => if l = j then x l else 1) = x j := by
    rw [← fprod_pick n j (x j)]
    exact fprod_congr (fun l => by by_cases h : l = j <;> simp [h])
  have e2 : fprod n (fun l => if l = k then y l else 1) = y k := by
    rw [← fprod_pick n k (y k)]
    exact fprod_congr (fun l => by by_cases h : l = k <;> simp [h])
  rw [e1, e2]

/-- `c_jk = sum_g g_j conj(g_k)` over independent phases: `|G|^n` on the diagonal and `0` off
it (real and imaginary parts). -/
theorem phase_coefficient (G : PhaseList) (n : Nat) (j k : Fin n) :
    fnSum G.elems n (fun g => (GaussInt.mul (g j) (GaussInt.conj (g k))).re) =
      (if j = k then (G.elems.length : Int) ^ n else 0) ∧
    fnSum G.elems n (fun g => (GaussInt.mul (g j) (GaussInt.conj (g k))).im) = 0 := by
  have hre : ∀ g : Fin n → GaussInt, (GaussInt.mul (g j) (GaussInt.conj (g k))).re =
      fprod n (fun l => (if l = j then (g l).re else 1) * (if l = k then (g l).re else 1)) +
      fprod n (fun l => (if l = j then (g l).im else 1) * (if l = k then (g l).im else 1)) := by
    intro g
    rw [fprod_pick2, fprod_pick2]
    simp only [GaussInt.mul, GaussInt.conj]; int_ring
  have him : ∀ g : Fin n → GaussInt, (GaussInt.mul (g j) (GaussInt.conj (g k))).im =
      fprod n (fun l => (if l = j then (g l).im else 1) * (if l = k then (g l).re else 1)) +
      (-1) * fprod n (fun l => (if l = j then (g l).re else 1) * (if l = k then (g l).im else 1)) := by
    intro g
    rw [fprod_pick2, fprod_pick2]
    simp only [GaussInt.mul, GaussInt.conj]; int_ring
  rw [fnSum_congr _ _ _ _ hre, fnSum_congr _ _ _ _ him, fnSum_add, fnSum_add, fnSum_mul_left]
  rw [fnSum_prod G.elems n (fun l t => (if l = j then t.re else 1) * (if l = k then t.re else 1)),
    fnSum_prod G.elems n (fun l t => (if l = j then t.im else 1) * (if l = k then t.im else 1)),
    fnSum_prod G.elems n (fun l t => (if l = j then t.im else 1) * (if l = k then t.re else 1)),
    fnSum_prod G.elems n (fun l t => (if l = j then t.re else 1) * (if l = k then t.im else 1))]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    have red : ∀ (φ : GaussInt → Int), (fun l => lsum G.elems (fun t =>
        (if l = j then φ t else 1) * (if l = j then φ t else 1))) =
        (fun l => if l = j then lsum G.elems (fun t => φ t * φ t) else (G.elems.length : Int)) := by
      intro φ; funext l
      by_cases h : l = j
      · simp [h]
      · simp only [if_neg h, Int.one_mul]; rw [lsum_const, Int.mul_one]
    have red2 : ∀ (φ ψ : GaussInt → Int), (fun l => lsum G.elems (fun t =>
        (if l = j then φ t else 1) * (if l = j then ψ t else 1))) =
        (fun l => if l = j then lsum G.elems (fun t => φ t * ψ t) else (G.elems.length : Int)) := by
      intro φ ψ; funext l
      by_cases h : l = j
      · simp [h]
      · simp only [if_neg h, Int.one_mul]; rw [lsum_const, Int.mul_one]
    rw [red (fun t => t.re), red (fun t => t.im), red2 (fun t => t.im) (fun t => t.re),
      red2 (fun t => t.re) (fun t => t.im)]
    have hsq : lsum G.elems (fun t => t.re * t.re) + lsum G.elems (fun t => t.im * t.im) =
        (G.elems.length : Int) := by
      rw [← lsum_add, ← Int.mul_one (G.elems.length : Int), ← lsum_const]
      exact lsum_congr _ _ _ (fun t ht => G.unit t ht)
    have hx : lsum G.elems (fun t => t.im * t.re) = lsum G.elems (fun t => t.re * t.im) :=
      lsum_congr _ _ _ (fun t _ => Int.mul_comm _ _)
    rw [hx]
    have one : ∀ x : Int, x = x * 1 := fun x => (Int.mul_one x).symm
    rw [one (lsum G.elems (fun t => t.re * t.re)), one (lsum G.elems (fun t => t.im * t.im)),
      one (lsum G.elems (fun t => t.re * t.im)), fprod_mark_scale, fprod_mark_scale,
      fprod_mark_scale]
    refine ⟨?_, by int_ring⟩
    rw [← Int.add_mul, hsq, ← fprod_mark_scale, Int.mul_one]
    rw [show (fun l : Fin n => if l = j then (G.elems.length : Int) else (G.elems.length : Int)) =
      (fun _ => (G.elems.length : Int)) from funext (fun l => by by_cases h : l = j <;> simp [h]),
      fprod_const]
  · rw [if_neg hjk]
    have zj : ∀ (φ ψ : GaussInt → Int), lsum G.elems φ = 0 →
        fprod n (fun l => lsum G.elems (fun t => (if l = j then φ t else 1) *
          (if l = k then ψ t else 1))) = 0 := by
      intro φ ψ h0
      apply fprod_eq_zero n _ j
      rw [lsum_congr _ _ φ (fun t _ => by rw [if_pos rfl, if_neg hjk, Int.mul_one])]
      exact h0
    rw [zj _ _ G.sum_re, zj _ _ G.sum_im, zj _ _ G.sum_im, zj _ _ G.sum_re]
    exact ⟨rfl, rfl⟩

/-- `(D rho D*)_jk` for the diagonal unitary `D = diag(g)`. -/
def dconj {n : Nat} (g : Fin n → GaussInt) (rho : Fin n → Fin n → GaussInt) (j k : Fin n) :
    GaussInt :=
  GaussInt.mul (GaussInt.mul (g j) (rho j k)) (GaussInt.conj (g k))

/-- Phase averaging is dephasing: summing `D rho D*` over all `|G|^n` diagonal unitaries with
entries in a declared phase list `G` gives `|G|^n` times the diagonal part of `rho`. -/
theorem phase_average_dephases (G : PhaseList) (n : Nat) (rho : Fin n → Fin n → GaussInt)
    (j k : Fin n) :
    fnSum G.elems n (fun g => (dconj g rho j k).re) =
      (if j = k then (G.elems.length : Int) ^ n * (rho j k).re else 0) ∧
    fnSum G.elems n (fun g => (dconj g rho j k).im) =
      (if j = k then (G.elems.length : Int) ^ n * (rho j k).im else 0) := by
  obtain ⟨cre, cim⟩ := phase_coefficient G n j k
  have hre : ∀ g, (dconj g rho j k).re =
      (rho j k).re * (GaussInt.mul (g j) (GaussInt.conj (g k))).re +
      (-(rho j k).im) * (GaussInt.mul (g j) (GaussInt.conj (g k))).im := by
    intro g; simp only [dconj, GaussInt.mul, GaussInt.conj]; int_ring
  have him : ∀ g, (dconj g rho j k).im =
      (rho j k).im * (GaussInt.mul (g j) (GaussInt.conj (g k))).re +
      (rho j k).re * (GaussInt.mul (g j) (GaussInt.conj (g k))).im := by
    intro g; simp only [dconj, GaussInt.mul, GaussInt.conj]; int_ring
  rw [fnSum_congr _ _ _ _ hre, fnSum_congr _ _ _ _ him, fnSum_add, fnSum_add, fnSum_mul_left,
    fnSum_mul_left, fnSum_mul_left, fnSum_mul_left, cre, cim]
  by_cases h : j = k
  · rw [if_pos h, if_pos h, if_pos h]; constructor <;> int_ring
  · rw [if_neg h, if_neg h, if_neg h]; constructor <;> int_ring

/-! ## The l1 additivity defect and stochastic l1 contraction -/

/-- Absolute value on `Int`. -/
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem iabs_nonneg (a : Int) : 0 ≤ iabs a := by unfold iabs; split <;> omega

theorem iabs_add_le (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega

/-- Scalar l1 locus: `|a + b| = |a| + |b|` exactly when `a b >= 0`. -/
theorem iabs_add_eq_iff (a b : Int) : iabs (a + b) = iabs a + iabs b ↔ 0 ≤ a * b := by
  have h1 : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
  have h2 : a ≤ 0 → b ≤ 0 → 0 ≤ a * b := fun ha hb => by
    have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
    rw [Int.neg_mul_neg] at this; exact this
  have h3 : 0 < a → b < 0 → a * b < 0 := Int.mul_neg_of_pos_of_neg
  have h4 : a < 0 → 0 < b → a * b < 0 := Int.mul_neg_of_neg_of_pos
  unfold iabs
  constructor
  · intro h
    split at h <;> split at h <;> split at h <;> first
      | exact h1 (by omega) (by omega) | exact h2 (by omega) (by omega)
      | (exfalso; omega)
      | (by_cases ha : a = 0
         · subst ha; simp
         · by_cases hb : b = 0
           · subst hb; simp
           · omega)
  · intro h
    by_cases ha : 0 < a
    · by_cases hb : b < 0
      · have := h3 ha hb; omega
      · split <;> split <;> split <;> omega
    · by_cases ha' : a < 0
      · by_cases hb : 0 < b
        · have := h4 ha' hb; omega
        · split <;> split <;> split <;> omega
      · split <;> split <;> split <;> omega

theorem iabs_fsum_le (n : Nat) (f : Fin n → Int) : iabs (fsum n f) ≤ fsum n (fun i => iabs (f i)) := by
  induction n with
  | zero => simp [fsum, iabs]
  | succ n ih =>
    simp only [fsum]
    have := iabs_add_le (fsum n (fun i => f i.castSucc)) (f (Fin.last n))
    have := ih (fun i => f i.castSucc)
    omega

/-- The l1 additivity locus: `||x + y||_1 = ||x||_1 + ||y||_1` exactly when `x_i y_i >= 0` for
every coordinate. -/
theorem l1_additive_iff (n : Nat) (x y : Fin n → Int) :
    fsum n (fun i => iabs (x i + y i)) = fsum n (fun i => iabs (x i)) + fsum n (fun i => iabs (y i)) ↔
      ∀ i, 0 ≤ x i * y i := by
  have hd : ∀ i, 0 ≤ iabs (x i) + iabs (y i) - iabs (x i + y i) := fun i => by
    have := iabs_add_le (x i) (y i); omega
  have hs : fsum n (fun i => iabs (x i) + iabs (y i) - iabs (x i + y i)) =
      fsum n (fun i => iabs (x i)) + fsum n (fun i => iabs (y i)) -
        fsum n (fun i => iabs (x i + y i)) := by
    rw [fsum_sub, fsum_add]
  constructor
  · intro h i
    have h0 : fsum n (fun i => iabs (x i) + iabs (y i) - iabs (x i + y i)) = 0 := by omega
    have := (fsum_eq_zero_iff n _ hd).1 h0 i
    exact (iabs_add_eq_iff (x i) (y i)).1 (by omega)
  · intro h
    have h0 : fsum n (fun i => iabs (x i) + iabs (y i) - iabs (x i + y i)) = 0 :=
      (fsum_eq_zero_iff n _ hd).2 (fun i => by have := (iabs_add_eq_iff (x i) (y i)).2 (h i); omega)
    omega

theorem iabs_mul_nonneg (t x : Int) (ht : 0 ≤ t) : iabs (t * x) = t * iabs x := by
  unfold iabs
  by_cases hx : 0 ≤ x
  · rw [if_pos (Int.mul_nonneg ht hx), if_pos hx]
  · have h1 : 0 ≤ t * -x := Int.mul_nonneg ht (by omega)
    rw [Int.mul_neg] at h1
    rw [if_neg hx, Int.mul_neg]
    split <;> omega

/-- Stochastic l1 contraction, Int-scaled: if `T >= 0` and every column of `T` sums to `d`,
then `||T x||_1 <= d ||x||_1` for every signed vector `x` (`d = 1` after scaling). -/
theorem stochastic_l1_contraction {m n : Nat} (T : Fin m → Fin n → Int) (d : Int)
    (hT : ∀ i j, 0 ≤ T i j) (hcol : ∀ j, fsum m (fun i => T i j) = d) (x : Fin n → Int) :
    fsum m (fun i => iabs (mv T x i)) ≤ d * fsum n (fun j => iabs (x j)) := by
  calc fsum m (fun i => iabs (mv T x i))
      ≤ fsum m (fun i => fsum n (fun j => T i j * iabs (x j))) := by
        apply fsum_le
        intro i
        have := iabs_fsum_le n (fun j => T i j * x j)
        simp only [mv]
        rw [fsum_congr (fun j => iabs_mul_nonneg (T i j) (x j) (hT i j))] at this
        exact this
    _ = fsum n (fun j => fsum m (fun i => T i j) * iabs (x j)) := by
        rw [fsum_comm]; exact fsum_congr (fun j => fsum_mul_right m _ _)
    _ = d * fsum n (fun j => iabs (x j)) := by
        rw [← fsum_mul_left]; exact fsum_congr (fun j => by rw [hcol j])

/-- The averaging kernel (scaled by 2) sends `(1, -1)` to `(0, 0)`: the contraction is strict. -/
theorem averaging_kernel_strict :
    (∀ i, mv onesMat (fun j => if j.val = 0 then 1 else -1) i = 0) ∧
    fsum 2 (fun i => iabs (mv onesMat (fun j => if j.val = 0 then 1 else -1) i)) <
      2 * fsum 2 (fun j => iabs (if j.val = 0 then (1 : Int) else -1)) := by
  decide

/-! ## The coarse-graining residual of a Hermitian history matrix -/

/-- Sum over pairs `j < k`. -/
def upperSum (m : Nat) (r : Fin m → Fin m → Int) : Int :=
  fsum m (fun j => fsum m (fun k => if j.val < k.val then r j k else 0))

/-- A symmetric double sum is its diagonal plus twice its upper half. -/
theorem symmetric_double_sum (m : Nat) (r : Fin m → Fin m → Int) (hr : ∀ j k, r j k = r k j) :
    fsum m (fun j => fsum m (fun k => r j k)) =
      fsum m (fun j => r j j) + (upperSum m r + upperSum m r) := by
  have split3 : ∀ j k, r j k = (if j.val < k.val then r j k else 0) +
      (if k = j then r j k else 0) + (if k.val < j.val then r j k else 0) := by
    intro j k
    by_cases h1 : j.val < k.val
    · have h2 : k ≠ j := fun h => by rw [h] at h1; omega
      have h3 : ¬ k.val < j.val := by omega
      rw [if_pos h1, if_neg h2, if_neg h3]; omega
    · by_cases h2 : k = j
      · have h3 : ¬ k.val < j.val := by rw [h2]; omega
        rw [if_neg h1, if_pos h2, if_neg h3]; omega
      · have h3 : k.val < j.val := by
          have : k.val ≠ j.val := fun h => h2 (Fin.ext h)
          omega
        rw [if_neg h1, if_neg h2, if_pos h3]; omega
  have e : fsum m (fun j => fsum m (fun k => r j k)) =
      upperSum m r + fsum m (fun j => r j j) +
        fsum m (fun j => fsum m (fun k => if k.val < j.val then r j k else 0)) := by
    rw [fsum_congr (fun j => fsum_congr (fun k => split3 j k))]
    simp only [upperSum]
    rw [fsum_congr (fun j => fsum_add m _ _), fsum_add,
      fsum_congr (fun j => fsum_add m _ _), fsum_add]
    rw [fsum_congr (fun j => fsum_pick m j (fun k => r j k))]
  have lower : fsum m (fun j => fsum m (fun k => if k.val < j.val then r j k else 0)) =
      upperSum m r := by
    rw [fsum_comm]
    simp only [upperSum]
    exact fsum_congr (fun a => fsum_congr (fun b => by
      by_cases h : a.val < b.val
      · rw [if_pos h, if_pos h, hr]
      · rw [if_neg h, if_neg h]))
  rw [e, lower]; omega

/-- An antisymmetric double sum vanishes. -/
theorem antisymmetric_double_sum (m : Nat) (s : Fin m → Fin m → Int) (hs : ∀ j k, s j k = - s k j) :
    fsum m (fun j => fsum m (fun k => s j k)) = 0 := by
  have h1 : fsum m (fun j => fsum m (fun k => s j k)) =
      - fsum m (fun j => fsum m (fun k => s k j)) := by
    rw [← fsum_neg]
    exact fsum_congr (fun j => by rw [← fsum_neg]; exact fsum_congr (fun k => hs j k))
  rw [fsum_comm m m (fun j k => s k j)] at h1
  omega

/-- Coarse-graining residual of a decoherence matrix: for a Hermitian matrix `D` over `Z[i]`
(`D_kj = conj D_jk`) and real coarse-graining weights `c` (a 0/1 mask selects a set `S` of
histories), the grouped weight `mu = sum_jk c_j c_k D_jk` is real and
`mu - sum_j c_j^2 D_jj = 2 sum_(j<k) c_j c_k Re D_jk`. -/
theorem coarse_grain_residual (m : Nat) (D : Fin m → Fin m → GaussInt)
    (hD : ∀ j k, D k j = GaussInt.conj (D j k)) (c : Fin m → Int) :
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).re)) -
        fsum m (fun j => c j * c j * (D j j).re) =
      upperSum m (fun j k => c j * c k * (D j k).re) +
        upperSum m (fun j k => c j * c k * (D j k).re) ∧
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).im)) = 0 := by
  constructor
  · rw [symmetric_double_sum m _ (fun j k => by rw [hD j k]; simp only [GaussInt.conj]; int_ring)]
    omega
  · exact antisymmetric_double_sum m _ (fun j k => by rw [hD j k]; simp only [GaussInt.conj]; int_ring)

/-- Weak decoherence (`Re D_jk = 0` off the diagonal) makes every coarse-graining additive.
No Hermitian symmetry is needed for this direction. -/
theorem weak_decoherence_additive (m : Nat) (D : Fin m → Fin m → GaussInt)
    (hw : ∀ j k, j ≠ k → (D j k).re = 0) (c : Fin m → Int) :
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).re)) =
      fsum m (fun j => c j * c j * (D j j).re) := by
  refine fsum_congr (fun j => ?_)
  refine Eq.trans (fsum_congr (fun k => ?_)) (fsum_pick m j (fun k => c j * c k * (D j k).re))
  by_cases h : k = j
  · rw [if_pos h]
  · rw [if_neg h, hw j k (fun e => h e.symm), Int.mul_zero]

/-- The Gaussian product identity behind the tensor example for weak decoherence: purely
imaginary entries `i b` and `i b'` multiply to the real entry `(i b)(i b') = - b b'`, nonzero
when `b, b' != 0`. Only the product identity is stated; no decoherence matrix and no
Kronecker product is formed here. -/
theorem weak_decoherence_not_tensor_stable (b b' : Int) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    (GaussInt.mul ⟨0, b⟩ ⟨0, b'⟩).re = - (b * b') ∧
    (GaussInt.mul ⟨0, b⟩ ⟨0, b'⟩).re ≠ 0 := by
  simp only [GaussInt.mul]
  refine ⟨by int_ring, fun h => ?_⟩
  have : b * b' = 0 := by
    have e : (0 : Int) * 0 - b * b' = - (b * b') := by int_ring
    omega
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact hb h1
  · exact hb' h1

/-! ## Classical instruments: forgetting outcomes, adaptive control, postselection -/

/-- The forgotten map `U(K) = sum_a K_a` of an instrument `K : outcome -> output x input`. -/
def forget {A Y X : Nat} (K : Fin A → Fin Y → Fin X → Int) : Fin Y → Fin X → Int :=
  fun y x => fsum A (fun a => K a y x)

/-- Nonadaptive composition: outcome `(a, b)` has map `L_b K_a`; its forgotten map. -/
def forgetCompose {A B X Y Z : Nat} (K : Fin A → Fin Y → Fin X → Int)
    (L : Fin B → Fin Z → Fin Y → Int) : Fin Z → Fin X → Int :=
  fun z x => fsum A (fun a => fsum B (fun b => mmul (L b) (K a) z x))

/-- Forgetting commutes with nonadaptive composition: `U(L o K) = U(L) U(K)`. -/
theorem forget_law {A B X Y Z : Nat} (K : Fin A → Fin Y → Fin X → Int)
    (L : Fin B → Fin Z → Fin Y → Int) (z : Fin Z) (x : Fin X) :
    forgetCompose K L z x = mmul (forget L) (forget K) z x := by
  simp only [forgetCompose, forget, mmul]
  -- right side: sum_y (sum_b L) (sum_a K) = sum_y sum_b sum_a L K
  have r : fsum Y (fun y => fsum B (fun b => L b z y) * fsum A (fun a => K a y x)) =
      fsum Y (fun y => fsum A (fun a => fsum B (fun b => L b z y * K a y x))) := by
    apply fsum_congr; intro y
    rw [← fsum_mul_right]
    rw [fsum_comm]
    apply fsum_congr; intro a
    rw [← fsum_mul_left]
  rw [r, fsum_congr (fun a => fsum_comm B Y _)]
  exact fsum_comm A Y _

/-- Column sums of a product: if every column of `B` sums to `dB` and of `A` to `dA`, every
column of `A B` sums to `dA dB`. -/
theorem colsum_mmul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (dA dB : Int) (hA : ∀ l, fsum m (fun i => A i l) = dA) (hB : ∀ j, fsum k (fun l => B l j) = dB)
    (j : Fin n) : fsum m (fun i => mmul A B i j) = dA * dB := by
  simp only [mmul]
  rw [fsum_comm]
  rw [fsum_congr (fun l => by rw [fsum_mul_right, hA l])]
  rw [fsum_mul_left, hB j]

/-- Applying an instrument to the first factor of a joint table and summing the outcomes
keeps the second marginal (Int-scaled: total instrument column mass `d`). -/
theorem local_instrument_keeps_marginal {A Y X W : Nat} (K : Fin A → Fin Y → Fin X → Int)
    (d : Int) (hK : ∀ x, fsum A (fun a => fsum Y (fun y => K a y x)) = d)
    (p : Fin X → Fin W → Int) (w : Fin W) :
    fsum A (fun a => fsum Y (fun y => mmul (K a) p y w)) = d * fsum X (fun x => p x w) := by
  simp only [mmul]
  have e : ∀ a, fsum Y (fun y => fsum X (fun x => K a y x * p x w)) =
      fsum X (fun x => fsum Y (fun y => K a y x) * p x w) := by
    intro a; rw [fsum_comm]; exact fsum_congr (fun x => fsum_mul_right Y _ _)
  rw [fsum_congr e, fsum_comm]
  rw [fsum_congr (fun x => by rw [fsum_mul_right, hK x])]
  rw [fsum_mul_left]

def idm2 : Fin 2 → Fin 2 → Int := fun i j => if i = j then 1 else 0
def swap2 : Fin 2 → Fin 2 → Int := fun i j => if i = j then 0 else 1

/-- Adaptive forgotten map: continuation `Lc a` after outcome `a`. -/
def forgetAdaptive {A B X Y Z : Nat} (K : Fin A → Fin Y → Fin X → Int)
    (Lc : Fin A → Fin B → Fin Z → Fin Y → Int) : Fin Z → Fin X → Int :=
  fun z x => fsum A (fun a => fsum B (fun b => mmul (Lc a b) (K a) z x))

/-- Computational-basis measurement `K_0 = |0><0|`, `K_1 = |1><1|`. -/
def measureK : Fin 2 → Fin 2 → Fin 2 → Int := fun a y x => if a = y ∧ y = x then 1 else 0

/-- Identity after outcome 0, swap after outcome 1. -/
def idThenSwap : Fin 2 → Fin 1 → Fin 2 → Fin 2 → Int := fun a _ => if a.val = 0 then idm2 else swap2

/-- The source's adaptive fixture: the adaptive forgotten map is the reset `[[1, 1], [0, 0]]`,
which differs from `U(L^a) U(K)` for each declared continuation and from the average
continuation (`J / 2`, scaled by 2). -/
theorem adaptive_differs_from_each_continuation :
    (∀ z x, forgetAdaptive measureK idThenSwap z x = if z.val = 0 then 1 else 0) ∧
    forgetAdaptive measureK idThenSwap 1 1 ≠ mmul idm2 (forget measureK) 1 1 ∧
    forgetAdaptive measureK idThenSwap 0 0 ≠ mmul swap2 (forget measureK) 0 0 ∧
    2 * forgetAdaptive measureK idThenSwap 1 0 ≠ mmul onesMat (forget measureK) 1 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Labelled reset: `K_0 = |0><0|`, `K_1 = |0><1|`, so `U(K)` is the reset to `0`. -/
def resetK : Fin 2 → Fin 2 → Fin 2 → Int := fun a y x => if y.val = 0 ∧ a = x then 1 else 0

/-- A stronger adaptive countermodel: with the labelled reset and the continuations identity
and swap, the adaptive forgotten map is the identity, and no matrix `L` at all (stochastic or
not) has `L U(K) = I`, because `U(K)` has two equal columns. -/
theorem adaptive_not_of_product_form :
    (∀ z x, forgetAdaptive resetK idThenSwap z x = idm2 z x) ∧
    ¬ ∃ L : Fin 2 → Fin 2 → Int, ∀ z x, mmul L (forget resetK) z x = idm2 z x := by
  refine ⟨by decide, ?_⟩
  rintro ⟨L, hL⟩
  have h1 := hL 0 0
  have h2 := hL 0 1
  simp [mmul, forget, resetK, idm2, fsum] at h1 h2
  omega

/-- Postselection changes the other marginal. Joint table `6 p = [[2, 1], [1, 2]]` and the
computational-basis instrument on the first factor: summing both outcomes keeps the second
marginal `(3, 3) / 6`, while outcome 0 alone gives `(2, 1) / 3`. -/
theorem postselection_changes_marginal :
    let p : Fin 2 → Fin 2 → Int := fun x w => if x = w then 2 else 1
    (∀ w, fsum 2 (fun a => fsum 2 (fun y => mmul (measureK a) p y w)) = 3) ∧
    fsum 2 (fun y => mmul (measureK 0) p y 0) * 3 ≠ fsum 2 (fun y => mmul (measureK 0) p y 1) * 3 ∧
    (fsum 2 (fun y => mmul (measureK 0) p y 0), fsum 2 (fun y => mmul (measureK 0) p y 1)) = (2, 1) := by
  intro p
  refine ⟨by decide, by decide, by decide⟩

/-! ## Stochastic matrices as mixtures of deterministic maps, general size -/

/-- The list `0, ..., m-1` in the order of `fsum`. -/
def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => (finList m).map Fin.castSucc ++ [Fin.last m]

theorem lsum_append {β : Type} (L1 L2 : List β) (φ : β → Int) :
    lsum (L1 ++ L2) φ = lsum L1 φ + lsum L2 φ := by
  induction L1 with
  | nil => simp [lsum]
  | cons t L ih => simp only [List.cons_append, lsum]; rw [ih]; omega

theorem lsum_map {β γ : Type} (L : List β) (f : β → γ) (φ : γ → Int) :
    lsum (L.map f) φ = lsum L (fun t => φ (f t)) := by
  induction L with
  | nil => rfl
  | cons t L ih => simp only [List.map_cons, lsum]; rw [ih]

theorem lsum_finList (m : Nat) (φ : Fin m → Int) : lsum (finList m) φ = fsum m φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finList, fsum]
    rw [lsum_append, lsum_map, ih]
    simp [lsum]

/-- Weight of the deterministic map `f` in `T`: `w_f = prod_j T[f(j)][j]`. -/
def funWeight {m n : Nat} (T : Fin m → Fin n → Int) (f : Fin n → Fin m) : Int :=
  fprod n (fun j => T (f j) j)

theorem funWeight_nonneg {m n : Nat} (T : Fin m → Fin n → Int) (hT : ∀ i j, 0 ≤ T i j)
    (f : Fin n → Fin m) : 0 ≤ funWeight T f :=
  fprod_nonneg n _ (fun _ => hT _ _)

/-- The weights sum to the product of the column sums: `d^n` for an Int-scaled stochastic
matrix with column sums `d` (`1` after scaling). -/
theorem funWeight_total {m n : Nat} (T : Fin m → Fin n → Int) (d : Int)
    (hcol : ∀ j, fsum m (fun i => T i j) = d) :
    fnSum (finList m) n (fun f => funWeight T f) = d ^ n := by
  simp only [funWeight]
  rw [fnSum_prod (finList m) n (fun j t => T t j)]
  rw [fprod_congr (fun j => by rw [lsum_finList, hcol j]), fprod_const]

/-- Every stochastic matrix is the mixture `T = sum_f w_f [f]` of deterministic maps:
entrywise, `sum_f w_f [f(j0) = i0] = T[i0][j0]`, here Int-scaled (column sums `d`). -/
theorem mixture_of_functions_general {m n : Nat} (T : Fin m → Fin n → Int) (d : Int)
    (hcol : ∀ j, fsum m (fun i => T i j) = d) (i0 : Fin m) (j0 : Fin n) :
    fnSum (finList m) n (fun f => funWeight T f * (if f j0 = i0 then 1 else 0)) * d =
      T i0 j0 * d ^ n := by
  have pt : ∀ f : Fin n → Fin m, funWeight T f * (if f j0 = i0 then 1 else 0) =
      fprod n (fun j => T (f j) j * (if j = j0 then (if f j = i0 then 1 else 0) else 1)) := by
    intro f
    rw [fprod_mul]
    congr 1
    rw [← fprod_pick n j0 (if f j0 = i0 then 1 else 0)]
    exact fprod_congr (fun j => by by_cases h : j = j0 <;> simp [h])
  rw [fnSum_congr _ _ _ _ pt]
  rw [fnSum_prod (finList m) n
    (fun j t => T t j * (if j = j0 then (if t = i0 then 1 else 0) else 1))]
  have fac : ∀ j, lsum (finList m) (fun t => T t j * (if j = j0 then (if t = i0 then 1 else 0) else 1)) =
      if j = j0 then T i0 j0 else d := by
    intro j
    rw [lsum_finList]
    by_cases h : j = j0
    · subst h
      rw [if_pos rfl, ← fsum_pick m i0 (fun t => T t j)]
      exact fsum_congr (fun t => by by_cases ht : t = i0 <;> simp [ht])
    · rw [if_neg h, ← hcol j]
      exact fsum_congr (fun t => by simp [h])
  rw [fprod_congr fac, fprod_mark]

/-! ## Signed hidden models with a classical report quotient -/

/-- Block mass `B_k = sum_(r(x) = k) w_x`. -/
def blockMass {N R : Nat} (r : Fin N → Fin R) (w : Fin N → Int) (k : Fin R) : Int :=
  fsum N (fun x => if r x = k then w x else 0)

/-- Regrouping a sum by the blocks of a report map. -/
theorem fsum_regroup {N R : Nat} (r : Fin N → Fin R) (f : Fin N → Int) (g : Fin R → Int) :
    fsum N (fun x => f x * g (r x)) = fsum R (fun l => blockMass r f l * g l) := by
  simp only [blockMass]
  rw [fsum_congr (fun l => (fsum_mul_right N (g l) _).symm), fsum_comm]
  apply fsum_congr; intro x
  rw [← fsum_pick R (r x) (fun l => f x * g l)]
  exact fsum_congr (fun l => by
    by_cases h : r x = l
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm), Int.zero_mul])

/-- The block masses add up to the total signed mass. -/
theorem blockMass_total {N R : Nat} (r : Fin N → Fin R) (w : Fin N → Int) :
    fsum R (blockMass r w) = fsum N w := by
  have := fsum_regroup r w (fun _ => 1)
  simp only [Int.mul_one] at this
  exact this.symm

/-- A state vector of total `W`: nonnegative entries summing to `W`. -/
def IsStateVec {R : Nat} (W : Int) (v : Fin R → Int) : Prop := (∀ k, 0 ≤ v k) ∧ fsum R v = W

/-- Bookkeeping (a definitional unfolding plus `blockMass_total`): the block masses form a
state of the total of `w` exactly when each is nonnegative. -/
theorem report_state_iff {N R : Nat} (r : Fin N → Fin R) (w : Fin N → Int) :
    IsStateVec (fsum N w) (blockMass r w) ↔ ∀ k, 0 ≤ blockMass r w k :=
  ⟨fun h => h.1, fun h => ⟨h, blockMass_total r w⟩⟩

/-- Row block sums of a hidden transfer matrix (row convention `p' = p M`). -/
def blockRow {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) (x : Fin N) (k : Fin R) :
    Int := fsum N (fun y => if r y = k then M x y else 0)

/-- Lumpability: row sums into each target block agree on every source block. -/
def Lumpable {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) : Prop :=
  ∀ x x' k, r x = r x' → blockRow M r x k = blockRow M r x' k

/-- Row-convention pushforward `(p M)_y = sum_x p_x M_xy`. -/
def push {N : Nat} (p : Fin N → Int) (M : Fin N → Fin N → Int) : Fin N → Int :=
  fun y => fsum N (fun x => p x * M x y)

/-- `M` descends to a report map `T`: block masses of `p M` are block masses of `p` times `T`. -/
def DescendsTo {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) (T : Fin R → Fin R → Int) :
    Prop := ∀ p k, blockMass r (push p M) k = fsum R (fun l => blockMass r p l * T l k)

theorem blockMass_push {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R)
    (p : Fin N → Int) (k : Fin R) :
    blockMass r (push p M) k = fsum N (fun x => p x * blockRow M r x k) := by
  simp only [blockMass, push, blockRow]
  rw [fsum_congr (fun y => show (if r y = k then fsum N (fun x => p x * M x y) else 0) =
      fsum N (fun x => p x * (if r y = k then M x y else 0)) by
    by_cases h : r y = k
    · rw [if_pos h]; exact fsum_congr (fun x => by rw [if_pos h])
    · rw [if_neg h]; exact (fsum_zero N _ (fun x => by rw [if_neg h, Int.mul_zero])).symm)]
  rw [fsum_comm]
  exact fsum_congr (fun x => fsum_mul_left N (p x) _)

/-- The first index (in the order of `fsum`) where a Boolean test holds. -/
def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
    match findFin n (fun i => f i.castSucc) with
    | some i => some i.castSucc
    | none => if f (Fin.last n) then some (Fin.last n) else none

theorem findFin_spec : (n : Nat) → (f : Fin n → Bool) → (y : Fin n) → findFin n f = some y →
    f y = true
  | 0, _, _, h => by simp [findFin] at h
  | n + 1, f, y, h => by
    simp only [findFin] at h
    split at h
    · rename_i i hi
      have e : i.castSucc = y := Option.some.inj h
      rw [← e]; exact findFin_spec n (fun i => f i.castSucc) i hi
    · by_cases hl : f (Fin.last n) = true
      · rw [if_pos hl] at h
        rw [← Option.some.inj h]; exact hl
      · rw [if_neg hl] at h; exact absurd h (by simp)

theorem findFin_isSome : (n : Nat) → (f : Fin n → Bool) → (x : Fin n) → f x = true →
    ∃ y, findFin n f = some y
  | 0, _, x, _ => x.elim0
  | n + 1, f, x, hx => by
    simp only [findFin]
    split
    · exact ⟨_, rfl⟩
    · rename_i hnone
      by_cases hl : f (Fin.last n) = true
      · rw [if_pos hl]; exact ⟨_, rfl⟩
      · exfalso
        by_cases hxn : x.val < n
        · obtain ⟨y, hy⟩ := findFin_isSome n (fun i => f i.castSucc) ⟨x.val, hxn⟩
            (by have e : (⟨x.val, hxn⟩ : Fin n).castSucc = x := Fin.ext rfl
                show f (⟨x.val, hxn⟩ : Fin n).castSucc = true
                rw [e]; exact hx)
          rw [hy] at hnone; exact absurd hnone (by simp)
        · have e : x = Fin.last n := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
          rw [e] at hx; exact hl hx

/-- The first member of the block `l`, if the block is hit. -/
def firstOf {N R : Nat} (r : Fin N → Fin R) (l : Fin R) : Option (Fin N) :=
  findFin N (fun x => decide (r x = l))

/-- The report map built from first members: the block row sums of the first member of each
hit block, and `0` on unhit blocks. -/
def lumpT {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) (l k : Fin R) : Int :=
  match firstOf r l with
  | some y => blockRow M r y k
  | none => 0

theorem firstOf_hit {N R : Nat} (r : Fin N → Fin R) (x : Fin N) :
    ∃ y, firstOf r (r x) = some y ∧ r y = r x := by
  obtain ⟨y, hy⟩ := findFin_isSome N (fun z => decide (r z = r x)) x (by simp)
  exact ⟨y, hy, of_decide_eq_true (findFin_spec N _ y hy)⟩

theorem lumpT_of_first {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) {l : Fin R}
    {y : Fin N} (h : firstOf r l = some y) (k : Fin R) : lumpT M r l k = blockRow M r y k := by
  unfold lumpT; rw [h]

theorem lumpT_nonneg {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R)
    (hpos : ∀ x k, 0 ≤ blockRow M r x k) (l k : Fin R) : 0 ≤ lumpT M r l k := by
  unfold lumpT
  split
  · exact hpos _ _
  · exact Int.le_refl 0

/-- A descended map is read off from basis inputs: `blockRow M r z k = T (r z) k`. -/
theorem blockRow_of_descends {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R)
    (T : Fin R → Fin R → Int) (hT : DescendsTo M r T) (z : Fin N) (k : Fin R) :
    blockRow M r z k = T (r z) k := by
  have h := hT (basisVec z) k
  rw [blockMass_push] at h
  rw [fsum_congr (fun x => Int.mul_comm _ _), fsum_mul_basis] at h
  rw [h]
  rw [← fsum_pick R (r z) (fun l => T l k)]
  exact fsum_congr (fun l => by
    simp only [blockMass, basisVec]
    rw [fsum_congr (fun y => show (if r y = l then (if y = z then (1 : Int) else 0) else 0) =
      (if y = z then (if r z = l then 1 else 0) else 0) by
        by_cases h1 : y = z
        · subst h1; simp
        · simp [h1]), fsum_single]
    by_cases h2 : r z = l
    · rw [if_pos h2, if_pos h2.symm, Int.one_mul]
    · rw [if_neg h2, if_neg (fun e => h2 e.symm), Int.zero_mul])

/-- A lumpable matrix descends to the first-member report map. -/
theorem lumpT_descends {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R)
    (hl : Lumpable M r) : DescendsTo M r (lumpT M r) := by
  have hT : ∀ x k, lumpT M r (r x) k = blockRow M r x k := by
    intro x k
    obtain ⟨y, hy, hry⟩ := firstOf_hit r x
    rw [lumpT_of_first M r hy k]
    exact hl y x k hry
  intro p k
  rw [blockMass_push, fsum_congr (fun x => by rw [← hT x k])]
  exact fsum_regroup r p (fun l => lumpT M r l k)

/-- Lumpability descent: a signed hidden transfer matrix descends to a map on report blocks
exactly when it is lumpable. The report map sends a hit block to the block row sum of its
first member; unhit blocks carry no mass, so no representative map is assumed. -/
theorem descends_iff_lumpable {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) :
    (∃ T, DescendsTo M r T) ↔ Lumpable M r := by
  constructor
  · rintro ⟨T, hT⟩ x x' k hxx'
    rw [blockRow_of_descends M r T hT x k, blockRow_of_descends M r T hT x' k, hxx']
  · intro hl
    exact ⟨lumpT M r, lumpT_descends M r hl⟩

/-- Markov descent: a signed hidden transfer matrix descends to a report map with nonnegative
transitions exactly when it is lumpable and every block row sum is nonnegative. The column
shear of `shear_report_fixtures` is lumpable on singletons with a negative block row sum. -/
theorem descends_markov_iff {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R) :
    (∃ T, DescendsTo M r T ∧ ∀ l k, 0 ≤ T l k) ↔
      Lumpable M r ∧ ∀ x k, 0 ≤ blockRow M r x k := by
  constructor
  · rintro ⟨T, hT, hpos⟩
    exact ⟨(descends_iff_lumpable M r).1 ⟨T, hT⟩,
      fun x k => by rw [blockRow_of_descends M r T hT x k]; exact hpos _ _⟩
  · rintro ⟨hl, hpos⟩
    exact ⟨lumpT M r, lumpT_descends M r hl, lumpT_nonneg M r hpos⟩

/-- Sum regrouping: the block row sums of one hidden row, summed over report blocks and
outcomes, give the row mass of that row. -/
theorem blockRow_row_mass {N R O : Nat} (M : Fin O → Fin N → Fin N → Int)
    (r : Fin N → Fin R) (d : Int)
    (hmass : ∀ x, fsum O (fun o => fsum N (fun y => M o x y)) = d) (z : Fin N) :
    fsum R (fun k => fsum O (fun o => blockRow (M o) r z k)) = d := by
  rw [fsum_comm]
  rw [← hmass z]
  apply fsum_congr; intro o
  exact blockMass_total r (fun y => M o z y)

/-- Forgetting a signed instrument on reports: for a signed hidden instrument (one transfer
matrix per outcome) whose outcomes are lumpable with nonnegative block row sums and whose
hidden rows have total mass `d`, each outcome descends to its first-member report map, the
forgotten report map `sum_o T_o` has nonnegative entries, and its row on every hit block
sums to `d` (a Markov map after dividing by `d`). -/
theorem quotient_forgetting_markov {N R O : Nat} (M : Fin O → Fin N → Fin N → Int)
    (r : Fin N → Fin R) (d : Int) (hl : ∀ o, Lumpable (M o) r)
    (hpos : ∀ o x k, 0 ≤ blockRow (M o) r x k)
    (hmass : ∀ x, fsum O (fun o => fsum N (fun y => M o x y)) = d) :
    (∀ o, DescendsTo (M o) r (lumpT (M o) r)) ∧
    (∀ l k, 0 ≤ fsum O (fun o => lumpT (M o) r l k)) ∧
    ∀ x, fsum R (fun k => fsum O (fun o => lumpT (M o) r (r x) k)) = d := by
  refine ⟨fun o => lumpT_descends (M o) r (hl o),
    fun l k => fsum_nonneg O _ (fun o => lumpT_nonneg (M o) r (hpos o) l k), fun x => ?_⟩
  obtain ⟨y, hy, _⟩ := firstOf_hit r x
  rw [fsum_congr (fun k => fsum_congr (fun o => lumpT_of_first (M o) r hy k))]
  exact blockRow_row_mass M r d hmass y

/-- Signed expectation bound: for `|f_i| <= B`, `|sum_i w_i f_i| <= B (W + 2 N)` with
`W = sum_i w_i` and `N` the Jordan negative mass (`1 + 2N` after scaling `W = 1`). -/
def negMass {N : Nat} (w : Fin N → Int) : Int := fsum N (fun i => if w i < 0 then - w i else 0)

theorem signed_expectation_bound {N : Nat} (w f : Fin N → Int) (B : Int)
    (hf : ∀ i, iabs (f i) ≤ B) :
    iabs (fsum N (fun i => w i * f i)) ≤ B * (fsum N w + (negMass w + negMass w)) := by
  have hpt : ∀ i, iabs (w i * f i) ≤ B * (w i + ((if w i < 0 then - w i else 0) +
      (if w i < 0 then - w i else 0))) := by
    intro i
    have hb := hf i
    have hB : 0 ≤ B := Int.le_trans (iabs_nonneg _) hb
    have habs : iabs (w i) = w i + ((if w i < 0 then - w i else 0) + (if w i < 0 then - w i else 0)) := by
      unfold iabs; split <;> split <;> omega
    have hm : iabs (w i * f i) = iabs (w i) * iabs (f i) := by
      unfold iabs
      by_cases h1 : 0 ≤ w i
      · rw [if_pos h1]; exact iabs_mul_nonneg (w i) (f i) h1
      · rw [if_neg h1]
        have := iabs_mul_nonneg (- w i) (f i) (by omega)
        unfold iabs at this
        rw [Int.neg_mul] at this
        split at this <;> split <;> split at this <;> split <;> first | omega | (rw [Int.neg_mul]; omega)
    rw [hm, ← habs, Int.mul_comm B]
    exact Int.mul_le_mul_of_nonneg_left hb (iabs_nonneg _)
  calc iabs (fsum N (fun i => w i * f i)) ≤ fsum N (fun i => iabs (w i * f i)) := iabs_fsum_le N _
    _ ≤ fsum N (fun i => B * (w i + ((if w i < 0 then - w i else 0) +
          (if w i < 0 then - w i else 0)))) := fsum_le N _ _ hpt
    _ = B * (fsum N w + (negMass w + negMass w)) := by
        rw [fsum_mul_left, fsum_add, fsum_add]; rfl

/-- The hidden signed shear `[[2, -1], [1, 0]]` on one report block descends with report map
`[1]`; on two singleton blocks it descends to itself, which has the negative transition `-1`. -/
def shear : Fin 2 → Fin 2 → Int := fun x y => if x.val = 0 then (if y.val = 0 then 2 else -1)
  else (if y.val = 0 then 1 else 0)

theorem shear_report_fixtures :
    Lumpable shear (fun _ : Fin 2 => (0 : Fin 1)) ∧
    (∀ k : Fin 1, blockRow shear (fun _ => (0 : Fin 1)) 0 k = 1 ∧
      blockRow shear (fun _ => (0 : Fin 1)) 1 k = 1) ∧
    blockRow shear (fun x : Fin 2 => x) 0 1 = -1 := by
  refine ⟨?_, by decide, by decide⟩
  intro x x' k _
  revert x x' k; decide

/-- The column-convention shear `[[2, 1], [-1, 0]]` (the transpose of `shear`) preserves total
mass on every Int vector, has column sums `1`, and is not stochastic: it sends the state
`e_0` to `(2, -1)`. -/
theorem column_shear_mass_not_stochastic :
    (∀ x : Fin 2 → Int, fsum 2 (mv (transposeM shear) x) = fsum 2 x) ∧
    (∀ j, fsum 2 (fun i => transposeM shear i j) = 1) ∧
    transposeM shear 1 0 < 0 ∧
    mv (transposeM shear) (basisVec 0) 0 = 2 ∧ mv (transposeM shear) (basisVec 0) 1 = -1 := by
  refine ⟨fun x => ?_, by decide, by decide, by decide, by decide⟩
  simp [mv, fsum, transposeM, shear]
  omega

/-- Same source report, different post-report laws: no report map exists. -/
def badLump : Fin 3 → Fin 3 → Int := fun x y =>
  if x.val = 0 then (if y.val = 0 then 1 else 0) else (if y.val = 2 then 1 else 0)

def badReports : Fin 3 → Fin 2 := fun x => if x.val = 2 then 1 else 0

theorem badLump_not_lumpable : ¬ Lumpable badLump badReports := by
  intro h
  have := h 0 1 0 (by decide)
  exact absurd this (by decide)

/-- A genuine two-report signed model: hidden weights `(2, -1, 1)` (total 2) with reports
`(0, 0, 1)` give the fair report state `(1, 1) / 2` although one hidden weight is negative. -/
theorem signed_hidden_fair_report :
    let w : Fin 3 → Int := fun x => if x.val = 0 then 2 else if x.val = 1 then -1 else 1
    w 1 < 0 ∧ blockMass badReports w 0 = 1 ∧ blockMass badReports w 1 = 1 ∧ negMass w = 1 := by
  intro w
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## Normalisation fibres and the Hilbert-lift redundancy -/

/-- Fibres of direct normalisation on nonnegative weights with nonzero totals are scalar rays:
`x / sum x = y / sum y` exactly when `a x = b y` for some positive `a, b`. -/
theorem normalisation_fibres_are_rays {n : Nat} (x y : Fin n → Int) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hsx : fsum n x ≠ 0) (hsy : fsum n y ≠ 0) :
    CrossEq x y ↔ ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ j, a * x j = b * y j := by
  have px : 0 < fsum n x := by have := fsum_nonneg n x hx; omega
  have py : 0 < fsum n y := by have := fsum_nonneg n y hy; omega
  constructor
  · intro h
    exact ⟨fsum n y, fsum n x, py, px, fun j => by rw [Int.mul_comm, h j, Int.mul_comm]⟩
  · rintro ⟨a, b, ha, hb, hab⟩ j
    have tot : a * fsum n x = b * fsum n y := by
      rw [← fsum_mul_left, ← fsum_mul_left]; exact fsum_congr hab
    apply Int.eq_of_mul_eq_mul_left (show b ≠ 0 by omega)
    calc b * (x j * fsum n y) = x j * (b * fsum n y) := by int_ring
      _ = x j * (a * fsum n x) := by rw [tot]
      _ = (a * x j) * fsum n x := by int_ring
      _ = (b * y j) * fsum n x := by rw [hab j]
      _ = b * (y j * fsum n x) := by int_ring

/-- Two weight vectors with the same normalisation and the same total agree coordinatewise. -/
theorem same_normalisation_same_total {n : Nat} (x y : Fin n → Int) (h : CrossEq x y)
    (ht : fsum n x = fsum n y) (h0 : fsum n x ≠ 0) (j : Fin n) : x j = y j := by
  have := h j
  rw [← ht] at this
  exact Int.eq_of_mul_eq_mul_right h0 this

/-- Hilbert-lift redundancy at one coordinate: two Gaussian amplitudes have the same
`|.|^2` exactly when they differ by a unit factor of `Q(i)`, written cleared as
`psi |phi|^2 = z phi` with `|z|^2 = |phi|^4` (the unit is `z / |phi|^2`), with zero kept
to zero. -/
theorem same_norm_iff_unit_factor (psi phi : GaussInt) :
    GaussInt.norm psi = GaussInt.norm phi ↔
      ((phi.re = 0 ∧ phi.im = 0) → (psi.re = 0 ∧ psi.im = 0)) ∧
      ∃ z : GaussInt, GaussInt.norm z = GaussInt.norm phi * GaussInt.norm phi ∧
        psi.re * GaussInt.norm phi = (GaussInt.mul z phi).re ∧
        psi.im * GaussInt.norm phi = (GaussInt.mul z phi).im := by
  constructor
  · intro h
    refine ⟨fun ⟨h1, h2⟩ => gauss_norm_eq_zero psi (by rw [h]; simp [GaussInt.norm, h1, h2]),
      GaussInt.mul psi (GaussInt.conj phi), ?_, ?_, ?_⟩
    · rw [gauss_norm_mul, h]; simp only [GaussInt.norm, GaussInt.conj]; int_ring
    · simp only [GaussInt.mul, GaussInt.conj, GaussInt.norm]; int_ring
    · simp only [GaussInt.mul, GaussInt.conj, GaussInt.norm]; int_ring
  · rintro ⟨hz, z, hn, hre, him⟩
    by_cases h0 : GaussInt.norm phi = 0
    · obtain ⟨a, b⟩ := hz (gauss_norm_eq_zero phi h0)
      rw [h0]; simp [GaussInt.norm, a, b]
    · -- |psi|^2 N^2 = |z phi|^2 = N^3
      have e : GaussInt.norm psi * (GaussInt.norm phi * GaussInt.norm phi) =
          GaussInt.norm phi * (GaussInt.norm phi * GaussInt.norm phi) := by
        have l : GaussInt.norm ⟨psi.re * GaussInt.norm phi, psi.im * GaussInt.norm phi⟩ =
            GaussInt.norm psi * (GaussInt.norm phi * GaussInt.norm phi) := by
          simp only [GaussInt.norm]; int_ring
        have r : GaussInt.norm ⟨(GaussInt.mul z phi).re, (GaussInt.mul z phi).im⟩ =
            GaussInt.norm phi * (GaussInt.norm phi * GaussInt.norm phi) := by
          have : (⟨(GaussInt.mul z phi).re, (GaussInt.mul z phi).im⟩ : GaussInt) =
              GaussInt.mul z phi := rfl
          rw [this, gauss_norm_mul, hn]; int_ring
        rw [← l, ← r, hre, him]
      exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero h0 h0) e

end WitnessedDifference.ShadowPhaseBlindDescent
