/-!
# Discrete Hodge split on finite 2-complexes over Int

Sources: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, read in full with `git show` from the pinned
revision:
- `pfp/formal/qddc/Qddc.lean` (declarations `d0`, `d1`, `delta1`, `delta2`,
  `d_squared_zero`, `delta_squared_zero`, `laplacian`, `laplacian_triangle`, `alpha`, `beta`,
  `split`, `hodge_reconstruction`, `exact_is_closed`, `coexact_is_coclosed`,
  `potential_zero_mean`, `harmonic_vanishes`, `dot`, `hodge_orthogonal`,
  `hodge_components_unique`) and `pfp/documentation/qddc_finite_calculus.md` (section
  "Carrier, differential, and Hodge decomposition");
- `pfp/infrastructure/tower_evidence/level_engine/v1/payload/three_way_split/`
  (`lean/ThreeWaySplit.lean`: `SplitData`, `rimsClose`, `balanced`, `rebuilds`, `split_pos`,
  `split_near_mark`, `split_near_rim`, `split_near_balance` and the twelve `decide`
  verdicts; `spec.py` module docstring; `RESTATEMENT.md`; `instance.json`; `expect.json`;
  `mutation.json`), and its copy under `pfp/infrastructure/tower_research/level_engine/payload/three_way_split/`
  (same `spec.py` and `RESTATEMENT.md` up to import paths, no `.lean` file);
- `workflows/tasks/calibration_task_bank/tasks/hodge_split/check.py` (`EDGES`, `TRIANGLES`,
  `FLOW`, `reference`) and `prompt.md`;
- `workflows/tasks/hodge_decomposition/run.py` (`exercise_report`, rows P11.1 to P11.3), read as
  reference only.
This is a Lean 4.33 core-only reconstruction, not a copy: the legacy Hodge file uses Mathlib
over `ℚ`, the three-way split certificates use an exact-rational library, and the two-hole
split is a Python check.

Layer: formal distinction (the algebra of a declared finite cochain complex with a declared
inner product). It is not a solver, not an operational specification and not a performed
witnessing; no physical or semantic reading is attached.

Content.
Part A, for every finite 2-complex given by integer incidence tables `d0` (sides by points)
and `d1` (cells by sides) on index ranges `0..nV-1`, `0..nE-1`, `0..nF-1`:
`d0_adjoint` and `d1_adjoint` (the transposes are adjoint for the unit inner product, by
exchanging two finite sums, `sumTo_swap`); `nilpotent_d` and `nilpotent_delta` (from
`d1 d0 = 0`, written `RimsClose`, both `d1 (d0 p) = 0` and `d0^T (d1^T q) = 0`);
`exact_perp_harmonic`, `harmonic_perp_coexact`, `exact_perp_coexact` and their conjunction
`three_way_orthogonal` (`d0 p`, `h`, `d1^T q` pairwise orthogonal, each from exactly the one
hypothesis it needs: `d0^T h = 0`, `d1 h = 0`, `d1 d0 = 0`); `split_energy` (the square norm
of a split load is the sum of the square norms of its parts); `split_unique` (two splits of the
same load have equal parts).
Part B, the filled oriented triangle with edges `(01, 02, 12)` and face `012`, over Int scaled
by 3: `triangle_laplacian` (`d0 d0^T + d1^T d1 = 3 id` on `C^1`); `triangle_reconstruction`
(`3 g = d0 (d0^T g) + d1^T (d1 g) + 0`); `triangle_orthogonal`; `triangle_harmonic_vanishes`;
`triangle_components_unique`; `triangle_potential_zero_mean`; `triangle_d_squared_zero` and
`triangle_delta_squared_zero`.
Part C, the two-triangle fixture `split_pos` of `three_way_split` (4 points, 5 sides, one
filled cell), scaled by 24: `twoTri_rims_close`, `twoTri_balanced`, `twoTri_rebuilds` (decided),
`twoTri_orthogonal` (from Part A, not decided), `twoTri_energy` (`576 = 360 + 24 + 192`).
Part D, the two-hole complex of `hodge_split` (`V = 6`, `E = 9`, faces `012`, `234`), scaled
by 2: `twoHole_rims_close`, `twoHole_balanced`, `twoHole_rebuilds`
(`2f = d0 (2p) + d1^T (2q) + 2h`), `twoHole_harmonic_norm` (`|2h|^2 = 24`, so `|h|^2 = 6`),
`twoHole_orthogonal`, `twoHole_split_unique` (with `p 0 = 0` every split of `2f` has the stated
potential, harmonic part and face weights). The rank certificate for `b1 = 2`:
`twoHole_d0_kernel` (the kernel of `d0` is the constants), `twoHole_d0_rank_certificate`
(the five free vertices `1..5` parametrize the image of `d0` injectively, so rank `d0 = 5`),
`twoHole_d1_onto` (two explicit preimages of the unit face vectors, so rank `d1 = 2`),
`twoHole_harmonic_basis` (two explicit balanced vectors `u`, `w`, independent, and
`3 h = h 7 * u + h 8 * w` for every balanced `h`, so the balanced space has dimension 2 over
`ℚ`), and `twoHole_betti` (`b0 = 6 - 5 = 1`, `b1 = 9 - 5 - 2 = 2` equal to the basis size,
`b2 = 2 - 2 = 0`, Euler characteristic `-1`). No rank is decided by `decide`; each rank number
is the length of a certificate list whose properties are the theorems above.

Admissions: `S0_lean_core_host`; the chosen carrier (points, sides and cells are `Nat` indices
below `nV`, `nE`, `nF`; cochains are `Nat → Int`; incidence tables are `Nat → Nat → Int`, read
only on the index ranges); the supplied incidence tables (orientation by vertex order, as in
the sources); the declared inner product: the unweighted Euclidean sum `Σ_{i<n} x i * y i` on
each degree (the legacy "Euclidean star"); Int coefficients with cleared denominators, so the
fixtures cover rational data only, and no real-valued version is claimed; the scalings
(3 for the triangle, 24 for `split_pos`, 2 for the two-hole complex) are supplied; the levels
`p`, face weights `q` and balanced parts `h` of the fixtures are supplied, not computed;
`DecidableEq Int` for the decided fixtures. The normalization `p 0 = 0` is a hypothesis of
`twoHole_split_unique`. Rank is not defined as a function here: the certificate lists are the
admitted reading of rank and Betti number (`b_k = dim C_k - rank d_{k-1} - rank d_k`).

No minimum or lower bound is claimed.

Differences from the legacy. (1) `Qddc.lean` works over `ℚ` with Mathlib and divides by 3
(`alpha = delta1 g / 3`); here every triangle statement is multiplied by 3 and stays in Int, so
`3 g` is split instead of `g`. `delta1`, `delta2` are the transposes `d0^T`, `d1^T` of the
general tables, not separate definitions. The additive-group generality of `d_squared_zero` and
`delta_squared_zero` is not carried: they are stated over Int, for every complex with
`d1 d0 = 0` (Part A) and on the triangle. (2) The three-way split legacy only decides three
verdicts per fixture; its spec and restatement assert pairwise orthogonality without a check.
Here orthogonality is a theorem for every finite 2-complex (Part A), and the fixture
`split_pos` is scaled by 24 to clear the denominators of `p` and `h`. Its near-miss fixtures
are kept as countermodels: `split_near_rim` (`nearRim_*`, a cell whose rim does not close and
whose exact and rim parts are not orthogonal), `split_near_balance` (`nearBalance_*`, `d0^T h`
nonzero and `d0 p`, `h` not orthogonal) and `split_near_mark` (`nearMark_not_rebuilds`). A
third countermodel `curlLoad_*` shows `d1 h = 0` is needed. The relational clauses
(`tail_given`, `one_tail`, ...) and the 0/1 load encoding are not carried; the load is any
Int vector. Existence of a split is not claimed for every complex, only checked on fixtures.
(3) The two-hole check computes `b1 = 2` by Gaussian elimination and the split by solving
normal equations; here the split is supplied and checked, and `b1 = 2` comes from the explicit
rank certificate. Uniqueness, which the check asserts, is a theorem (`twoHole_split_unique`).
(4) The P11 rows of `run.py` are reference only; the hollow triangle cycle `(1, -1, 1)` appears
as `hollow_cycle_harmonic`, the countermodel for dropping the face in
`triangle_harmonic_vanishes`. The continuum refusals, the complement-face map and the
Hermitian-matrix coefficients of the QDDC documentation are not carried.

Negative fixtures: `hollow_cycle_harmonic` (no face: a nonzero balanced cycle has zero
Laplacian); `triangle_cycle_not_closed` and `triangle_gradient_not_coclosed` (each half of the
harmonic hypothesis is needed in `triangle_harmonic_vanishes`); `nearRim_not_closed`,
`nearRim_not_perp`; `nearBalance_not_balanced`, `nearBalance_not_perp`;
`curlLoad_coclosed`, `curlLoad_not_perp`; `nearMark_not_rebuilds`; `rimless_split_not_unique`
(one side with a cell whose rim does not close: two splits of the same load with different
exact parts, so `split_unique` needs `d1 d0 = 0`); `twoTri_unbalanced_split` and
`twoHole_unbalanced_split` (an unbalanced part can carry the whole load); `twoHole_shifted_split`
(without `p 0 = 0` a second potential gives the same split).
-/

namespace WitnessedDifference.DiscreteHodgeSplit

/-! ## Part A: finite sums, adjointness and orthogonality -/

/-- `sumTo n f = f 0 + ... + f (n - 1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- The declared unweighted inner product on a degree with `n` cells. -/
def inner (n : Nat) (x y : Nat → Int) : Int := sumTo n (fun i => x i * y i)

/-- `(d0 p) e = Σ_v d0 e v * p v`. -/
def applyD0 (nV : Nat) (d0 : Nat → Nat → Int) (p : Nat → Int) : Nat → Int :=
  fun e => sumTo nV (fun v => d0 e v * p v)

/-- `(d0^T x) v = Σ_e d0 e v * x e`. -/
def applyD0T (nE : Nat) (d0 : Nat → Nat → Int) (x : Nat → Int) : Nat → Int :=
  fun v => sumTo nE (fun e => d0 e v * x e)

/-- `(d1 x) c = Σ_e d1 c e * x e`. -/
def applyD1 (nE : Nat) (d1 : Nat → Nat → Int) (x : Nat → Int) : Nat → Int :=
  fun c => sumTo nE (fun e => d1 c e * x e)

/-- `(d1^T q) e = Σ_c d1 c e * q c`. -/
def applyD1T (nF : Nat) (d1 : Nat → Nat → Int) (q : Nat → Int) : Nat → Int :=
  fun e => sumTo nF (fun c => d1 c e * q c)

/-- `d1 d0 = 0` as a table identity: every rim is closed. -/
def RimsClose (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) : Prop :=
  ∀ c, c < nF → ∀ v, v < nV → sumTo nE (fun e => d1 c e * d0 e v) = 0

/-- `d0^T h = 0` and `d1 h = 0`. -/
def Balanced (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (h : Nat → Int) : Prop :=
  (∀ v, v < nV → applyD0T nE d0 h v = 0) ∧ (∀ c, c < nF → applyD1 nE d1 h c = 0)

/-- `d0 p + h + d1^T q = f` on every side. -/
def Rebuilds (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (f p h q : Nat → Int) : Prop :=
  ∀ e, e < nE → applyD0 nV d0 p e + h e + applyD1T nF d1 q e = f e

instance (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) : Decidable (RimsClose nV nE nF d0 d1) := by
  unfold RimsClose; infer_instance

instance (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (h : Nat → Int) :
    Decidable (Balanced nV nE nF d0 d1 h) := by
  unfold Balanced; infer_instance

instance (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (f p h q : Nat → Int) :
    Decidable (Rebuilds nV nE nF d0 d1 f p h q) := by
  unfold Rebuilds; infer_instance

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumTo_zero (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
    rfl

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih]
    omega

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo]
    rw [ih]
    omega

theorem sumTo_mul_left (n : Nat) (a : Int) (f : Nat → Int) :
    a * sumTo n f = sumTo n (fun i => a * f i) := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo]
    rw [Int.mul_add, ih]

theorem sumTo_mul_right (n : Nat) (a : Int) (f : Nat → Int) :
    sumTo n f * a = sumTo n (fun i => f i * a) := by
  rw [Int.mul_comm, sumTo_mul_left]
  exact sumTo_congr n _ _ (fun i _ => Int.mul_comm a (f i))

/-- Exchange of two finite sums. -/
theorem sumTo_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumTo m (fun i => sumTo n (fun j => f i j)) = sumTo n (fun j => sumTo m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumTo_zero n _ (fun _ _ => rfl)).symm
  | succ k ih =>
    simp only [sumTo]
    rw [ih, ← sumTo_add]

theorem sumTo_sq_nonneg (n : Nat) (x : Nat → Int) : 0 ≤ sumTo n (fun i => x i * x i) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumTo]
    have hsq : 0 ≤ x m * x m := by
      rcases Int.le_total 0 (x m) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    omega

/-- A sum of squares vanishes only when every term vanishes. -/
theorem sumTo_sq_eq_zero (n : Nat) (x : Nat → Int) (h : sumTo n (fun i => x i * x i) = 0) :
    ∀ i, i < n → x i = 0 := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    simp only [sumTo] at h
    have h0 := sumTo_sq_nonneg m x
    have hsq : 0 ≤ x m * x m := by
      rcases Int.le_total 0 (x m) with h' | h'
      · exact Int.mul_nonneg h' h'
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
    have hm : x m * x m = 0 := by omega
    have hrest : sumTo m (fun i => x i * x i) = 0 := by omega
    intro i hi
    rcases Nat.lt_or_ge i m with hlt | hge
    · exact ih hrest i hlt
    · have hi' : i = m := by omega
      subst hi'
      rcases Int.mul_eq_zero.mp hm with h1 | h1 <;> exact h1

theorem inner_comm (n : Nat) (x y : Nat → Int) : inner n x y = inner n y x :=
  sumTo_congr n _ _ (fun i _ => Int.mul_comm (x i) (y i))

theorem inner_congr_right (n : Nat) (x y z : Nat → Int) (h : ∀ i, i < n → y i = z i) :
    inner n x y = inner n x z :=
  sumTo_congr n _ _ (fun i hi => by rw [h i hi])

theorem inner_add_right (n : Nat) (x y z : Nat → Int) :
    inner n x (fun i => y i + z i) = inner n x y + inner n x z := by
  unfold inner
  rw [← sumTo_add]
  exact sumTo_congr n _ _ (fun i _ => Int.mul_add (x i) (y i) (z i))

theorem inner_zero_right (n : Nat) (x y : Nat → Int) (h : ∀ i, i < n → y i = 0) :
    inner n x y = 0 :=
  sumTo_zero n _ (fun i hi => by rw [h i hi, Int.mul_zero])

/-- A sum `Σ_i m i * (x i - y i)` splits; every apply map is linear by this. -/
theorem sumTo_mul_sub (n : Nat) (m x y : Nat → Int) :
    sumTo n (fun i => m i * (x i - y i)) = sumTo n (fun i => m i * x i) - sumTo n (fun i => m i * y i) := by
  rw [← sumTo_sub]
  exact sumTo_congr n _ _ (fun i _ => Int.mul_sub (m i) (x i) (y i))

/-- `<d0 p, x> = <p, d0^T x>`. -/
theorem d0_adjoint (nV nE : Nat) (d0 : Nat → Nat → Int) (p x : Nat → Int) :
    inner nE (applyD0 nV d0 p) x = inner nV p (applyD0T nE d0 x) := by
  unfold inner applyD0 applyD0T
  have h1 : sumTo nE (fun e => sumTo nV (fun v => d0 e v * p v) * x e)
      = sumTo nE (fun e => sumTo nV (fun v => p v * (d0 e v * x e))) :=
    sumTo_congr nE _ _ (fun e _ => by
      rw [sumTo_mul_right]
      exact sumTo_congr nV _ _ (fun v _ => by
        rw [Int.mul_assoc, Int.mul_left_comm]))
  rw [h1, sumTo_swap]
  exact sumTo_congr nV _ _ (fun v _ => (sumTo_mul_left nE (p v) _).symm)

/-- `<x, d1^T q> = <d1 x, q>`. -/
theorem d1_adjoint (nE nF : Nat) (d1 : Nat → Nat → Int) (x q : Nat → Int) :
    inner nE x (applyD1T nF d1 q) = inner nF (applyD1 nE d1 x) q := by
  unfold inner applyD1 applyD1T
  have h1 : sumTo nE (fun e => x e * sumTo nF (fun c => d1 c e * q c))
      = sumTo nE (fun e => sumTo nF (fun c => d1 c e * x e * q c)) :=
    sumTo_congr nE _ _ (fun e _ => by
      rw [sumTo_mul_left]
      exact sumTo_congr nF _ _ (fun c _ => by
        rw [← Int.mul_assoc, Int.mul_comm (x e) (d1 c e)]))
  rw [h1, sumTo_swap]
  exact sumTo_congr nF _ _ (fun c _ => (sumTo_mul_right nE (q c) _).symm)

/-- `(d1 (d0 p)) c = Σ_v (d1 d0)_{c v} * p v`. -/
theorem d1_d0_apply (nV nE : Nat) (d0 d1 : Nat → Nat → Int) (p : Nat → Int) (c : Nat) :
    applyD1 nE d1 (applyD0 nV d0 p) c
      = sumTo nV (fun v => sumTo nE (fun e => d1 c e * d0 e v) * p v) := by
  unfold applyD1 applyD0
  have h1 : sumTo nE (fun e => d1 c e * sumTo nV (fun v => d0 e v * p v))
      = sumTo nE (fun e => sumTo nV (fun v => d1 c e * d0 e v * p v)) :=
    sumTo_congr nE _ _ (fun e _ => by
      rw [sumTo_mul_left]
      exact sumTo_congr nV _ _ (fun v _ => by rw [Int.mul_assoc]))
  rw [h1, sumTo_swap]
  exact sumTo_congr nV _ _ (fun v _ => (sumTo_mul_right nE (p v) _).symm)

/-- `(d0^T (d1^T q)) v = Σ_c (d1 d0)_{c v} * q c`. -/
theorem delta_delta_apply (nE nF : Nat) (d0 d1 : Nat → Nat → Int) (q : Nat → Int) (v : Nat) :
    applyD0T nE d0 (applyD1T nF d1 q) v
      = sumTo nF (fun c => sumTo nE (fun e => d1 c e * d0 e v) * q c) := by
  unfold applyD0T applyD1T
  have h1 : sumTo nE (fun e => d0 e v * sumTo nF (fun c => d1 c e * q c))
      = sumTo nE (fun e => sumTo nF (fun c => d1 c e * d0 e v * q c)) :=
    sumTo_congr nE _ _ (fun e _ => by
      rw [sumTo_mul_left]
      exact sumTo_congr nF _ _ (fun c _ => by
        rw [← Int.mul_assoc, Int.mul_comm (d0 e v) (d1 c e)]))
  rw [h1, sumTo_swap]
  exact sumTo_congr nF _ _ (fun c _ => (sumTo_mul_right nE (q c) _).symm)

/-- `d1 d0 = 0` gives `d1 (d0 p) = 0` for every potential `p`. -/
theorem nilpotent_d (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (p : Nat → Int) :
    ∀ c, c < nF → applyD1 nE d1 (applyD0 nV d0 p) c = 0 := by
  intro c hc
  rw [d1_d0_apply]
  exact sumTo_zero nV _ (fun v hv => by rw [hr c hc v hv, Int.zero_mul])

/-- `d1 d0 = 0` gives `d0^T (d1^T q) = 0` for every face weight `q`. -/
theorem nilpotent_delta (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (q : Nat → Int) :
    ∀ v, v < nV → applyD0T nE d0 (applyD1T nF d1 q) v = 0 := by
  intro v hv
  rw [delta_delta_apply]
  exact sumTo_zero nF _ (fun c hc => by rw [hr c hc v hv, Int.zero_mul])

/-- `d0^T h = 0` gives `<d0 p, h> = 0`. -/
theorem exact_perp_harmonic (nV nE : Nat) (d0 : Nat → Nat → Int) (p h : Nat → Int)
    (hb : ∀ v, v < nV → applyD0T nE d0 h v = 0) :
    inner nE (applyD0 nV d0 p) h = 0 := by
  rw [d0_adjoint]
  exact inner_zero_right nV p _ hb

/-- `d1 h = 0` gives `<h, d1^T q> = 0`. -/
theorem harmonic_perp_coexact (nE nF : Nat) (d1 : Nat → Nat → Int) (h q : Nat → Int)
    (hb : ∀ c, c < nF → applyD1 nE d1 h c = 0) :
    inner nE h (applyD1T nF d1 q) = 0 := by
  rw [d1_adjoint, inner_comm]
  exact inner_zero_right nF q _ hb

/-- `d1 d0 = 0` gives `<d0 p, d1^T q> = 0`. -/
theorem exact_perp_coexact (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (p q : Nat → Int) :
    inner nE (applyD0 nV d0 p) (applyD1T nF d1 q) = 0 := by
  rw [d1_adjoint, inner_comm]
  exact inner_zero_right nF q _ (nilpotent_d nV nE nF d0 d1 hr p)

/-- The three parts `d0 p`, `h`, `d1^T q` are pairwise orthogonal. -/
theorem three_way_orthogonal (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (p h q : Nat → Int) (hb : Balanced nV nE nF d0 d1 h) :
    inner nE (applyD0 nV d0 p) h = 0 ∧ inner nE h (applyD1T nF d1 q) = 0 ∧
      inner nE (applyD0 nV d0 p) (applyD1T nF d1 q) = 0 :=
  ⟨exact_perp_harmonic nV nE d0 p h hb.1, harmonic_perp_coexact nE nF d1 h q hb.2,
    exact_perp_coexact nV nE nF d0 d1 hr p q⟩

/-- Pythagoras for a split load. -/
theorem split_energy (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (f p h q : Nat → Int) (hb : Balanced nV nE nF d0 d1 h)
    (hs : Rebuilds nV nE nF d0 d1 f p h q) :
    inner nE f f = inner nE (applyD0 nV d0 p) (applyD0 nV d0 p) + inner nE h h
      + inner nE (applyD1T nF d1 q) (applyD1T nF d1 q) := by
  obtain ⟨o1, o2, o3⟩ := three_way_orthogonal nV nE nF d0 d1 hr p h q hb
  let a := applyD0 nV d0 p
  let c := applyD1T nF d1 q
  have o1 : inner nE a h = 0 := o1
  have o2 : inner nE h c = 0 := o2
  have o3 : inner nE a c = 0 := o3
  have hf : ∀ e, e < nE → f e = (fun i => a i + h i) e + c e := fun e he => (hs e he).symm
  have expand : ∀ x : Nat → Int, inner nE x f = inner nE x a + inner nE x h + inner nE x c := by
    intro x
    rw [inner_congr_right nE x f _ hf, inner_add_right, inner_add_right]
  rw [inner_comm nE f f, expand, inner_comm nE f a, inner_comm nE f h, inner_comm nE f c,
    expand a, expand h, expand c]
  have o1' : inner nE h a = 0 := by rw [inner_comm]; exact o1
  have o2' : inner nE c h = 0 := by rw [inner_comm]; exact o2
  have o3' : inner nE c a = 0 := by rw [inner_comm]; exact o3
  show inner nE a a + inner nE a h + inner nE a c + (inner nE h a + inner nE h h + inner nE h c)
      + (inner nE c a + inner nE c h + inner nE c c) = inner nE a a + inner nE h h + inner nE c c
  omega

theorem applyD0_sub (nV : Nat) (d0 : Nat → Nat → Int) (p p' : Nat → Int) (e : Nat) :
    applyD0 nV d0 (fun v => p v - p' v) e = applyD0 nV d0 p e - applyD0 nV d0 p' e :=
  sumTo_mul_sub nV (d0 e) p p'

theorem applyD1T_sub (nF : Nat) (d1 : Nat → Nat → Int) (q q' : Nat → Int) (e : Nat) :
    applyD1T nF d1 (fun c => q c - q' c) e = applyD1T nF d1 q e - applyD1T nF d1 q' e :=
  sumTo_mul_sub nF (fun c => d1 c e) q q'

theorem balanced_sub (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (h h' : Nat → Int)
    (hb : Balanced nV nE nF d0 d1 h) (hb' : Balanced nV nE nF d0 d1 h') :
    Balanced nV nE nF d0 d1 (fun e => h e - h' e) := by
  refine ⟨fun v hv => ?_, fun c hc => ?_⟩
  · show sumTo nE (fun e => d0 e v * (h e - h' e)) = 0
    rw [sumTo_mul_sub]
    have h1 := hb.1 v hv
    have h2 := hb'.1 v hv
    unfold applyD0T at h1 h2
    omega
  · show sumTo nE (fun e => d1 c e * (h e - h' e)) = 0
    rw [sumTo_mul_sub]
    have h1 := hb.2 c hc
    have h2 := hb'.2 c hc
    unfold applyD1 at h1 h2
    omega

/-- Two splits of the same load have the same exact part, balanced part and rim part. -/
theorem split_unique (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)
    (hr : RimsClose nV nE nF d0 d1) (f p h q p' h' q' : Nat → Int)
    (hb : Balanced nV nE nF d0 d1 h) (hb' : Balanced nV nE nF d0 d1 h')
    (hs : Rebuilds nV nE nF d0 d1 f p h q) (hs' : Rebuilds nV nE nF d0 d1 f p' h' q') :
    ∀ e, e < nE → applyD0 nV d0 p e = applyD0 nV d0 p' e ∧ h e = h' e ∧
      applyD1T nF d1 q e = applyD1T nF d1 q' e := by
  let dp : Nat → Int := fun v => p v - p' v
  let dq : Nat → Int := fun c => q c - q' c
  let a := applyD0 nV d0 dp
  let b : Nat → Int := fun e => h e - h' e
  let c := applyD1T nF d1 dq
  have hbb : Balanced nV nE nF d0 d1 b := balanced_sub nV nE nF d0 d1 h h' hb hb'
  obtain ⟨oab, obc, oac⟩ := three_way_orthogonal nV nE nF d0 d1 hr dp b dq hbb
  have oab : inner nE a b = 0 := oab
  have obc : inner nE b c = 0 := obc
  have oac : inner nE a c = 0 := oac
  have hsum : ∀ e, e < nE → (fun i => (fun i => a i + b i) i + c i) e = 0 := by
    intro e he
    have h1 := hs e he
    have h2 := hs' e he
    show applyD0 nV d0 dp e + (h e - h' e) + applyD1T nF d1 dq e = 0
    rw [applyD0_sub, applyD1T_sub]
    omega
  have tot : ∀ x : Nat → Int, inner nE x a + inner nE x b + inner nE x c = 0 := by
    intro x
    rw [← inner_add_right, ← inner_add_right]
    exact inner_zero_right nE x _ hsum
  have za : inner nE a a = 0 := by
    have := tot a
    omega
  have oba : inner nE b a = 0 := by rw [inner_comm]; exact oab
  have oca : inner nE c a = 0 := by rw [inner_comm]; exact oac
  have ocb : inner nE c b = 0 := by rw [inner_comm]; exact obc
  have zb : inner nE b b = 0 := by
    have := tot b
    omega
  have zc : inner nE c c = 0 := by
    have := tot c
    omega
  intro e he
  have ea := sumTo_sq_eq_zero nE a za e he
  have eb := sumTo_sq_eq_zero nE b zb e he
  have ec := sumTo_sq_eq_zero nE c zc e he
  have ea' : applyD0 nV d0 p e - applyD0 nV d0 p' e = 0 := by
    rw [← applyD0_sub]; exact ea
  have ec' : applyD1T nF d1 q e - applyD1T nF d1 q' e = 0 := by
    rw [← applyD1T_sub]; exact ec
  have eb' : h e - h' e = 0 := eb
  exact ⟨by omega, by omega, by omega⟩

/-- The Hodge Laplacian on `C^1`: `d0 d0^T + d1^T d1`. -/
def laplacian (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) (g : Nat → Int) : Nat → Int :=
  fun e => applyD0 nV d0 (applyD0T nE d0 g) e + applyD1T nF d1 (applyD1 nE d1 g) e

/-- Read a list as a cochain (zero outside the list). -/
def vec (l : List Int) : Nat → Int := fun i => l.getD i 0

/-- Read a list of rows as an incidence table. -/
def tbl (l : List (List Int)) : Nat → Nat → Int := fun i j => (l.getD i []).getD j 0

/-! ## Part B: the filled triangle, over Int scaled by 3

Edges in the order `(01, 02, 12)`, oriented by vertex order; one face `012` with rim
`g 12 - g 02 + g 01`. -/

def triangleD0 : Nat → Nat → Int := tbl [[-1, 1, 0], [-1, 0, 1], [0, -1, 1]]
def triangleD1 : Nat → Nat → Int := tbl [[1, -1, 1]]

theorem triangle_rims_close : RimsClose 3 3 1 triangleD0 triangleD1 := by decide

/-- `d1 (d0 f) = 0` on the triangle, for every vertex function `f`. -/
theorem triangle_d_squared_zero (f : Nat → Int) :
    applyD1 3 triangleD1 (applyD0 3 triangleD0 f) 0 = 0 :=
  nilpotent_d 3 3 1 triangleD0 triangleD1 triangle_rims_close f 0 (by decide)

/-- `delta1 (delta2 h) = 0` on the triangle, for every face value `h`. -/
theorem triangle_delta_squared_zero (h : Nat → Int) :
    ∀ v, v < 3 → applyD0T 3 triangleD0 (applyD1T 1 triangleD1 h) v = 0 :=
  nilpotent_delta 3 3 1 triangleD0 triangleD1 triangle_rims_close h

/-- The Laplacian on `C^1` of the filled triangle is `3 * id`. -/
theorem triangle_laplacian (g : Nat → Int) :
    ∀ e, e < 3 → laplacian 3 3 1 triangleD0 triangleD1 g e = 3 * g e := by
  intro e he
  match e, he with
  | 0, _ => simp [laplacian, applyD0, applyD0T, applyD1, applyD1T, sumTo, triangleD0,
      triangleD1, tbl]; omega
  | 1, _ => simp [laplacian, applyD0, applyD0T, applyD1, applyD1T, sumTo, triangleD0,
      triangleD1, tbl]; omega
  | 2, _ => simp [laplacian, applyD0, applyD0T, applyD1, applyD1T, sumTo, triangleD0,
      triangleD1, tbl]; omega

/-- `3 g = d0 (d0^T g) + 0 + d1^T (d1 g)`: the scaled form of `g = d0 alpha + delta2 beta`. -/
theorem triangle_reconstruction (g : Nat → Int) :
    Rebuilds 3 3 1 triangleD0 triangleD1 (fun e => 3 * g e) (applyD0T 3 triangleD0 g)
      (fun _ => 0) (applyD1 3 triangleD1 g) := by
  intro e he
  show applyD0 3 triangleD0 (applyD0T 3 triangleD0 g) e + 0
      + applyD1T 1 triangleD1 (applyD1 3 triangleD1 g) e = 3 * g e
  rw [← triangle_laplacian g e he, Int.add_zero]
  rfl

/-- The exact and coexact parts of `3 g` are orthogonal. -/
theorem triangle_orthogonal (g : Nat → Int) :
    inner 3 (applyD0 3 triangleD0 (applyD0T 3 triangleD0 g))
      (applyD1T 1 triangleD1 (applyD1 3 triangleD1 g)) = 0 :=
  exact_perp_coexact 3 3 1 triangleD0 triangleD1 triangle_rims_close _ _

/-- A closed and coclosed edge function on the filled triangle is zero. -/
theorem triangle_harmonic_vanishes (g : Nat → Int)
    (hb : Balanced 3 3 1 triangleD0 triangleD1 g) : ∀ e, e < 3 → g e = 0 := by
  intro e he
  have hl := triangle_laplacian g e he
  have z0 : applyD0 3 triangleD0 (applyD0T 3 triangleD0 g) e = 0 :=
    sumTo_zero 3 _ (fun v hv => by rw [hb.1 v hv, Int.mul_zero])
  have z1 : applyD1T 1 triangleD1 (applyD1 3 triangleD1 g) e = 0 :=
    sumTo_zero 1 _ (fun c hc => by rw [hb.2 c hc, Int.mul_zero])
  unfold laplacian at hl
  omega

theorem zero_balanced (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int) :
    Balanced nV nE nF d0 d1 (fun _ => 0) :=
  ⟨fun _ _ => sumTo_zero _ _ (fun _ _ => Int.mul_zero _),
    fun _ _ => sumTo_zero _ _ (fun _ _ => Int.mul_zero _)⟩

/-- Any split of `3 g` with a balanced part has the canonical components, and its balanced
part is zero. -/
theorem triangle_components_unique (g a b h : Nat → Int)
    (hb : Balanced 3 3 1 triangleD0 triangleD1 h)
    (hs : Rebuilds 3 3 1 triangleD0 triangleD1 (fun e => 3 * g e) a h b) :
    ∀ e, e < 3 → applyD0 3 triangleD0 a e = applyD0 3 triangleD0 (applyD0T 3 triangleD0 g) e ∧
      h e = 0 ∧ applyD1T 1 triangleD1 b e = applyD1T 1 triangleD1 (applyD1 3 triangleD1 g) e :=
  split_unique 3 3 1 triangleD0 triangleD1 triangle_rims_close _ a h b _ (fun _ => 0) _ hb
    (zero_balanced 3 3 1 triangleD0 triangleD1) hs (triangle_reconstruction g)

/-- The canonical potential `d0^T g` has zero mean. -/
theorem triangle_potential_zero_mean (g : Nat → Int) :
    sumTo 3 (applyD0T 3 triangleD0 g) = 0 := by
  simp [applyD0T, sumTo, triangleD0, tbl]
  omega

/-- The triangle cycle `(1, -1, 1)`. -/
def triCycle : Nat → Int := vec [1, -1, 1]

/-- Without the face (`nF = 0`), the cycle is balanced, nonzero, and has zero Laplacian. -/
theorem hollow_cycle_harmonic :
    Balanced 3 3 0 triangleD0 triangleD1 triCycle ∧
      (∀ e, e < 3 → laplacian 3 3 0 triangleD0 triangleD1 triCycle e = 0) ∧ triCycle 0 ≠ 0 := by
  decide

/-- With the face, the cycle is coclosed but not closed: `d1 h = 0` is needed in
`triangle_harmonic_vanishes`. -/
theorem triangle_cycle_not_closed :
    (∀ v, v < 3 → applyD0T 3 triangleD0 triCycle v = 0) ∧ applyD1 3 triangleD1 triCycle 0 = 3 ∧
      triCycle 0 ≠ 0 := by
  decide

/-- The gradient `d0` of the indicator of vertex 0 is closed but not coclosed: `d0^T h = 0` is
needed in `triangle_harmonic_vanishes`. -/
theorem triangle_gradient_not_coclosed :
    (∀ c, c < 1 → applyD1 3 triangleD1 (vec [-1, -1, 0]) c = 0) ∧
      applyD0T 3 triangleD0 (vec [-1, -1, 0]) 0 = 2 ∧ vec [-1, -1, 0] 0 ≠ 0 := by
  decide

/-! ## Part C: the `three_way_split` fixture, scaled by 24

Points `0..3`; sides `(0,1), (1,2), (0,2), (1,3), (2,3)`; one filled cell with rim
`s0 + s1 - s2`. The load is `24` on side 0. -/

def twoTriD0 : Nat → Nat → Int :=
  tbl [[-1, 1, 0, 0], [0, -1, 1, 0], [-1, 0, 1, 0], [0, -1, 0, 1], [0, 0, -1, 1]]
def twoTriD1 : Nat → Nat → Int := tbl [[1, 1, -1, 0, 0]]
def twoTriLoad : Nat → Int := vec [24, 0, 0, 0, 0]
def twoTriP : Nat → Int := vec [0, 15, 9, 12]
def twoTriQ : Nat → Int := vec [8]
def twoTriH : Nat → Int := vec [1, -2, -1, 3, -3]

theorem twoTri_rims_close : RimsClose 4 5 1 twoTriD0 twoTriD1 := by decide

theorem twoTri_balanced : Balanced 4 5 1 twoTriD0 twoTriD1 twoTriH := by decide

theorem twoTri_rebuilds : Rebuilds 4 5 1 twoTriD0 twoTriD1 twoTriLoad twoTriP twoTriH twoTriQ := by
  decide

theorem twoTri_orthogonal :
    inner 5 (applyD0 4 twoTriD0 twoTriP) twoTriH = 0 ∧
      inner 5 twoTriH (applyD1T 1 twoTriD1 twoTriQ) = 0 ∧
      inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD1T 1 twoTriD1 twoTriQ) = 0 :=
  three_way_orthogonal 4 5 1 twoTriD0 twoTriD1 twoTri_rims_close _ _ _ twoTri_balanced

/-- `|24 c|^2 = 576 = 360 + 24 + 192`, the square norms of the three parts. -/
theorem twoTri_energy :
    inner 5 twoTriLoad twoTriLoad = 576 ∧
      inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD0 4 twoTriD0 twoTriP) = 360 ∧
      inner 5 twoTriH twoTriH = 24 ∧
      inner 5 (applyD1T 1 twoTriD1 twoTriQ) (applyD1T 1 twoTriD1 twoTriQ) = 192 := by
  have e1 : inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD0 4 twoTriD0 twoTriP) = 360 := by decide
  have e2 : inner 5 twoTriH twoTriH = 24 := by decide
  have e3 : inner 5 (applyD1T 1 twoTriD1 twoTriQ) (applyD1T 1 twoTriD1 twoTriQ) = 192 := by
    decide
  have e := split_energy 4 5 1 twoTriD0 twoTriD1 twoTri_rims_close _ _ _ _ twoTri_balanced
    twoTri_rebuilds
  exact ⟨by omega, e1, e2, e3⟩

/-- `split_near_rim`: the rim `s0 + s1 + s2` does not close. -/
def nearRimD1 : Nat → Nat → Int := tbl [[1, 1, 1, 0, 0]]

theorem nearRim_not_closed : ¬ RimsClose 4 5 1 twoTriD0 nearRimD1 := by decide

/-- With that rim, `d1 (d0 p)` and `d0^T (d1^T q)` are nonzero and the exact and rim parts are
not orthogonal: `d1 d0 = 0` is needed in `nilpotent_d`, `nilpotent_delta` and
`exact_perp_coexact`. -/
theorem nearRim_not_perp :
    applyD1 5 nearRimD1 (applyD0 4 twoTriD0 twoTriP) 0 = 18 ∧
      applyD0T 5 twoTriD0 (applyD1T 1 nearRimD1 twoTriQ) 0 = -16 ∧
      inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD1T 1 nearRimD1 twoTriQ) = 144 := by decide

/-- One side `0 → 1` with a cell whose rim is that side alone (`d1 d0 ≠ 0`): the load `1` has
two splits with balanced part `0` and different exact parts, so `split_unique` needs
`d1 d0 = 0`. -/
theorem rimless_split_not_unique :
    ¬ RimsClose 2 1 1 (tbl [[-1, 1]]) (tbl [[1]]) ∧
      Balanced 2 1 1 (tbl [[-1, 1]]) (tbl [[1]]) (fun _ => 0) ∧
      Rebuilds 2 1 1 (tbl [[-1, 1]]) (tbl [[1]]) (vec [1]) (vec [0, 1]) (fun _ => 0) (vec [0]) ∧
      Rebuilds 2 1 1 (tbl [[-1, 1]]) (tbl [[1]]) (vec [1]) (vec [0, 0]) (fun _ => 0) (vec [1]) ∧
      applyD0 2 (tbl [[-1, 1]]) (vec [0, 1]) 0 ≠ applyD0 2 (tbl [[-1, 1]]) (vec [0, 0]) 0 := by
  decide

/-- An unbalanced part can carry the whole load: the load itself as `h`, with `p = q = 0`,
rebuilds it and differs from the balanced part, so `split_unique` needs both parts balanced. -/
theorem twoTri_unbalanced_split :
    Rebuilds 4 5 1 twoTriD0 twoTriD1 twoTriLoad (fun _ => 0) twoTriLoad (fun _ => 0) ∧
      ¬ Balanced 4 5 1 twoTriD0 twoTriD1 twoTriLoad ∧ twoTriLoad 0 ≠ twoTriH 0 := by
  decide

/-- `split_near_balance`: the balanced part with side 3 set to 0. -/
def nearBalanceH : Nat → Int := vec [1, -2, -1, 0, -3]

theorem nearBalance_not_balanced : ¬ Balanced 4 5 1 twoTriD0 twoTriD1 nearBalanceH := by decide

/-- That part is not orthogonal to `d0 p`: `d0^T h = 0` is needed in `exact_perp_harmonic`. -/
theorem nearBalance_not_perp : inner 5 (applyD0 4 twoTriD0 twoTriP) nearBalanceH = 9 := by
  decide

/-- The rim of the cell as a side function: `d0^T`-balanced but not closed. -/
def curlLoad : Nat → Int := vec [1, 1, -1, 0, 0]

theorem curlLoad_coclosed :
    (∀ v, v < 4 → applyD0T 5 twoTriD0 curlLoad v = 0) ∧ applyD1 5 twoTriD1 curlLoad 0 = 3 := by
  decide

/-- It is not orthogonal to `d1^T q`: `d1 h = 0` is needed in `harmonic_perp_coexact`. -/
theorem curlLoad_not_perp : inner 5 curlLoad (applyD1T 1 twoTriD1 twoTriQ) = 24 := by decide

/-- `split_near_mark`: the same parts do not rebuild a load marked on sides 0 and 1. -/
theorem nearMark_not_rebuilds :
    ¬ Rebuilds 4 5 1 twoTriD0 twoTriD1 (vec [24, 24, 0, 0, 0]) twoTriP twoTriH twoTriQ := by
  decide

/-! ## Part D: the two-hole complex of `hodge_split`, scaled by 2

Vertices `0..5`; edges `(0,1), (1,2), (0,2), (2,3), (3,4), (2,4), (4,5), (3,5), (1,5)`;
filled faces `012` and `234`, rim `x(a,b) + x(b,c) - x(a,c)`. -/

def twoHoleD0 : Nat → Nat → Int :=
  tbl [[-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0],
    [0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [0, 0, 0, 0, -1, 1], [0, 0, 0, -1, 0, 1],
    [0, -1, 0, 0, 0, 1]]
def twoHoleD1 : Nat → Nat → Int :=
  tbl [[1, 1, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, -1, 0, 0, 0]]

/-- `2 f` for `f = [3, -1, 2, 0, 4, 1, -2, 5, 1]`. -/
def twoHoleLoad : Nat → Int := vec [6, -2, 4, 0, 8, 2, -4, 10, 2]
/-- `2 p` for `p = (0, 3, 2, 1/2, 9/2, 4)`. -/
def twoHoleP : Nat → Int := vec [0, 6, 4, 1, 9, 8]
/-- `2 q`, with `d1^T q = (0, 0, 0, 1, 1, -1, 0, 0, 0)`. -/
def twoHoleQ : Nat → Int := vec [0, 2]
/-- `2 h` for `h = (0, 0, 0, 1/2, -1, -1/2, -3/2, 3/2, 0)`. -/
def twoHoleH : Nat → Int := vec [0, 0, 0, 1, -2, -1, -3, 3, 0]

theorem twoHole_rims_close : RimsClose 6 9 2 twoHoleD0 twoHoleD1 := by decide

theorem twoHole_balanced : Balanced 6 9 2 twoHoleD0 twoHoleD1 twoHoleH := by decide

theorem twoHole_rebuilds :
    Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad twoHoleP twoHoleH twoHoleQ := by decide

/-- `|2h|^2 = 24`, that is `|h|^2 = 6`. -/
theorem twoHole_harmonic_norm : inner 9 twoHoleH twoHoleH = 24 := by decide

theorem twoHole_orthogonal :
    inner 9 (applyD0 6 twoHoleD0 twoHoleP) twoHoleH = 0 ∧
      inner 9 twoHoleH (applyD1T 2 twoHoleD1 twoHoleQ) = 0 ∧
      inner 9 (applyD0 6 twoHoleD0 twoHoleP) (applyD1T 2 twoHoleD1 twoHoleQ) = 0 :=
  three_way_orthogonal 6 9 2 twoHoleD0 twoHoleD1 twoHole_rims_close _ _ _ twoHole_balanced

/-- The kernel of `d0` is the constants (the complex is connected). -/
theorem twoHole_d0_kernel (p : Nat → Int) (hp : ∀ e, e < 9 → applyD0 6 twoHoleD0 p e = 0) :
    ∀ v, v < 6 → p v = p 0 := by
  have e0 := hp 0 (by decide)
  have e1 := hp 1 (by decide)
  have e3 := hp 3 (by decide)
  have e4 := hp 4 (by decide)
  have e6 := hp 6 (by decide)
  simp [applyD0, sumTo, twoHoleD0, tbl] at e0 e1 e3 e4 e6
  intro v hv
  match v, hv with
  | 0, _ => rfl
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega
  | 4, _ => omega
  | 5, _ => omega

/-- The constants are in the kernel of `d0`. -/
theorem twoHole_d0_const : ∀ e, e < 9 → applyD0 6 twoHoleD0 (fun _ => 1) e = 0 := by decide

/-- Rank certificate for `d0`: the free vertices `1..5`. -/
def d0FreeVertices : List Nat := [1, 2, 3, 4, 5]

/-- `d0` is injective on potentials vanishing at vertex 0, and every image `d0 p` is the image
of such a potential; so the image is parametrized injectively by the free vertices. -/
theorem twoHole_d0_rank_certificate :
    (∀ p : Nat → Int, p 0 = 0 → (∀ e, e < 9 → applyD0 6 twoHoleD0 p e = 0) →
        ∀ v, v < 6 → p v = 0) ∧
      (∀ (p : Nat → Int) (e : Nat),
        applyD0 6 twoHoleD0 p e = applyD0 6 twoHoleD0 (fun v => p v - p 0) e) ∧
      d0FreeVertices.length = 5 := by
  refine ⟨fun p h0 hp v hv => ?_, fun p e => ?_, rfl⟩
  · rw [twoHole_d0_kernel p hp v hv, h0]
  · rw [applyD0_sub]
    have : applyD0 6 twoHoleD0 (fun _ => p 0) e = 0 := by
      simp only [applyD0]
      rw [← sumTo_mul_right]
      have hrow : sumTo 6 (fun v => twoHoleD0 e v) = 0 := by
        match e with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
        | n + 9 => simp [sumTo, twoHoleD0, tbl]
      rw [hrow, Int.zero_mul]
    omega

/-- Rank certificate for `d1`: preimages of the two unit face vectors. -/
def d1Preimages : List (Nat → Int) := [vec [1], vec [0, 0, 0, 1]]

theorem twoHole_d1_onto :
    (∀ c, c < 2 → applyD1 9 twoHoleD1 (vec [1]) c = if c = 0 then 1 else 0) ∧
      (∀ c, c < 2 → applyD1 9 twoHoleD1 (vec [0, 0, 0, 1]) c = if c = 1 then 1 else 0) ∧
      d1Preimages.length = 2 := by
  refine ⟨by decide, by decide, rfl⟩

/-- Two balanced vectors on the two holes. -/
def harmU : Nat → Int := vec [0, 0, 0, 1, -2, -1, -3, 3, 0]
def harmW : Nat → Int := vec [1, -2, -1, -1, -1, -2, -3, 0, 3]
def harmonicBasis : List (Nat → Int) := [harmU, harmW]

/-- The balanced space has the basis `u, w` over the rationals: both are balanced, they are
independent, and `3 h = h 7 * u + h 8 * w` for every balanced `h`. -/
theorem twoHole_harmonic_basis :
    Balanced 6 9 2 twoHoleD0 twoHoleD1 harmU ∧ Balanced 6 9 2 twoHoleD0 twoHoleD1 harmW ∧
      (∀ a b : Int, (∀ e, e < 9 → a * harmU e + b * harmW e = 0) → a = 0 ∧ b = 0) ∧
      (∀ h : Nat → Int, Balanced 6 9 2 twoHoleD0 twoHoleD1 h →
        ∀ e, e < 9 → 3 * h e = h 7 * harmU e + h 8 * harmW e) ∧
      harmonicBasis.length = 2 := by
  refine ⟨by decide, by decide, fun a b hab => ?_, fun h hb => ?_, rfl⟩
  · have h7 := hab 7 (by decide)
    have h8 := hab 8 (by decide)
    simp [harmU, harmW, vec] at h7 h8
    exact ⟨by omega, by omega⟩
  · have v0 := hb.1 0 (by decide)
    have v1 := hb.1 1 (by decide)
    have v2 := hb.1 2 (by decide)
    have v3 := hb.1 3 (by decide)
    have v4 := hb.1 4 (by decide)
    have c0 := hb.2 0 (by decide)
    have c1 := hb.2 1 (by decide)
    simp [applyD0T, applyD1, sumTo, twoHoleD0, twoHoleD1, tbl] at v0 v1 v2 v3 v4 c0 c1
    intro e he
    match e, he with
    | 0, _ => simp [harmU, harmW, vec]; omega
    | 1, _ => simp [harmU, harmW, vec]; omega
    | 2, _ => simp [harmU, harmW, vec]; omega
    | 3, _ => simp [harmU, harmW, vec]; omega
    | 4, _ => simp [harmU, harmW, vec]; omega
    | 5, _ => simp [harmU, harmW, vec]; omega
    | 6, _ => simp [harmU, harmW, vec]; omega
    | 7, _ => simp [harmU, harmW, vec]; omega
    | 8, _ => simp [harmU, harmW, vec]; omega

/-- `b_k = dim C_k - rank d_{k-1} - rank d_k`. -/
def betti (dimC rankIn rankOut : Nat) : Nat := dimC - rankIn - rankOut

/-- With the certified ranks, `b0 = 1`, `b1 = 2` (the size of the balanced basis), `b2 = 0`,
and `b0 - b1 + b2 = V - E + F = -1`. -/
theorem twoHole_betti :
    betti 6 0 d0FreeVertices.length = 1 ∧
      betti 9 d0FreeVertices.length d1Preimages.length = harmonicBasis.length ∧
      harmonicBasis.length = 2 ∧ betti 2 d1Preimages.length 0 = 0 ∧
      ((betti 6 0 d0FreeVertices.length : Int) -
          betti 9 d0FreeVertices.length d1Preimages.length +
          betti 2 d1Preimages.length 0 = 6 - 9 + 2) := by
  decide

/-- With `p 0 = 0`, every split of `2 f` has the stated potential, balanced part and face
weights. -/
theorem twoHole_split_unique (p h q : Nat → Int) (hb : Balanced 6 9 2 twoHoleD0 twoHoleD1 h)
    (hs : Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad p h q) (hp0 : p 0 = 0) :
    (∀ v, v < 6 → p v = twoHoleP v) ∧ (∀ e, e < 9 → h e = twoHoleH e) ∧
      (∀ c, c < 2 → q c = twoHoleQ c) := by
  have hu := split_unique 6 9 2 twoHoleD0 twoHoleD1 twoHole_rims_close _ p h q twoHoleP twoHoleH
    twoHoleQ hb twoHole_balanced hs twoHole_rebuilds
  refine ⟨fun v hv => ?_, fun e he => (hu e he).2.1, fun c hc => ?_⟩
  · have hk := twoHole_d0_kernel (fun v => p v - twoHoleP v) (fun e he => by
      rw [applyD0_sub]; have := (hu e he).1; omega) v hv
    have hP0 : twoHoleP 0 = 0 := by decide
    have hk' : p v - twoHoleP v = p 0 - twoHoleP 0 := hk
    omega
  · have q0 := (hu 0 (by decide)).2.2
    have q3 := (hu 3 (by decide)).2.2
    simp [applyD1T, sumTo, twoHoleD1, tbl, twoHoleQ, vec] at q0 q3
    match c, hc with
    | 0, _ => simp [twoHoleQ, vec]; omega
    | 1, _ => simp [twoHoleQ, vec]; omega

/-- Without the balance hypothesis the load itself is a split with `p = q = 0`. -/
theorem twoHole_unbalanced_split :
    Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad (fun _ => 0) twoHoleLoad (fun _ => 0) ∧
      twoHoleLoad 0 ≠ twoHoleH 0 := by
  decide

/-- Without `p 0 = 0`, the shifted potential `p + 1` gives the same split. -/
theorem twoHole_shifted_split :
    Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad (vec [1, 7, 5, 2, 10, 9]) twoHoleH twoHoleQ ∧
      vec [1, 7, 5, 2, 10, 9] 0 ≠ twoHoleP 0 := by
  decide

end WitnessedDifference.DiscreteHodgeSplit
