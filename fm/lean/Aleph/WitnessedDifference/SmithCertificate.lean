import WitnessedDifference.WdpBatch2

/-!
# Smith certificates over `Int`: cokernel criterion, torsion witnesses, Bockstein

Sources (read-only references; statements reconstructed, no proof copied):
- TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/rust/src/linear_algebra/smith_form.rs` (checked `U A V = D`, unimodular `U`, `V`,
  divisibility chain), `code/python/src/linear_algebra/smith_form.py` (the same runtime
  checks; unimodularity by determinant), `code/rust/src/homology/rank_certificate.rs` and
  `code/rust/quality/category_homology/proofs/RankCertificate.lean` (`M = U V`, `L U = I_r`,
  `V R = I_r`; the Lean file uses Mathlib `Matrix.rank`),
  `code/rust/src/holonomy/gauge_fixing.rs` (`flat_cyclic_gauge_classes`).
- PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_homology/src/integral_chain_complex.rs` (integral homology by Smith form,
  the mod-2 Bockstein), `code/rust/core_homology/src/smith_normal_form.rs`,
  `code/rust/core_homology/src/exact_betti.rs`, `code/rust/core_homology/src/f2_cohomology.rs`,
  `code/rust/tests/core_homology/f2_cohomology_tests.rs` (the cell complexes
  `projective_plane_cell`, `klein_bottle_cell`, `torus_cell`, the degree-3 face, the Bockstein
  matrices), `code/rust/core_holonomy/src/gauge_fixing.rs` and
  `code/rust/tests/core_holonomy/gauge_fixing_tests.rs` (flat `Z/n` class counts).
- Omega: the 10 × 15 table `rp2Delta1Table` and the 15 × 6 table `rp2Delta0Table` of
  `WitnessedDifference.WdpBatch2` (6-vertex projective plane), and `matEntry`.

Layer: formal distinction and structural obstruction. A supplied certificate is checked by
integer identities; the theorems state what an accepted certificate implies. It is not an
elimination algorithm (no Smith form is computed here), not a performed witnessing and not
an operational specification.

Content.
Part A: finite sums `sumTo` and integer matrices as functions `Nat → Nat → Int` read below
stated dimensions (`mul`, `mv`, `idm`, `tr`), with associativity `mv_mul`, `mul_assoc`.
Part B: `not_in_image_mod_of_witness` (a row `u` with `u A ≡ 0 (mod d)` and `u . z ≢ 0
(mod d)` shows `z` is not congruent mod `d` to any integer combination of the columns of `A`;
`d = 0` is the free witness), `not_in_image_of_witness` (exact form), and
`odd_weight_not_coboundary_mod2` (on a face-edge coboundary with even column sums an odd-weight
2-cochain is not a mod-2 coboundary; this generalises `WdpBatch2.rp2_column_sum_even` and
`WdpBatch2.rp2_single_triangle_not_integer_coboundary`).
Part C: `SnfCert` (`U A V = D`, `L U = I_m`, `V R = I_n`; unimodularity by supplied integer
inverses, not by determinant), `Diag`, `Chain` (nonnegative diagonal with `d_i ∣ d_(i+1)`),
`dval`. `image_iff_diag_image` (`z ∈ im A` iff `U z ∈ im D`), `diag_image_iff`,
`image_iff_divisibility` (`z ∈ im A` iff `d_i ∣ (U z)_i` for every row), `row_annihilates`
(row `i` of `U` satisfies `u_i A ≡ 0 (mod d_i)`, using only `U A V = D`, `V R = I` and
diagonality), `cert_witness_not_in_image`, `cert_transpose`, `cert_diag_transpose`.
Part D: `rank_split_identity` (`M = U V`, `L U = a I_r`, `V R = b I_r` give `L M R = a b I_r`).
Part E: `bock` and `bockstein_representative_shift` (if `δ1 δ0 = 0` and
`c' = c + δ0 g + 2 h`, then `δ1 c' / 2 = δ1 c / 2 + δ1 h`).
Part F, decided instances: certificates and `H₁` for the projective plane cell (`Z/2`), the
Klein bottle cell (`Z ⊕ Z/2`), the torus cell (`Z²`), the degree-3 face (`Z/3`, invisible
mod 2: `moore3_invisible_mod2`); the 10 × 15 certificate of `rp2Delta1Table` with diagonal
`1⁹, 2` (`rp2_snf_cert`, `rp2_invariant_factors`, `rp2_inverses_two_sided`), the cokernel
criterion `rp2_h2_criterion` and `rp2_h2_two_classes` (the cokernel of `δ¹` has exactly the
two classes `0` and `[e₀]`), the transposed certificate `rp2_d2_cert` and the `H₁` torsion
witness `rp2_h1_torsion_witness`; Bockstein: `rp2_bockstein_nonzero` (simplicial),
`cell_bockstein_values` (cells), `moore4_bockstein_zero` (the `Z/4` countermodel);
`flat_class_counts` (flat `Z/n` classes on one-vertex cells); `rank_cert_instance`.

Admissions: `S0_lean_core_host`; the chosen carrier (integer tables as functions of
`(row, column)` read below stated dimensions, finite tables as `List (List Int)` read by
`matEntry`); `DecidableEq` on `Int` and `Nat`; the readout of a mod-2 class by an integral
0/1 lift; that the cell tables are the cellular boundaries of the named complexes (by
construction of the data, as in the PFP fixtures; `d₁ = 0` on the one-vertex cells is part of
the fixture); that `rp2Delta1Table` and `rp2Delta0Table` are the coboundaries of the 6-vertex
projective plane (by construction of the `WdpBatch2` data).

Restated: (1) the TFQM/PFP Smith checks certify unimodularity by determinant `±1`; here it is
carried by supplied inverses on the side each theorem uses: `L U = I_m` and `V R = I_n`
(two-sided inverses are decided for the projective plane only). (2) "rank M = r" is not
stated: core Lean has no matrix rank, and the uniqueness of `r` (that `I_r` cannot factor
through fewer dimensions) is not derived; only the split identity is carried, and rational
certificates enter with cleared denominators, so they cover rational data only. (3) That the
diagonal of `D` is THE list of invariant factors needs uniqueness of the Smith form
(determinantal divisors) and is not derived; `Chain` is decided per instance, and the cokernel
criterion does not depend on it. (4) For the simplicial projective plane the full group
statement is carried for `H² = coker δ¹ = Z/2`; for `H₁` only the torsion witness (a cycle that
is not a boundary while twice it is) is carried, not `H₁ ≅ Z/2` (that needs the cycle
subgroup). (5) The PFP module text says the Bockstein "detects the 2-torsion"; it sees `Z/2`
summands only: `moore4_bockstein_zero` has `H₁ = Z/4` and Bockstein `0`. (6) The Bockstein
"matrix `[[1]]`" on the simplicial projective plane is carried as: a mod-2 cocycle that is not
a coboundary has a Bockstein that is not a coboundary; that `H¹` and `H²` with `F₂`
coefficients are 1-dimensional is not derived here. (7) Flat `Z/n` class counts are decided
only on one-vertex cells, where the gauge action is trivial; the general count
`n^(z - r) Π gcd(d_i, n)` and the comparison with gauge orbits on complexes with several
vertices are a finite Python computation (`scripts/check_snf_certificates.py`).

Left out: the general count formula and the coefficient-change identity (UCT)
`dim H^k(F₂) = rank H_k + t_k + t_(k-1)` (Python only); the determinantal-divisor oracle
(Python only); the converse of the even-weight lemma (an even-weight 2-cochain on a closed
surface is a coboundary, which needs `H²(F₂) = F₂`); the observer-soundness rank check
(Python only). The Euler identity `Σ (-1)^k n_k = Σ (-1)^k b_k` follows from rank-nullity
alone, so agreement of the two sides is bookkeeping and not evidence for any Betti number; no
Euler statement is offered here as a check.

No minimum or bound is claimed.
-/

namespace WitnessedDifference.SmithCertificate

/-! ### Part A: finite sums and integer matrices -/

/-- `sumTo n f = f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Int.mul_add]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; rfl

theorem sumTo_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumTo m (fun i => sumTo n (fun j => F i j)) =
      sumTo n (fun j => sumTo m (fun i => F i j)) := by
  induction m with
  | zero => simp only [sumTo]; exact (sumTo_zero n).symm
  | succ m ih =>
    simp only [sumTo]
    rw [ih, sumTo_add]

/-- A sum whose terms vanish off one index `i` equals the term at `i` (or `0` when `i`
is out of range). -/
theorem sumTo_single (n i : Nat) (f : Nat → Int) (h : ∀ j, j < n → j ≠ i → f j = 0) :
    sumTo n f = if i < n then f i else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun j hj hne => h j (Nat.lt_succ_of_lt hj) hne)]
    by_cases hin : i < n
    · have hni : n ≠ i := by omega
      rw [h n (Nat.lt_succ_self n) hni, if_pos hin, if_pos (Nat.lt_succ_of_lt hin)]
      omega
    · rw [if_neg hin]
      by_cases heq : i = n
      · subst heq; rw [if_pos (Nat.lt_succ_self i)]; omega
      · have hni : n ≠ i := fun e => heq e.symm
        have hout : ¬ i < n + 1 := by omega
        rw [h n (Nat.lt_succ_self n) hni, if_neg hout]
        omega

theorem sumTo_dvd (d : Int) (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumTo n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-- Product of integer matrices with inner dimension `k`; matrices are functions of
(row, column) and only entries below the stated dimensions are read. -/
def mul (k : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => sumTo k (fun l => A i l * B l j)

/-- Matrix times column vector, inner dimension `k`. -/
def mv (k : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Nat → Int :=
  fun i => sumTo k (fun j => A i j * x j)

/-- The identity matrix. -/
def idm : Nat → Nat → Int := fun i j => if i = j then 1 else 0

/-- Transpose. -/
def tr (A : Nat → Nat → Int) : Nat → Nat → Int := fun i j => A j i

theorem mv_mul (k l : Nat) (A B : Nat → Nat → Int) (x : Nat → Int) (i : Nat) :
    mv k (mul l A B) x i = mv l A (mv k B x) i := by
  unfold mv mul
  have h1 : sumTo k (fun j => sumTo l (fun t => A i t * B t j) * x j) =
      sumTo k (fun j => sumTo l (fun t => A i t * (B t j * x j))) := by
    apply sumTo_congr; intro j _
    rw [Int.mul_comm, ← sumTo_mul_left]
    apply sumTo_congr; intro t _
    rw [Int.mul_comm (x j), Int.mul_assoc]
  rw [h1, sumTo_swap]
  apply sumTo_congr; intro t _
  exact sumTo_mul_left (A i t) k (fun j => B t j * x j)

theorem mul_assoc (k l : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    mul k (mul l A B) C i j = mul l A (mul k B C) i j :=
  mv_mul k l A B (fun t => C t j) i

theorem mv_congr (k : Nat) (A : Nat → Nat → Int) (x y : Nat → Int)
    (h : ∀ j, j < k → x j = y j) (i : Nat) : mv k A x i = mv k A y i := by
  unfold mv
  apply sumTo_congr; intro j hj; rw [h j hj]

theorem mv_congr_mat (k : Nat) (A B : Nat → Nat → Int) (x : Nat → Int) (i : Nat)
    (h : ∀ j, j < k → A i j = B i j) : mv k A x i = mv k B x i := by
  unfold mv
  apply sumTo_congr; intro j hj; rw [h j hj]

theorem mv_idm (k : Nat) (x : Nat → Int) (i : Nat) (hi : i < k) : mv k idm x i = x i := by
  unfold mv
  rw [sumTo_single k i _ (fun j _ hne => by simp [idm, Ne.symm hne]), if_pos hi]
  simp [idm]

theorem mv_add (k : Nat) (A : Nat → Nat → Int) (x y : Nat → Int) (i : Nat) :
    mv k A (fun j => x j + y j) i = mv k A x i + mv k A y i := by
  unfold mv
  rw [← sumTo_add]
  apply sumTo_congr; intro j _; rw [Int.mul_add]

theorem mv_smul (k : Nat) (A : Nat → Nat → Int) (c : Int) (x : Nat → Int) (i : Nat) :
    mv k A (fun j => c * x j) i = c * mv k A x i := by
  unfold mv
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro j _
  rw [← Int.mul_assoc, Int.mul_comm (A i j) c, Int.mul_assoc]

/-! ### Part B: the cocycle witness for non-membership in an integer image -/

/-- `z` (of length `m`) is in the integer image of the `m × n` table `A`. -/
def InImage (m n : Nat) (A : Nat → Nat → Int) (z : Nat → Int) : Prop :=
  ∃ x : Nat → Int, ∀ i, i < m → mv n A x i = z i

/-- `z` is congruent modulo `d` to an element of the integer image of `A`. -/
def InImageMod (m n : Nat) (A : Nat → Nat → Int) (d : Int) (z : Nat → Int) : Prop :=
  ∃ x h : Nat → Int, ∀ i, i < m → z i = mv n A x i + d * h i

/-- Cocycle witness modulo `d`. If the row vector `u` satisfies `u A = 0 (mod d)` on all
`n` columns and `u . z` is not divisible by `d`, then `z` is not congruent modulo `d` to
any integer combination of the columns of `A`. With `d = 0` this is the free witness
(`u A = 0`, `u . z ≠ 0`). -/
theorem not_in_image_mod_of_witness (m n : Nat) (A : Nat → Nat → Int) (u z : Nat → Int)
    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j))
    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImageMod m n A d z := by
  intro ⟨x, h, hx⟩
  apply hsep
  have e1 : sumTo m (fun i => u i * z i) =
      sumTo m (fun i => sumTo n (fun j => u i * A i j * x j)) + d * sumTo m (fun i => u i * h i) := by
    rw [← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr; intro i hi
    rw [hx i hi]; unfold mv
    rw [Int.mul_add, ← sumTo_mul_left]
    have : sumTo n (fun j => u i * (A i j * x j)) = sumTo n (fun j => u i * A i j * x j) := by
      apply sumTo_congr; intro j _; rw [Int.mul_assoc]
    rw [this, ← Int.mul_assoc, Int.mul_comm (u i) d, Int.mul_assoc]
  rw [e1, sumTo_swap]
  apply Int.dvd_add
  · apply sumTo_dvd; intro j hj
    have : sumTo m (fun i => u i * A i j * x j) = sumTo m (fun i => u i * A i j) * x j := by
      rw [Int.mul_comm, ← sumTo_mul_left]
      apply sumTo_congr; intro i _; rw [Int.mul_comm]
    rw [this]
    exact Int.dvd_trans (hann j hj) (Int.dvd_mul_right _ _)
  · exact Int.dvd_mul_right _ _

/-- The exact (not modular) form of the cocycle witness. -/
theorem not_in_image_of_witness (m n : Nat) (A : Nat → Nat → Int) (u z : Nat → Int)
    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j))
    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImage m n A z := by
  intro ⟨x, hx⟩
  exact not_in_image_mod_of_witness m n A u z d hann hsep
    ⟨x, fun _ => 0, fun i hi => by simp only [hx i hi, Int.mul_zero, Int.add_zero]⟩

/-- Even-weight obstruction on a closed surface. If every column of the coboundary
table `δ` (faces × edges) has an even sum, a 2-cochain `w` of odd total weight is not
congruent modulo 2 to `δ s` for any integer 1-cochain `s`. -/
theorem odd_weight_not_coboundary_mod2 (F E : Nat) (δ : Nat → Nat → Int) (w : Nat → Int)
    (hcol : ∀ e, e < E → 2 ∣ sumTo F (fun f => δ f e))
    (hodd : ¬ 2 ∣ sumTo F w) : ¬ InImageMod F E δ 2 w := by
  apply not_in_image_mod_of_witness F E δ (fun _ => 1) w 2
  · intro e he
    have : sumTo F (fun f => 1 * δ f e) = sumTo F (fun f => δ f e) := by
      apply sumTo_congr; intro f _; rw [Int.one_mul]
    rw [this]; exact hcol e he
  · have : sumTo F (fun f => 1 * w f) = sumTo F w := by
      apply sumTo_congr; intro f _; rw [Int.one_mul]
    rw [this]; exact hodd

/-! ### Part C: Smith certificates -/

/-- A Smith certificate for the `m × n` integer table `A`: `U A V = D` on all `m × n`
entries, `L U = I_m` and `V R = I_n`. Unimodularity of `U` and `V` is carried by the
supplied integer inverses `L` and `R`, not by a determinant. -/
structure SnfCert (m n : Nat) (A U L V R D : Nat → Nat → Int) : Prop where
  prod : ∀ i, i < m → ∀ j, j < n → mul n (mul m U A) V i j = D i j
  left : ∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j
  right : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j

/-- `D` is diagonal on its `m × n` block. -/
def Diag (m n : Nat) (D : Nat → Nat → Int) : Prop :=
  ∀ i, i < m → ∀ j, j < n → i ≠ j → D i j = 0

/-- The diagonal value of row `i`: `D i i` inside the block, `0` for a row past the
last column. -/
def dval (n : Nat) (D : Nat → Nat → Int) (i : Nat) : Int := if i < n then D i i else 0

/-- `D` has nonnegative diagonal entries with `d_i ∣ d_(i+1)` along the diagonal. -/
def Chain (m n : Nat) (D : Nat → Nat → Int) : Prop :=
  ∀ i, i < m → i < n → 0 ≤ D i i ∧ (i + 1 < m → i + 1 < n → D i i ∣ D (i + 1) (i + 1))

/-- A certificate reduces membership in the integer image of `A` to the diagonal
system: `z ∈ im A` iff `U z ∈ im D`. The forward direction uses `V R = I`, the reverse
direction `L U = I`. -/
theorem image_iff_diag_image (m n : Nat) (A U L V R D : Nat → Nat → Int)
    (c : SnfCert m n A U L V R D) (z : Nat → Int) :
    InImage m n A z ↔ InImage m n D (mv m U z) := by
  constructor
  · intro ⟨x, hx⟩
    refine ⟨mv n R x, fun i hi => ?_⟩
    have hVR : ∀ j, j < n → mv n V (mv n R x) j = x j := by
      intro j hj
      rw [← mv_mul, mv_congr_mat n (mul n V R) idm x j (fun t ht => c.right j hj t ht),
        mv_idm n x j hj]
    calc mv n D (mv n R x) i
        = mv n (mul n (mul m U A) V) (mv n R x) i :=
          (mv_congr_mat n _ _ _ i (fun j hj => c.prod i hi j hj)).symm
      _ = mv n (mul m U A) (mv n V (mv n R x)) i := mv_mul n n _ V _ i
      _ = mv n (mul m U A) x i := mv_congr n _ _ _ hVR i
      _ = mv m U (mv n A x) i := mv_mul n m U A x i
      _ = mv m U z i := mv_congr m U _ _ hx i
  · intro ⟨y, hy⟩
    refine ⟨mv n V y, fun i hi => ?_⟩
    have hD : ∀ j, j < m → mv m U z j = mv m U (mv n A (mv n V y)) j := by
      intro j hj
      rw [← hy j hj, mv_congr_mat n D (mul n (mul m U A) V) y j
        (fun t ht => (c.prod j hj t ht).symm), mv_mul, mv_mul]
    calc mv n A (mv n V y) i
        = mv m idm (mv n A (mv n V y)) i := (mv_idm m _ i hi).symm
      _ = mv m (mul m L U) (mv n A (mv n V y)) i :=
          mv_congr_mat m _ _ _ i (fun j hj => (c.left i hi j hj).symm)
      _ = mv m L (mv m U (mv n A (mv n V y))) i := mv_mul m m L U _ i
      _ = mv m L (mv m U z) i := mv_congr m L _ _ (fun j hj => (hD j hj).symm) i
      _ = mv m (mul m L U) z i := (mv_mul m m L U z i).symm
      _ = mv m idm z i := mv_congr_mat m _ _ _ i (fun j hj => c.left i hi j hj)
      _ = z i := mv_idm m z i hi

theorem mv_diag (m n : Nat) (D : Nat → Nat → Int) (hd : Diag m n D) (y : Nat → Int)
    (i : Nat) (hi : i < m) : mv n D y i = if i < n then D i i * y i else 0 := by
  unfold mv
  exact sumTo_single n i _ (fun j hj hne => by rw [hd i hi j hj (Ne.symm hne)]; omega)

/-- Solvability of a diagonal system: `c ∈ im D` iff `D i i ∣ c i` on the rows that
meet the diagonal and `c i = 0` on the rows past the last column. -/
theorem diag_image_iff (m n : Nat) (D : Nat → Nat → Int) (hd : Diag m n D) (c : Nat → Int) :
    InImage m n D c ↔ ∀ i, i < m → dval n D i ∣ c i := by
  constructor
  · intro ⟨y, hy⟩ i hi
    have h := hy i hi
    rw [mv_diag m n D hd y i hi] at h
    unfold dval
    by_cases hin : i < n
    · rw [if_pos hin] at h ⊢; exact ⟨y i, h.symm⟩
    · rw [if_neg hin] at h ⊢; rw [← h]; exact Int.dvd_zero 0
  · intro h
    refine ⟨fun j => c j / D j j, fun i hi => ?_⟩
    rw [mv_diag m n D hd _ i hi]
    have hdv := h i hi
    unfold dval at hdv
    by_cases hin : i < n
    · rw [if_pos hin] at hdv ⊢; exact Int.mul_ediv_cancel' hdv
    · rw [if_neg hin] at hdv ⊢; exact (Int.zero_dvd.mp hdv).symm

/-- The cokernel criterion read off a certificate: `z ∈ im A` iff `d_i ∣ (U z)_i` for
every row `i` (with `d_i = 0` on rows past the last column). -/
theorem image_iff_divisibility (m n : Nat) (A U L V R D : Nat → Nat → Int)
    (c : SnfCert m n A U L V R D) (hd : Diag m n D) (z : Nat → Int) :
    InImage m n A z ↔ ∀ i, i < m → dval n D i ∣ mv m U z i := by
  rw [image_iff_diag_image m n A U L V R D c z]
  exact diag_image_iff m n D hd _

/-- Row `i` of `U` is a cocycle witness: `u_i A = 0 (mod d_i)` on every column. Only
`U A V = D`, `V R = I` and diagonality are used. -/
theorem row_annihilates (m n : Nat) (A U V R D : Nat → Nat → Int)
    (hprod : ∀ i, i < m → ∀ j, j < n → mul n (mul m U A) V i j = D i j)
    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j)
    (hd : Diag m n D) (i : Nat) (hi : i < m) (j : Nat) (hj : j < n) :
    dval n D i ∣ sumTo m (fun k => U i k * A k j) := by
  have e : sumTo m (fun k => U i k * A k j) = mul n D R i j := by
    calc sumTo m (fun k => U i k * A k j)
        = mul m U A i j := rfl
      _ = mv n (mul m U A) (fun t => idm t j) i := by
          unfold mv
          rw [sumTo_single n j _ (fun t _ hne => by simp [idm, hne]), if_pos hj]
          simp [idm]
      _ = mv n (mul m U A) (fun t => mul n V R t j) i :=
          mv_congr n _ _ _ (fun t ht => (hright t ht j hj).symm) i
      _ = mul n (mul n (mul m U A) V) R i j := (mul_assoc n n _ V R i j).symm
      _ = mul n D R i j := by
          show sumTo n (fun t => mul n (mul m U A) V i t * R t j) = sumTo n (fun t => D i t * R t j)
          apply sumTo_congr; intro t ht
          rw [hprod i hi t ht]
  rw [e]
  unfold mul dval
  rw [sumTo_single n i _ (fun t ht hne => by rw [hd i hi t ht (Ne.symm hne)]; omega)]
  by_cases hin : i < n
  · rw [if_pos hin, if_pos hin]; exact Int.dvd_mul_right _ _
  · rw [if_neg hin, if_neg hin]; exact Int.dvd_zero 0

/-- Torsion (or free) witness from a certificate: if `(U z)_i` is not divisible by
`d_i`, then `z` is not in the integer image of `A`, and row `i` of `U` is the
separating cocycle. -/
theorem cert_witness_not_in_image (m n : Nat) (A U V R D : Nat → Nat → Int)
    (hprod : ∀ i, i < m → ∀ j, j < n → mul n (mul m U A) V i j = D i j)
    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j)
    (hd : Diag m n D) (z : Nat → Int) (i : Nat) (hi : i < m)
    (hsep : ¬ dval n D i ∣ mv m U z i) : ¬ InImage m n A z :=
  not_in_image_of_witness m n A (fun k => U i k) z (dval n D i)
    (fun j hj => row_annihilates m n A U V R D hprod hright hd i hi j hj) hsep

theorem mul_tr (k : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    mul k (tr B) (tr A) i j = mul k A B j i := by
  unfold mul tr
  apply sumTo_congr; intro l _; rw [Int.mul_comm]

/-- Transposing a certificate: from `U A V = D`, `L U = I`, `V R = I` one gets
`Vᵀ Aᵀ Uᵀ = Dᵀ`, `Rᵀ Vᵀ = I`, `Uᵀ Lᵀ = I`, a certificate for `Aᵀ`. -/
theorem cert_transpose (m n : Nat) (A U L V R D : Nat → Nat → Int)
    (c : SnfCert m n A U L V R D) : SnfCert n m (tr A) (tr V) (tr R) (tr U) (tr L) (tr D) where
  prod := by
    intro i hi j hj
    have e1 : mul m (mul n (tr V) (tr A)) (tr U) i j = mul m (tr (mul n A V)) (tr U) i j := by
      unfold mul; apply sumTo_congr; intro t _
      rw [show sumTo n (fun l => tr V i l * tr A l t) = mul n (tr V) (tr A) i t from rfl, mul_tr]
      rfl
    rw [e1, mul_tr, ← mul_assoc]
    exact c.prod j hj i hi
  left := by
    intro i hi j hj
    rw [mul_tr]
    rw [c.right j hj i hi]; unfold idm
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  right := by
    intro i hi j hj
    rw [mul_tr]
    rw [c.left j hj i hi]; unfold idm
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

theorem cert_diag_transpose (m n : Nat) (D : Nat → Nat → Int) (hd : Diag m n D) :
    Diag n m (tr D) := fun i hi j hj hne => hd j hj i hi (Ne.symm hne)

/-! ### Part D: rank certificates with cleared denominators -/

/-- Split identities of a rank certificate. If `M = U V` (`U` is `m × r`, `V` is
`r × n`), `L U = a I_r` and `V R = b I_r`, then `L M R = a b I_r`. With `a = b = 1` this
is the integer statement; a rational certificate enters with its denominators cleared
(`a`, `b` the cleared scales), so it covers rational data only. The scales are not required
to be nonzero: the degenerate case `a = 0` or `b = 0` (for instance `L = 0`, `a = 0`) is
admitted and certifies nothing; the identity carries rank information only when `a ≠ 0` and
`b ≠ 0`, as in `rank_cert_instance` (`a = 6`, `b = 1`). -/
theorem rank_split_identity (m n r : Nat) (M U V L R : Nat → Nat → Int) (a b : Int)
    (hM : ∀ i, i < m → ∀ j, j < n → M i j = mul r U V i j)
    (hL : ∀ i, i < r → ∀ j, j < r → mul m L U i j = a * idm i j)
    (hR : ∀ i, i < r → ∀ j, j < r → mul n V R i j = b * idm i j) :
    ∀ i, i < r → ∀ j, j < r → mul n (mul m L M) R i j = a * b * idm i j := by
  have step : ∀ i, i < r → ∀ j, j < n → mul m L M i j = a * V i j := by
    intro i hi j hj
    calc mul m L M i j
        = mul m L (mul r U V) i j := by
          show sumTo m (fun k => L i k * M k j) = sumTo m (fun k => L i k * mul r U V k j)
          apply sumTo_congr; intro k hk; rw [hM k hk j hj]
      _ = mul r (mul m L U) V i j := (mul_assoc r m L U V i j).symm
      _ = sumTo r (fun t => a * idm i t * V t j) := by
          show sumTo r (fun t => mul m L U i t * V t j) = _
          apply sumTo_congr; intro t ht; rw [hL i hi t ht]
      _ = a * V i j := by
          rw [sumTo_single r i _ (fun t _ hne => by simp [idm, Ne.symm hne]), if_pos hi]
          simp [idm]
  intro i hi j hj
  calc mul n (mul m L M) R i j
      = sumTo n (fun s => a * (V i s * R s j)) := by
        show sumTo n (fun s => mul m L M i s * R s j) = _
        apply sumTo_congr; intro s hs; rw [step i hi s hs, Int.mul_assoc]
    _ = a * mul n V R i j := sumTo_mul_left a n _
    _ = a * b * idm i j := by rw [hR i hi j hj, Int.mul_assoc]

/-! ### Part E: the mod-2 Bockstein on integral lifts -/

/-- The mod-2 Bockstein value of an integral lift `c` on the cell `f` of the next
degree: apply the integral coboundary `δ`, halve, reduce mod 2. -/
def bock (E : Nat) (δ : Nat → Nat → Int) (c : Nat → Int) (f : Nat) : Int :=
  (mv E δ c f / 2) % 2

/-- Changing the representative. If `δ1 δ0 = 0` and `c' = c + δ0 g + 2 h`, then the
halved coboundaries differ by exactly `δ1 h`: `δ1 c' / 2 = δ1 c / 2 + δ1 h`. So the
Bockstein values of the two lifts differ by an integral coboundary and define the same
mod-2 class. -/
theorem bockstein_representative_shift (V E F : Nat) (δ0 δ1 : Nat → Nat → Int)
    (hcx : ∀ f, f < F → ∀ v, v < V → mul E δ1 δ0 f v = 0)
    (c c' g h : Nat → Int) (hc : ∀ e, e < E → c' e = c e + mv V δ0 g e + 2 * h e)
    (f : Nat) (hf : f < F) :
    mv E δ1 c' f / 2 = mv E δ1 c f / 2 + mv E δ1 h f := by
  have e0 : mv E δ1 (mv V δ0 g) f = 0 := by
    rw [← mv_mul]
    unfold mv
    rw [sumTo_congr V _ (fun _ => 0) (fun v hv => by rw [hcx f hf v hv, Int.zero_mul])]
    exact sumTo_zero V
  have e1 : mv E δ1 c' f = mv E δ1 c f + 2 * mv E δ1 h f := by
    rw [mv_congr E δ1 c' (fun e => (c e + mv V δ0 g e) + 2 * h e) hc f, mv_add,
      mv_add, mv_smul, e0, Int.add_zero]
  rw [e1, Int.add_mul_ediv_left _ _ (by decide : (2 : Int) ≠ 0)]

/-! ### Part F: decided instances -/

open WitnessedDifference.WdpBatch2 (matEntry rp2Delta0Table rp2Delta1Table)

instance (m n : Nat) (A U L V R D : Nat → Nat → Int) : Decidable (SnfCert m n A U L V R D) :=
  decidable_of_iff
    ((∀ i, i < m → ∀ j, j < n → mul n (mul m U A) V i j = D i j) ∧
      (∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j) ∧
      (∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun c => ⟨c.prod, c.left, c.right⟩⟩

instance (m n : Nat) (D : Nat → Nat → Int) : Decidable (Diag m n D) := by
  unfold Diag; infer_instance

instance (m n : Nat) (D : Nat → Nat → Int) : Decidable (Chain m n D) := by
  unfold Chain; infer_instance

/-- Integer table from rows. -/
abbrev tbl (t : List (List Int)) : Nat → Nat → Int := matEntry t

def I1 : List (List Int) := [[1]]
def swap2 : List (List Int) := [[0, 1], [1, 0]]
def I2 : List (List Int) := [[1, 0], [0, 1]]

/-- Projective plane, one cell in each degree: `d1 = 0`, `d2 = (2)`. -/
def rp2CellD2 : List (List Int) := [[2]]
/-- Klein bottle, cells `(1, 2, 1)`: `d1 = 0`, `d2 = (0, 2)ᵀ` (edges `a`, `b`). -/
def kleinCellD2 : List (List Int) := [[0], [2]]
def kleinCellSnf : List (List Int) := [[2], [0]]
/-- Torus, cells `(1, 2, 1)`: `d1 = 0`, `d2 = 0`. -/
def torusCellD2 : List (List Int) := [[0], [0]]
/-- A face attached by degree 3 to one loop: `d2 = (3)`. -/
def moore3D2 : List (List Int) := [[3]]
/-- A face attached by degree 4 to one loop: `d2 = (4)`. -/
def moore4D2 : List (List Int) := [[4]]

theorem rp2_cell_cert : SnfCert 1 1 (tbl rp2CellD2) (tbl I1) (tbl I1) (tbl I1) (tbl I1) (tbl rp2CellD2) ∧
    Diag 1 1 (tbl rp2CellD2) ∧ Chain 1 1 (tbl rp2CellD2) := by decide

theorem klein_cell_cert :
    SnfCert 2 1 (tbl kleinCellD2) (tbl swap2) (tbl swap2) (tbl I1) (tbl I1) (tbl kleinCellSnf) ∧
    Diag 2 1 (tbl kleinCellSnf) ∧ Chain 2 1 (tbl kleinCellSnf) := by decide

theorem torus_cell_cert :
    SnfCert 2 1 (tbl torusCellD2) (tbl I2) (tbl I2) (tbl I1) (tbl I1) (tbl torusCellD2) ∧
    Diag 2 1 (tbl torusCellD2) ∧ Chain 2 1 (tbl torusCellD2) := by decide

theorem moore3_cert : SnfCert 1 1 (tbl moore3D2) (tbl I1) (tbl I1) (tbl I1) (tbl I1) (tbl moore3D2) ∧
    Diag 1 1 (tbl moore3D2) ∧ Chain 1 1 (tbl moore3D2) := by decide

/-- `H_1` of the projective plane cell is `Z/2`: a 1-chain `z` (every chain is a cycle,
`d1 = 0`) is a boundary iff `z 0` is even. -/
theorem rp2_cell_h1 (z : Nat → Int) : InImage 1 1 (tbl rp2CellD2) z ↔ 2 ∣ z 0 := by
  rw [image_iff_divisibility 1 1 _ _ _ _ _ _ rp2_cell_cert.1 rp2_cell_cert.2.1]
  constructor
  · intro h; have := h 0 (by decide); simpa [dval, mv, sumTo, tbl, matEntry, I1, rp2CellD2] using this
  · intro h i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [dval, mv, sumTo, tbl, matEntry, I1, rp2CellD2] using h

/-- `H_1` of the Klein bottle cell is `Z ⊕ Z/2`: `z = z_a a + z_b b` is a boundary iff
`z_a = 0` (the free row) and `z_b` is even (the torsion row). -/
theorem klein_cell_h1 (z : Nat → Int) : InImage 2 1 (tbl kleinCellD2) z ↔ z 0 = 0 ∧ 2 ∣ z 1 := by
  rw [image_iff_divisibility 2 1 _ _ _ _ _ _ klein_cell_cert.1 klein_cell_cert.2.1]
  constructor
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    simp [dval, mv, sumTo, tbl, matEntry, swap2, kleinCellSnf] at h0 h1
    exact ⟨h1, h0⟩
  · intro ⟨ha, hb⟩ i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa [dval, mv, sumTo, tbl, matEntry, swap2, kleinCellSnf] using hb
    · simp [dval, mv, sumTo, tbl, matEntry, swap2, ha]

/-- `H_1` of the torus cell is `Z²`: only the zero chain is a boundary. -/
theorem torus_cell_h1 (z : Nat → Int) : InImage 2 1 (tbl torusCellD2) z ↔ z 0 = 0 ∧ z 1 = 0 := by
  rw [image_iff_divisibility 2 1 _ _ _ _ _ _ torus_cell_cert.1 torus_cell_cert.2.1]
  constructor
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    simp [dval, mv, sumTo, tbl, matEntry, I2, torusCellD2] at h0 h1
    exact ⟨h0, h1⟩
  · intro ⟨ha, hb⟩ i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [dval, mv, sumTo, tbl, matEntry, I2, torusCellD2, ha]
    · simp [dval, mv, sumTo, tbl, matEntry, I2, hb]

/-- `H_1` of the degree-3 face is `Z/3`. -/
theorem moore3_h1 (z : Nat → Int) : InImage 1 1 (tbl moore3D2) z ↔ 3 ∣ z 0 := by
  rw [image_iff_divisibility 1 1 _ _ _ _ _ _ moore3_cert.1 moore3_cert.2.1]
  constructor
  · intro h; have := h 0 (by decide); simpa [dval, mv, sumTo, tbl, matEntry, I1, moore3D2] using this
  · intro h i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [dval, mv, sumTo, tbl, matEntry, I1, moore3D2] using h

/-- The `Z/3` torsion is invisible over `F₂`: modulo 2 every 2-cochain of the degree-3
face is a coboundary (`H²(F₂) = 0`), and every mod-2 1-cocycle (`δ¹ c` even, where `δ¹`
is the transpose of the table) is even (`H¹(F₂) = 0`). The face complex has the `F₂` cohomology of a disk. -/
theorem moore3_invisible_mod2 :
    (∀ w : Nat → Int, InImageMod 1 1 (tbl moore3D2) 2 w) ∧
    (∀ c : Int, 2 ∣ mv 1 (tr (tbl moore3D2)) (fun _ => c) 0 → 2 ∣ c) := by
  refine ⟨fun w => ⟨fun _ => w 0, fun _ => - w 0, fun i hi => ?_⟩, fun c h => ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; simp [mv, sumTo, tbl, matEntry, moore3D2]; omega
  · simp [mv, sumTo, tr, tbl, matEntry, moore3D2] at h; omega

/-- Torsion witnesses on the cell complexes. -/
theorem cell_torsion_witnesses :
    ¬ InImage 1 1 (tbl rp2CellD2) (fun _ => 1) ∧ InImage 1 1 (tbl rp2CellD2) (fun _ => 2) ∧
    ¬ InImage 2 1 (tbl kleinCellD2) (fun i => if i = 1 then 1 else 0) ∧
    ¬ InImage 2 1 (tbl kleinCellD2) (fun i => if i = 0 then 1 else 0) ∧
    ¬ InImage 1 1 (tbl moore3D2) (fun _ => 1) ∧ ¬ InImage 1 1 (tbl moore3D2) (fun _ => 2) ∧
    InImage 1 1 (tbl moore3D2) (fun _ => 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rp2_cell_h1]; decide
  · rw [rp2_cell_h1]; decide
  · rw [klein_cell_h1]; decide
  · rw [klein_cell_h1]; decide
  · rw [moore3_h1]; decide
  · rw [moore3_h1]; decide
  · rw [moore3_h1]; decide

/-! #### The 6-vertex projective plane (`rp2Delta1Table` of `WdpBatch2`) -/

/-- Left transform `U` (10 × 10) of the Smith certificate of `rp2Delta1Table`. -/
def rp2U : List (List Int) :=
  [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, -1, -1, 0, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, 0, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 1, 0, 0, 0],
    [1, -1, 1, 1, 1, -1, 1, -1, 0, 0],
    [-1, 1, -1, -1, -1, 1, -1, 1, 1, 0],
    [1, -1, 1, 1, 1, -1, 1, -1, -1, 1] ]
/-- Integer inverse `L` of `rp2U` (`L U = I₁₀`). -/
def rp2L : List (List Int) :=
  [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ]
/-- Right transform `V` (15 × 15) of the Smith certificate of `rp2Delta1Table`. -/
def rp2V : List (List Int) :=
  [ [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
    [0, 1, 0, 0, 1, 0, 0, -1, -1, -1, 0, -1, 1, 0, 0],
    [0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0],
    [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, -1, -1, -1, 1, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]
/-- Integer inverse `R` of `rp2V` (`V R = I₁₅`). -/
def rp2R : List (List Int) :=
  [ [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, -1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 0, 2, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 2, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -2, 2, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]
/-- Smith form `D` (10 × 15): diagonal `1, ..., 1, 2`. -/
def rp2D : List (List Int) :=
  [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] ]

/-- The Smith certificate of the 10 × 15 coboundary `δ¹` of the 6-vertex projective
plane: `U δ¹ V = D`, `L U = I₁₀`, `V R = I₁₅`, `D` diagonal with `1⁹, 2`. -/
theorem rp2_snf_cert :
    SnfCert 10 15 (tbl rp2Delta1Table) (tbl rp2U) (tbl rp2L) (tbl rp2V) (tbl rp2R) (tbl rp2D) ∧
    Diag 10 15 (tbl rp2D) ∧ Chain 10 15 (tbl rp2D) := by decide

theorem rp2_invariant_factors :
    (∀ i, i < 9 → dval 15 (tbl rp2D) i = 1) ∧ dval 15 (tbl rp2D) 9 = 2 := by decide

/-- The two-sided form of the inverses (`U L = I`, `R V = I`), decided separately; the
theorems above use only `L U = I` and `V R = I`. -/
theorem rp2_inverses_two_sided :
    (∀ i, i < 10 → ∀ j, j < 10 → mul 10 (tbl rp2U) (tbl rp2L) i j = idm i j) ∧
    (∀ i, i < 15 → ∀ j, j < 15 → mul 15 (tbl rp2R) (tbl rp2V) i j = idm i j) := by decide

/-- `H²(RP²; Z) = Z/2` on this triangulation: an integer 2-cochain `z` is a coboundary
iff `(U z)₉` is even. -/
theorem rp2_h2_criterion (z : Nat → Int) :
    InImage 10 15 (tbl rp2Delta1Table) z ↔ 2 ∣ mv 10 (tbl rp2U) z 9 := by
  rw [image_iff_divisibility 10 15 _ _ _ _ _ _ rp2_snf_cert.1 rp2_snf_cert.2.1]
  constructor
  · intro h; have := h 9 (by decide); rwa [rp2_invariant_factors.2] at this
  · intro h i hi
    by_cases h9 : i = 9
    · subst h9; rw [rp2_invariant_factors.2]; exact h
    · rw [rp2_invariant_factors.1 i (by omega)]; exact Int.one_dvd _

/-- Single-triangle indicator `e₀`. -/
def e0 : Nat → Int := fun i => if i = 0 then 1 else 0

/-- The cokernel of `δ¹` has exactly two classes: `e₀` is not a coboundary, and every
integer 2-cochain `z` is a coboundary or differs from `e₀` by one. -/
theorem rp2_h2_two_classes :
    ¬ InImage 10 15 (tbl rp2Delta1Table) e0 ∧
    ∀ z : Nat → Int, InImage 10 15 (tbl rp2Delta1Table) z ∨
      InImage 10 15 (tbl rp2Delta1Table) (fun i => z i - e0 i) := by
  refine ⟨?_, fun z => ?_⟩
  · rw [rp2_h2_criterion]; decide
  · rw [rp2_h2_criterion, rp2_h2_criterion]
    have hlin : mv 10 (tbl rp2U) (fun i => z i - e0 i) 9 = mv 10 (tbl rp2U) z 9 - 1 := by
      have : mv 10 (tbl rp2U) (fun i => z i + (-1) * e0 i) 9 =
          mv 10 (tbl rp2U) z 9 + (-1) * mv 10 (tbl rp2U) e0 9 := by
        rw [mv_add, mv_smul]
      have he : mv 10 (tbl rp2U) e0 9 = 1 := by decide
      rw [he] at this
      rw [show (fun i => z i - e0 i) = (fun i => z i + (-1) * e0 i) from
        funext (fun i => by omega)]
      omega
    rw [hlin]; omega

/-- The certificate of the boundary `d₂ = (δ¹)ᵀ` (15 × 10), by transposition. -/
theorem rp2_d2_cert :
    SnfCert 15 10 (tr (tbl rp2Delta1Table)) (tr (tbl rp2V)) (tr (tbl rp2R)) (tr (tbl rp2U))
      (tr (tbl rp2L)) (tr (tbl rp2D)) ∧ Diag 15 10 (tr (tbl rp2D)) :=
  ⟨cert_transpose 10 15 _ _ _ _ _ _ rp2_snf_cert.1,
    cert_diag_transpose 10 15 _ rp2_snf_cert.2.1⟩

/-- Boundary of the non-face triangle `(0, 1, 3)`: `e(0,1) + e(1,3) - e(0,3)`. -/
def loop013 : Nat → Int := fun e => if e = 0 then 1 else if e = 6 then 1 else if e = 2 then -1 else 0

/-- `H₁(RP²; Z)` torsion witness: `loop013` is an integer 1-cycle (`d₁ z = 0`, with
`d₁ = (δ⁰)ᵀ`) that is not an integer boundary; column 9 of `V` pairs with it to `1`,
which is odd, while it pairs to an even number with every face boundary. Twice the
cycle is a boundary. -/
theorem rp2_h1_torsion_witness :
    (∀ v, v < 6 → sumTo 15 (fun e => matEntry rp2Delta0Table e v * loop013 e) = 0) ∧
    ¬ InImage 15 10 (tr (tbl rp2Delta1Table)) loop013 ∧
    InImage 15 10 (tr (tbl rp2Delta1Table)) (fun e => 2 * loop013 e) := by
  refine ⟨by decide, ?_, ?_⟩
  · exact cert_witness_not_in_image 15 10 _ _ _ _ _ rp2_d2_cert.1.prod rp2_d2_cert.1.right
      rp2_d2_cert.2 loop013 9 (by decide) (by decide)
  · rw [image_iff_divisibility 15 10 _ _ _ _ _ _ rp2_d2_cert.1 rp2_d2_cert.2]
    decide

/-! #### Bockstein instances -/

/-- A mod-2 1-cocycle on the projective plane (0/1 lift on the 15 edges). -/
def rp2Cocycle : Nat → Int := fun e => if e = 6 ∨ e = 7 ∨ e = 10 ∨ e = 11 ∨ e = 13 then 1 else 0

/-- Bockstein on the 6-vertex projective plane. `rp2Cocycle` is a mod-2 cocycle
(`δ¹ c` even on every face) that is not a mod-2 coboundary (the cycle `loop013` pairs
oddly with it and evenly with every column of `δ⁰`), and its Bockstein `β c` has odd
weight, so it is not a mod-2 coboundary either: `β ≠ 0` on `H¹(RP²; F₂)`. -/
theorem rp2_bockstein_nonzero :
    (∀ f, f < 10 → 2 ∣ mv 15 (tbl rp2Delta1Table) rp2Cocycle f) ∧
    ¬ InImageMod 15 6 (tbl rp2Delta0Table) 2 rp2Cocycle ∧
    ¬ InImageMod 10 15 (tbl rp2Delta1Table) 2 (bock 15 (tbl rp2Delta1Table) rp2Cocycle) := by
  refine ⟨by decide, ?_, ?_⟩
  · exact not_in_image_mod_of_witness 15 6 _ loop013 _ 2 (by decide) (by decide)
  · exact odd_weight_not_coboundary_mod2 10 15 _ _ (by decide) (by decide)

/-- `δ¹` of the cell complexes, one face each (the transpose of `d₂`). -/
theorem cell_bockstein_values :
    bock 1 (tr (tbl rp2CellD2)) (fun _ => 1) 0 = 1 ∧
    bock 2 (tr (tbl kleinCellD2)) (fun i => if i = 0 then 1 else 0) 0 = 0 ∧
    bock 2 (tr (tbl kleinCellD2)) (fun i => if i = 1 then 1 else 0) 0 = 1 ∧
    bock 2 (tr (tbl torusCellD2)) (fun i => if i = 0 then 1 else 0) 0 = 0 ∧
    bock 2 (tr (tbl torusCellD2)) (fun i => if i = 1 then 1 else 0) 0 = 0 ∧
    bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 0 := by decide

/-- The `Z/4` countermodel. `H₁` of the degree-4 face is `Z/4` (it has 2-primary
torsion: the class of `2` has order 2), the loop is a mod-2 cocycle, and its Bockstein
is `0`. The mod-2 Bockstein sees `Z/2` summands only, not all 2-torsion. -/
theorem moore4_bockstein_zero :
    (∀ z : Nat → Int, InImage 1 1 (tbl moore4D2) z ↔ 4 ∣ z 0) ∧
    ¬ InImage 1 1 (tbl moore4D2) (fun _ => 2) ∧
    2 ∣ mv 1 (tr (tbl moore4D2)) (fun _ => 1) 0 ∧
    bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 0 := by
  have hc : SnfCert 1 1 (tbl moore4D2) (tbl I1) (tbl I1) (tbl I1) (tbl I1) (tbl moore4D2) ∧
      Diag 1 1 (tbl moore4D2) := by decide
  have hz : ∀ z : Nat → Int, InImage 1 1 (tbl moore4D2) z ↔ 4 ∣ z 0 := by
    intro z
    rw [image_iff_divisibility 1 1 _ _ _ _ _ _ hc.1 hc.2]
    constructor
    · intro h; have := h 0 (by decide); simpa [dval, mv, sumTo, tbl, matEntry, I1, moore4D2] using this
    · intro h i hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa [dval, mv, sumTo, tbl, matEntry, I1, moore4D2] using h
  refine ⟨hz, ?_, by decide, by decide⟩
  rw [hz]; decide

/-! #### Flat `Z/n` classes on one-vertex cells -/

/-- All lists of length `k` with entries below `n`. -/
def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (tuples n k).flatMap (fun t => (List.range n).map (fun a => a :: t))

/-- Number of `Z/n`-valued edge assignments `φ` (one vertex, so the gauge action is
trivial) with every face boundary `Σ_e d2[e][f] φ e ≡ 0 (mod n)`. -/
def flatCount (n E F : Nat) (d2 : List (List Int)) : Nat :=
  ((tuples n E).filter (fun φ => (List.range F).all (fun f =>
    sumTo E (fun e => matEntry d2 e f * (φ.getD e 0 : Int)) % (n : Int) == 0))).length

/-- Flat class counts, matching `n^(z - r) · Π gcd(d_i, n)`: projective plane
`gcd(2, n)`, Klein bottle `n · gcd(2, n)`, torus `n²`, the degree-3 face `gcd(3, n)`,
the degree-4 face `gcd(4, n)`. -/
theorem flat_class_counts :
    flatCount 2 1 1 rp2CellD2 = 2 ∧ flatCount 3 1 1 rp2CellD2 = 1 ∧
    flatCount 4 1 1 rp2CellD2 = 2 ∧
    flatCount 2 2 1 kleinCellD2 = 4 ∧ flatCount 3 2 1 kleinCellD2 = 3 ∧
    flatCount 4 2 1 kleinCellD2 = 8 ∧
    flatCount 3 2 1 torusCellD2 = 9 ∧
    flatCount 3 1 1 moore3D2 = 3 ∧ flatCount 2 1 1 moore3D2 = 1 ∧
    flatCount 4 1 1 moore4D2 = 4 ∧ flatCount 2 1 1 moore4D2 = 2 := by decide

/-! #### A rank certificate with cleared denominators -/

/-- `M = diag(2, 3)`; over `Q` its rank certificate is `U = M`, `V = I`,
`L = diag(1/2, 1/3)`, `R = I`. Cleared: `L' = diag(3, 2) = 6 L`, so `L' U = 6 I`. -/
def rankM : List (List Int) := [[2, 0], [0, 3]]
def rankL : List (List Int) := [[3, 0], [0, 2]]

theorem rank_cert_instance :
    (∀ i, i < 2 → ∀ j, j < 2 → tbl rankM i j = mul 2 (tbl rankM) (tbl I2) i j) ∧
    (∀ i, i < 2 → ∀ j, j < 2 → mul 2 (tbl rankL) (tbl rankM) i j = 6 * idm i j) ∧
    (∀ i, i < 2 → ∀ j, j < 2 → mul 2 (tbl I2) (tbl I2) i j = 1 * idm i j) ∧
    (∀ i, i < 2 → ∀ j, j < 2 → mul 2 (mul 2 (tbl rankL) (tbl rankM)) (tbl I2) i j = 6 * 1 * idm i j) := by
  have h1 : ∀ i, i < 2 → ∀ j, j < 2 → tbl rankM i j = mul 2 (tbl rankM) (tbl I2) i j := by decide
  have h2 : ∀ i, i < 2 → ∀ j, j < 2 → mul 2 (tbl rankL) (tbl rankM) i j = 6 * idm i j := by decide
  have h3 : ∀ i, i < 2 → ∀ j, j < 2 → mul 2 (tbl I2) (tbl I2) i j = 1 * idm i j := by decide
  exact ⟨h1, h2, h3, rank_split_identity 2 2 2 _ _ _ _ _ 6 1 h1 h2 h3⟩

end WitnessedDifference.SmithCertificate
