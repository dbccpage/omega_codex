import Aleph.«1.1.0.0.161.ShadowPhaseBlindDescent»

/-!
# Diagonal retraction on a stated carrier (Milestone 4, slice 1; DER-12400)

Carrier, stated: square matrices `Fin n → Fin n → GaussInt` over the Gaussian integers
`Z[i]` of `WitnessedDifference.ClassicalCorner`, and population vectors `Fin n → GaussInt`.
No division is used. Every average is written as a sum with its count `|G|^n` kept beside it.

Maps:
* `dephase rho` reads the diagonal of `rho` (matrix to population vector).
* `incl p` is the diagonal matrix of `p` (population vector to matrix).
* `cexp rho = incl (dephase rho)` keeps the diagonal and sets every off-diagonal entry to zero.

What is proved:
1. Retraction: `dephase (incl p) = p` (`dephase_incl`), so `cexp` is idempotent (`cexp_idem`),
   fixes exactly the diagonal matrices (`cexp_eq_self_iff`), keeps each diagonal entry
   (`cexp_diag`, hence the trace) and keeps Hermitian matrices Hermitian (`cexp_hermitian`).
2. Conditional-expectation laws: `cexp` is additive (`cexp_add`), commutes with diagonal
   multiplication on both sides (`cexp_bimodule`), and is unchanged by conjugation with any
   diagonal unitary of `Z[i]` (`cexp_phase_invariant`).
3. Positivity: with `quadRe rho v = Re sum_jk conj(v_j) rho_jk v_k`, a matrix whose form is
   nonnegative has nonnegative real diagonal parts (`pos_diag_nonneg`), and `cexp` keeps
   that positivity (`cexp_pos`): `quadRe (cexp rho) v = sum_j |v_j|^2 Re rho_jj`
   (`quadRe_cexp`).
4. Normalization explicit: the sum of `D rho D*` over the `|G|^n` diagonal unitaries from a
   declared phase list `G` (DER-263, `phase_average_dephases`) is `|G|^n * cexp rho`
   entrywise (`phase_sum_eq_scaled_cexp`). For a nonempty list the phase sum determines
   `cexp rho` (`phase_sum_determines_cexp`); the empty list, which also satisfies the
   `PhaseList` fields, gives the zero sum for every matrix (`empty_phase_sum_zero`) and so
   does not (`empty_phase_list_loses_cexp`).

What is not proved, with a fixture for each:
* `dephase` has no left inverse on `2 x 2` matrices (`dephase_no_left_inverse`): the
  amplitude-to-population report loses the off-diagonal entries and is not inverted here.
* Dynamics need not descend: conjugation by the integer Hadamard `[[1,1],[1,-1]]` has no
  population map `f` with `dephase (H rho H) = f (dephase rho)` for all `rho`
  (`hadamard_dynamics_not_descend`); the inputs `[[1,1],[1,1]]` and `I` share the
  population `(1,1)` and go to `(4,0)` and `(2,2)`.

Not carried here: the Gaussian rationals (division by `|G|^n`), the Born reading of the
diagonal, any claim about measurement, and dimension-free statements beyond the `n` of each
theorem. No minimum or bound is claimed.
-/

namespace BornObserver.DiagonalRetraction

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.ShadowPhaseBlindDescent

/-- Matrices over `Z[i]`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → GaussInt

/-- The zero of `Z[i]`. -/
def gzero : GaussInt := ⟨0, 0⟩

/-- Addition on `Z[i]`. -/
def gadd (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩

/-- Read the diagonal: matrix to population vector. -/
def dephase {n : Nat} (rho : Mat n) : Fin n → GaussInt := fun j => rho j j

/-- The diagonal matrix of a population vector. -/
def incl {n : Nat} (p : Fin n → GaussInt) : Mat n := fun j k => if j = k then p j else gzero

/-- Keep the diagonal, set every off-diagonal entry to zero. -/
def cexp {n : Nat} (rho : Mat n) : Mat n := incl (dephase rho)

/-- Entrywise sum of matrices. -/
def madd {n : Nat} (rho sigma : Mat n) : Mat n := fun j k => gadd (rho j k) (sigma j k)

/-- `diag(a) * rho * diag(b)`, written entrywise. -/
def sandwich {n : Nat} (a b : Fin n → GaussInt) (rho : Mat n) : Mat n :=
  fun j k => GaussInt.mul (GaussInt.mul (a j) (rho j k)) (b k)

/-- Hermitian: `rho_kj = conj rho_jk`. -/
def Hermitian {n : Nat} (rho : Mat n) : Prop := ∀ j k, rho k j = GaussInt.conj (rho j k)

/-- The real part of `sum_jk conj(v_j) rho_jk v_k`. -/
def quadRe {n : Nat} (rho : Mat n) (v : Fin n → GaussInt) : Int :=
  fsum n (fun j => fsum n (fun k =>
    (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho j k)) (v k)).re))

/-- Nonnegative form on every test vector of `Z[i]^n`. -/
def PosRe {n : Nat} (rho : Mat n) : Prop := ∀ v, 0 ≤ quadRe rho v

theorem cexp_apply {n : Nat} (rho : Mat n) (j k : Fin n) :
    cexp rho j k = if j = k then rho j j else gzero := rfl

/-! ## 1. Retraction -/

/-- `dephase` is a retraction of `incl`. -/
theorem dephase_incl {n : Nat} (p : Fin n → GaussInt) : dephase (incl p) = p := by
  funext j; simp [dephase, incl]

/-- `cexp` keeps every diagonal entry (hence the trace). -/
theorem cexp_diag {n : Nat} (rho : Mat n) (j : Fin n) : cexp rho j j = rho j j := by
  simp [cexp_apply]

/-- `cexp` fixes diagonal matrices. -/
theorem cexp_incl {n : Nat} (p : Fin n → GaussInt) : cexp (incl p) = incl p := by
  unfold cexp; rw [dephase_incl]

/-- `cexp` is idempotent. -/
theorem cexp_idem {n : Nat} (rho : Mat n) : cexp (cexp rho) = cexp rho := cexp_incl _

/-- The fixed points of `cexp` are exactly the diagonal matrices. -/
theorem cexp_eq_self_iff {n : Nat} (rho : Mat n) :
    cexp rho = rho ↔ ∀ j k, j ≠ k → rho j k = gzero := by
  constructor
  · intro h j k hjk
    rw [← h, cexp_apply, if_neg hjk]
  · intro h
    funext j k
    rw [cexp_apply]
    by_cases hjk : j = k
    · rw [if_pos hjk, hjk]
    · rw [if_neg hjk, h j k hjk]

/-- `cexp` keeps Hermitian matrices Hermitian. -/
theorem cexp_hermitian {n : Nat} (rho : Mat n) (h : Hermitian rho) : Hermitian (cexp rho) := by
  intro j k
  rw [cexp_apply, cexp_apply]
  by_cases hjk : j = k
  · subst hjk; rw [if_pos rfl]; exact h j j
  · rw [if_neg (fun e => hjk e.symm), if_neg hjk]; rfl

/-! ## 2. Conditional-expectation laws -/

theorem cexp_add {n : Nat} (rho sigma : Mat n) :
    cexp (madd rho sigma) = madd (cexp rho) (cexp sigma) := by
  funext j k
  simp only [madd, cexp_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, gadd, gzero]

/-- `cexp (diag a * rho * diag b) = diag a * cexp rho * diag b`. -/
theorem cexp_bimodule {n : Nat} (a b : Fin n → GaussInt) (rho : Mat n) :
    cexp (sandwich a b rho) = sandwich a b (cexp rho) := by
  funext j k
  simp only [sandwich, cexp_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [if_neg hjk, gzero, GaussInt.mul]
    simp [Int.mul_zero, Int.zero_mul]

/-- `z r conj z = r` for a unit `z` of `Z[i]`. -/
theorem unit_conj_cancel (z r : GaussInt) (hz : GaussInt.norm z = 1) :
    GaussInt.mul (GaussInt.mul z r) (GaussInt.conj z) = r := by
  cases z with
  | mk a b =>
  cases r with
  | mk x y =>
  simp only [GaussInt.norm] at hz
  have hre : (a * x - b * y) * a - (a * y + b * x) * -b = x * (a * a + b * b) := by int_ring
  have him : (a * x - b * y) * -b + (a * y + b * x) * a = y * (a * a + b * b) := by int_ring
  simp only [GaussInt.mul, GaussInt.conj]
  rw [hre, him, hz, Int.mul_one, Int.mul_one]

/-- Conjugating by a diagonal unitary of `Z[i]` does not change `cexp`. -/
theorem cexp_phase_invariant {n : Nat} (g : Fin n → GaussInt) (hg : ∀ j, GaussInt.norm (g j) = 1)
    (rho : Mat n) : cexp (dconj g rho) = cexp rho := by
  funext j k
  simp only [cexp_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]; exact unit_conj_cancel (g j) (rho j j) (hg j)
  · rw [if_neg hjk, if_neg hjk]

/-! ## 3. Positivity -/

/-- The unit vector at `i`. -/
def unitVec {n : Nat} (i : Fin n) : Fin n → GaussInt := fun j => if j = i then ⟨1, 0⟩ else gzero

theorem quadRe_unitVec {n : Nat} (rho : Mat n) (i : Fin n) : quadRe rho (unitVec i) = (rho i i).re := by
  unfold quadRe
  have hterm : ∀ j k, (GaussInt.mul (GaussInt.mul (GaussInt.conj (unitVec i j)) (rho j k))
      (unitVec i k)).re = if j = i then (if k = i then (rho j k).re else 0) else 0 := by
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [unitVec, hj, hk, gzero, GaussInt.mul, GaussInt.conj]
  have hinner : ∀ j, fsum n (fun k => (GaussInt.mul (GaussInt.mul (GaussInt.conj (unitVec i j))
      (rho j k)) (unitVec i k)).re) = if j = i then (rho j i).re else 0 := by
    intro j
    rw [fsum_congr (hterm j)]
    by_cases hj : j = i
    · simp only [if_pos hj]; exact fsum_pick n i (fun k => (rho j k).re)
    · simp only [if_neg hj]; exact fsum_zero n _ (fun _ => rfl)
  rw [fsum_congr hinner]
  exact fsum_pick n i (fun j => (rho j i).re)

/-- A nonnegative form has nonnegative real diagonal parts. -/
theorem pos_diag_nonneg {n : Nat} (rho : Mat n) (h : PosRe rho) (i : Fin n) : 0 ≤ (rho i i).re := by
  have := h (unitVec i); rwa [quadRe_unitVec] at this

/-- `conj(z) r z` has real part `|z|^2 Re r`. -/
theorem conj_mul_mul_re (z r : GaussInt) :
    (GaussInt.mul (GaussInt.mul (GaussInt.conj z) r) z).re = GaussInt.norm z * r.re := by
  cases z; cases r; simp only [GaussInt.mul, GaussInt.conj, GaussInt.norm]; int_ring

theorem quadRe_cexp {n : Nat} (rho : Mat n) (v : Fin n → GaussInt) :
    quadRe (cexp rho) v = fsum n (fun j => GaussInt.norm (v j) * (rho j j).re) := by
  unfold quadRe
  apply fsum_congr
  intro j
  have hterm : ∀ k, (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (cexp rho j k)) (v k)).re =
      if k = j then (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho k k)) (v k)).re else 0 := by
    intro k
    rw [cexp_apply]
    by_cases hk : k = j
    · subst hk; simp
    · rw [if_neg (fun e => hk e.symm), if_neg hk]
      simp [gzero, GaussInt.mul, GaussInt.conj]
  rw [fsum_congr hterm, fsum_pick n j (fun k =>
    (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho k k)) (v k)).re)]
  exact conj_mul_mul_re (v j) (rho j j)

/-- `cexp` keeps positivity. -/
theorem cexp_pos {n : Nat} (rho : Mat n) (h : PosRe rho) : PosRe (cexp rho) := by
  intro v
  rw [quadRe_cexp]
  exact fsum_nonneg n _ (fun j => Int.mul_nonneg (gaussian_norm_nonneg (v j)) (pos_diag_nonneg rho h j))

/-! ## 4. The phase sum, with its count explicit -/

theorem phase_sum_eq_scaled_cexp (G : PhaseList) (n : Nat) (rho : Mat n) (j k : Fin n) :
    fnSum G.elems n (fun g => (dconj g rho j k).re) =
      (G.elems.length : Int) ^ n * (cexp rho j k).re ∧
    fnSum G.elems n (fun g => (dconj g rho j k).im) =
      (G.elems.length : Int) ^ n * (cexp rho j k).im := by
  obtain ⟨hre, him⟩ := phase_average_dephases G n rho j k
  rw [hre, him, cexp_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk, if_pos hjk, hjk]; exact ⟨rfl, rfl⟩
  · rw [if_neg hjk, if_neg hjk, if_neg hjk]; simp [gzero]

theorem count_ne_zero (G : PhaseList) (hG : G.elems ≠ []) (n : Nat) :
    (G.elems.length : Int) ^ n ≠ 0 := by
  have hl : 0 < G.elems.length := List.length_pos_iff.mpr hG
  have hp : 0 < G.elems.length ^ n := Nat.pow_pos hl
  rw [← Int.natCast_pow]; omega

/-- For a nonempty declared phase list, the phase sums determine `cexp rho`. -/
theorem phase_sum_determines_cexp (G : PhaseList) (hG : G.elems ≠ []) (n : Nat) (rho sigma : Mat n)
    (h : ∀ j k, fnSum G.elems n (fun g => (dconj g rho j k).re) =
        fnSum G.elems n (fun g => (dconj g sigma j k).re) ∧
      fnSum G.elems n (fun g => (dconj g rho j k).im) =
        fnSum G.elems n (fun g => (dconj g sigma j k).im)) :
    cexp rho = cexp sigma := by
  funext j k
  obtain ⟨h1, h2⟩ := h j k
  obtain ⟨r1, i1⟩ := phase_sum_eq_scaled_cexp G n rho j k
  obtain ⟨r2, i2⟩ := phase_sum_eq_scaled_cexp G n sigma j k
  have hc := count_ne_zero G hG n
  have hre := Int.eq_of_mul_eq_mul_left hc (r1.symm.trans (h1.trans r2))
  have him := Int.eq_of_mul_eq_mul_left hc (i1.symm.trans (h2.trans i2))
  revert hre him
  cases cexp rho j k; cases cexp sigma j k
  intro hre him; simp only at hre him; rw [hre, him]

/-- The empty list also meets the `PhaseList` fields. -/
def emptyPhases : PhaseList := ⟨[], rfl, rfl, fun _ h => nomatch h⟩

/-- With the empty list every phase sum is zero (for `n ≥ 1`). -/
theorem empty_phase_sum_zero (n : Nat) (rho : Mat (n + 1)) (j k : Fin (n + 1)) :
    fnSum emptyPhases.elems (n + 1) (fun g => (dconj g rho j k).re) = 0 ∧
    fnSum emptyPhases.elems (n + 1) (fun g => (dconj g rho j k).im) = 0 := by
  obtain ⟨hre, him⟩ := phase_sum_eq_scaled_cexp emptyPhases (n + 1) rho j k
  rw [hre, him]
  have h0 : ((emptyPhases.elems.length : Nat) : Int) ^ (n + 1) = 0 := by
    show (0 : Int) ^ (n + 1) = 0
    rw [Int.pow_succ, Int.mul_zero]
  rw [h0, Int.zero_mul, Int.zero_mul]; exact ⟨rfl, rfl⟩

/-- So the nonempty term in `phase_sum_determines_cexp` cannot be dropped. -/
theorem empty_phase_list_loses_cexp :
    ∃ rho sigma : Mat 1,
      (∀ j k, fnSum emptyPhases.elems 1 (fun g => (dconj g rho j k).re) =
          fnSum emptyPhases.elems 1 (fun g => (dconj g sigma j k).re) ∧
        fnSum emptyPhases.elems 1 (fun g => (dconj g rho j k).im) =
          fnSum emptyPhases.elems 1 (fun g => (dconj g sigma j k).im)) ∧
      cexp rho ≠ cexp sigma := by
  refine ⟨fun _ _ => ⟨1, 0⟩, fun _ _ => gzero, ?_, ?_⟩
  · intro j k
    obtain ⟨a1, b1⟩ := empty_phase_sum_zero 0 (fun _ _ => ⟨1, 0⟩) j k
    obtain ⟨a2, b2⟩ := empty_phase_sum_zero 0 (fun _ _ => gzero) j k
    exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    rw [cexp_diag, cexp_diag] at this
    exact absurd (congrArg GaussInt.re this) (by decide)

/-! ## Fixtures: what the retraction does not give -/

/-- `[[1,1],[1,1]]`. -/
def onesG : Mat 2 := fun _ _ => ⟨1, 0⟩
/-- `I`. -/
def idG : Mat 2 := fun j k => if j = k then ⟨1, 0⟩ else gzero

theorem ones_id_same_population : dephase onesG = dephase idG := by
  funext j; simp [dephase, onesG, idG]

theorem ones_ne_id : onesG ≠ idG := by
  intro h
  have := congrFun (congrFun h 0) 1
  exact absurd this (by decide)

/-- The population report has no left inverse on `2 x 2` matrices. -/
theorem dephase_no_left_inverse : ¬ ∃ s : (Fin 2 → GaussInt) → Mat 2, ∀ rho, s (dephase rho) = rho := by
  intro ⟨s, hs⟩
  apply ones_ne_id
  rw [← hs onesG, ← hs idG, ones_id_same_population]

/-- Matrix product over `Z[i]`. -/
def mmulG {n : Nat} (A B : Mat n) : Mat n := fun j k =>
  ⟨fsum n (fun l => (GaussInt.mul (A j l) (B l k)).re),
   fsum n (fun l => (GaussInt.mul (A j l) (B l k)).im)⟩

/-- The integer Hadamard `[[1,1],[1,-1]]` (symmetric and real, so `H* = H`). -/
def hadG : Mat 2 := fun j k => if j.val = 1 ∧ k.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩

/-- `H rho H`. -/
def adH (rho : Mat 2) : Mat 2 := mmulG (mmulG hadG rho) hadG

theorem adH_ones_population : dephase (adH onesG) = fun j => if j.val = 0 then ⟨4, 0⟩ else gzero := by
  funext j; revert j; decide

theorem adH_id_population : dephase (adH idG) = fun _ => ⟨2, 0⟩ := by
  funext j; revert j; decide

/-- Hadamard conjugation does not descend to any map on populations. -/
theorem hadamard_dynamics_not_descend :
    ¬ ∃ f : (Fin 2 → GaussInt) → (Fin 2 → GaussInt), ∀ rho, dephase (adH rho) = f (dephase rho) := by
  intro ⟨f, hf⟩
  have h1 := hf onesG
  have h2 := hf idG
  rw [ones_id_same_population, adH_ones_population] at h1
  rw [adH_id_population, ← h1] at h2
  have := congrFun h2 0
  exact absurd this (by decide)

end BornObserver.DiagonalRetraction
