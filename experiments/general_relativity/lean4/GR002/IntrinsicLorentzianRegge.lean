import GR002.ExactRat

/-!
# Intrinsic Edge-Square 4D Lorentzian Regge Geometry (Core Lean 4)

Coordinate-free formulation of 4D Lorentzian simplicial geometry solely from symmetric
zero-diagonal edge-square tables `SqTable d` over `GR002.ExactRat.Q` (`(-, +, +, +)`
convention unless explicitly negated to `(+, -, -, -)`), without any ambient `R^{1,3}`
coordinates.

Establishes:
1. General recursive determinant `det` over `Mat n n` with row-operation invariants,
   `det_mul`, and `det_eq_det4 : det M = det4 M`.
2. Bordered Cayley–Menger matrix `cmMat T` and vertex-0 Gram matrix `gramMat T` with
   `det_cmMat_eq : det (cmMat T) = negOnePow (d + 1) * qPow 2 d * det (gramMat T)`
   and vertex-reindexing invariance `reindex_gramMat_eq` / `det_cmMat_swapVertex0`.
3. Causal character classification (`timelike | null | spacelike`), signed Cayley–Menger
   minors (`cmMinors_eq_gramMinors`), Sylvester `(3, 1)` vs `(1, 3)` minor predicates
   (with `swapVertex0` pivoting for null-edge simplices), `lorentzian_det_cm_pos`,
   `negateSqTable_swaps_31_and_13`, and `scaleSqTable_preserves_causal_and_31`.
4. Rational Lorentz group `So13Q` (`η₃₁ = diag(-1, 1, 1, 1)`), `planeBoost03`, Doppler
   group multiplication, Schur-complement normal `2×2` Gram projection around a spacelike
   triangle hinge (`schurNormalRatio_scale_invariant`), cyclic hinge star gluing
   (`inducedStarHolonomy_eq_planeBoost`, `deficit_zero_iff_doppler_one`), and frame-gauge
   invariance (`So13Q.trace_conj`, `So13Q.conj_ne_id_of_ne_id`).
5. Concrete rational witnesses (`canonLorentz4Simplex`, `canonNullFace4Simplex`,
   `boost345Sector`, `flatBoostReturnStar`, `curvedBoostStar`, `euclidean4Simplex_rejected`,
   `tampered22Simplex_rejected`).

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace GR002.IntrinsicLorentzianRegge

open GR002.ExactRat

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

/-! ## 1. Exact Helpers, `sumFin`, and Recursive `det` over `Mat n n` -/

theorem q_two_ne_zero : (2 : Q) ≠ 0 := by decide

theorem q_two_mul_div_two_eq (a : Q) : (2 * a) / 2 = a := by
  rw [Q.div_def, Q.mul_comm 2 a, Q.mul_assoc, Q.mul_inv_cancel 2 q_two_ne_zero, Q.mul_one]

theorem q_two_mul_div_two (a : Q) : 2 * (a / 2) = a :=
  Q.mul_div_cancel q_two_ne_zero

theorem q_mul_left_cancel {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by
    have heq : a * (b - c) = a * b - a * c := by rat_ring
    rw [heq, h, Q.sub_self]
  exact Q.eq_of_sub_eq_zero ((Q.mul_eq_zero.mp h0).resolve_left ha)

theorem q_inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  have h1 := Q.mul_inv_cancel a ha
  rw [h0, Q.mul_zero] at h1
  exact (by decide : (1 : Q) ≠ 0) h1.symm

def qPow (c : Q) : Nat → Q
  | 0 => 1
  | n + 1 => c * qPow c n

def negOnePow (n : Nat) : Q :=
  if n % 2 = 0 then 1 else -1

theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = -negOnePow n := by
  unfold negOnePow
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, Q.neg_neg]

theorem qPow_neg_two (d : Nat) : qPow (-2 : Q) d = negOnePow d * qPow 2 d := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [qPow, negOnePow_succ, ih]
    rat_ring

def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_val_of_lt {n : Nat} {p : Fin (n + 1)} {i : Fin n} (h : i.val < p.val) :
    (succAbove p i).val = i.val := by
  dsimp [succAbove]
  rw [if_pos h]

theorem succAbove_val_of_ge {n : Nat} {p : Fin (n + 1)} {i : Fin n} (h : ¬ i.val < p.val) :
    (succAbove p i).val = i.val + 1 := by
  dsimp [succAbove]
  rw [if_neg h]

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp [succAbove] at hv
  split at hv <;> dsimp at hv <;> omega

theorem succAbove_injective {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : succAbove p i = succAbove p j) : i = j := by
  have hv := congrArg Fin.val h
  dsimp [succAbove] at hv
  split at hv <;> split at hv <;> dsimp at hv <;> (apply Fin.ext; omega)

theorem succAbove_zero_eq_succ {n : Nat} (r : Fin n) :
    succAbove (0 : Fin (n + 1)) r = r.succ := by
  apply Fin.ext
  exact succAbove_val_of_ge (by change ¬ (r.val < 0); omega)

theorem succAbove_one_zero {n : Nat} :
    succAbove (1 : Fin (n + 2)) (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := by
  apply Fin.ext
  exact succAbove_val_of_lt (by change 0 < 1; omega)

theorem succAbove_one_succ {n : Nat} (r : Fin n) :
    succAbove (1 : Fin (n + 2)) r.succ = r.succ.succ := by
  apply Fin.ext
  exact succAbove_val_of_ge (by change ¬ (r.val + 1 < 1); omega)

private theorem sumOver_map {A B : Type} (xs : List A) (h : A → B) (g : B → Q) :
    sumOver (xs.map h) g = sumOver xs (fun a => g (h a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumOver_cons, ih]

theorem sumFin_zero (g : Fin 0 → Q) : sumFin g = 0 := by
  simp only [sumFin, List.finRange_zero, sumOver_nil]

theorem sumFin_succ {n : Nat} (g : Fin (n + 1) → Q) :
    sumFin g = g 0 + sumFin (fun i : Fin n => g i.succ) := by
  simp only [sumFin, List.finRange_succ, sumOver_cons, sumOver_map]

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have heq : f = g := funext h
  rw [heq]

theorem sumFin_zero_fn (n : Nat) : sumFin (fun _ : Fin n => (0 : Q)) = 0 :=
  sumOver_zero (List.finRange n)

theorem sumFin_single {n : Nat} (k : Fin n) (v : Q) :
    sumFin (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ ?_ k
    · rw [sumFin_succ]
      simp only [↓reduceIte]
      have hz : sumFin (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = 0 := by
        rw [sumFin_congr (fun i => if_neg (Fin.succ_ne_zero i))]
        exact sumFin_zero_fn n
      rw [hz, Q.add_zero]
    · intro k'
      rw [sumFin_succ]
      simp only [(Fin.succ_ne_zero k').symm, ↓reduceIte, Q.zero_add]
      have hc : (fun i : Fin n => if i.succ = k'.succ then v else 0) =
          (fun i : Fin n => if i = k' then v else 0) := by
        funext i
        by_cases h : i = k'
        · subst h; simp
        · have hs : i.succ ≠ k'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, hs]
      rw [hc, ih k']

theorem sumFin_single_left {n : Nat} (k : Fin n) (v : Q) :
    sumFin (fun i : Fin n => if k = i then v else 0) = v := by
  have hc : (fun i : Fin n => if k = i then v else 0) =
      (fun i : Fin n => if i = k then v else 0) := by
    funext i
    by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hc]
  exact sumFin_single k v

theorem sumFin4_expand (f : Fin 4 → Q) :
    sumFin f = f 0 + f 1 + f 2 + f 3 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rat_ring

theorem matMul_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  calc sumFin (fun t => sumFin (fun l => A i l * B l t) * C t j)
    _ = sumFin (fun t => sumFin (fun l => A i l * B l t * C t j)) := by
      exact sumFin_congr (fun t => (sumFin_mul_const _ _).symm)
    _ = sumFin (fun l => sumFin (fun t => A i l * B l t * C t j)) := sumFin_comm _
    _ = sumFin (fun l => sumFin (fun t => A i l * (B l t * C t j))) := by
      exact sumFin_congr (fun l => sumFin_congr (fun t => Q.mul_assoc _ _ _))
    _ = sumFin (fun l => A i l * sumFin (fun t => B l t * C t j)) := by
      exact sumFin_congr (fun l => sumFin_const_mul _ _)

theorem matMul_id_left {m n : Nat} (A : Mat m n) : matMul (idMat m) A = A := by
  funext i j
  dsimp [matMul, idMat]
  have hc : (fun k => (if i = k then (1 : Q) else 0) * A k j) =
      (fun k => if i = k then A i j else 0) := by
    funext k
    by_cases h : i = k
    · subst h; simp [Q.one_mul]
    · simp [h, Q.zero_mul]
  rw [hc]
  exact sumFin_single_left i (A i j)

theorem matMul_id_right {m n : Nat} (A : Mat m n) : matMul A (idMat n) = A := by
  funext i j
  dsimp [matMul, idMat]
  have hc : (fun k => A i k * (if k = j then (1 : Q) else 0)) =
      (fun k => if k = j then A i j else 0) := by
    funext k
    by_cases h : k = j
    · subst h; simp [Q.mul_one]
    · simp [h, Q.mul_zero]
  rw [hc]
  exact sumFin_single j (A i j)

theorem transpose_transpose {m n : Nat} (A : Mat m n) : transpose (transpose A) = A := rfl

theorem transpose_mul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  dsimp [transpose, matMul]
  apply sumFin_congr
  intro t
  exact Q.mul_comm (A j t) (B t i)

theorem transpose_id (n : Nat) : transpose (idMat n) = idMat n := by
  funext i j
  dsimp [transpose, idMat]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

def submatCol0 {n : Nat} (M : Mat (n + 1) (n + 1)) (i : Fin (n + 1)) : Mat n n :=
  fun r c => M (succAbove i r) c.succ

def det : {n : Nat} → Mat n n → Q
  | 0, _ => 1
  | _ + 1, M => sumFin (fun i => negOnePow i.val * M i 0 * det (submatCol0 M i))

theorem det_zero (M : Mat 0 0) : det M = 1 := rfl

theorem det_succ {n : Nat} (M : Mat (n + 1) (n + 1)) :
    det M = sumFin (fun i => negOnePow i.val * M i 0 * det (submatCol0 M i)) := rfl

theorem det_congr {n : Nat} {A B : Mat n n} (h : ∀ i j, A i j = B i j) : det A = det B := by
  have hEq : A = B := by funext i j; exact h i j
  rw [hEq]

def setRow {n : Nat} (M : Mat n n) (r : Fin n) (v : Fin n → Q) : Mat n n :=
  fun i j => if i = r then v j else M i j

theorem submatCol0_setRow_eq {n : Nat} (M : Mat (n + 1) (n + 1)) (r : Fin (n + 1))
    (v : Fin (n + 1) → Q) :
    submatCol0 (setRow M r v) r = submatCol0 M r := by
  funext a b
  dsimp [submatCol0, setRow]
  rw [if_neg (succAbove_ne r a)]

theorem submatCol0_setRow_ne {n : Nat} (M : Mat (n + 1) (n + 1)) {i r : Fin (n + 1)} (hir : i ≠ r)
    (v : Fin (n + 1) → Q) :
    ∃ r' : Fin n, succAbove i r' = r ∧
      submatCol0 (setRow M r v) i = setRow (submatCol0 M i) r' (fun c => v c.succ) := by
  have hlt_or_gt : r.val < i.val ∨ i.val < r.val := by
    have hne : i.val ≠ r.val := fun h => hir (Fin.ext h)
    omega
  rcases hlt_or_gt with hlt | hgt
  · refine ⟨⟨r.val, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      exact succAbove_val_of_lt hlt
    · funext a b
      dsimp [submatCol0, setRow]
      by_cases ha : a = ⟨r.val, by omega⟩
      · subst ha
        have heq : succAbove i ⟨r.val, by omega⟩ = r := by
          apply Fin.ext; exact succAbove_val_of_lt hlt
        simp [heq]
      · have hne : succAbove i a ≠ r := by
          intro hEq
          apply ha
          apply Fin.ext
          have hv := congrArg Fin.val hEq
          dsimp [succAbove] at hv ⊢
          split at hv <;> dsimp at hv <;> omega
        simp [ha, hne]
  · refine ⟨⟨r.val - 1, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      rw [succAbove_val_of_ge (by dsimp; omega)]
      dsimp; omega
    · funext a b
      dsimp [submatCol0, setRow]
      by_cases ha : a = ⟨r.val - 1, by omega⟩
      · subst ha
        have heq : succAbove i ⟨r.val - 1, by omega⟩ = r := by
          apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
        simp [heq]
      · have hne : succAbove i a ≠ r := by
          intro hEq
          apply ha
          apply Fin.ext
          have hv := congrArg Fin.val hEq
          dsimp [succAbove] at hv ⊢
          split at hv <;> dsimp at hv <;> omega
        simp [ha, hne]

theorem det_setRow_add {n : Nat} (M : Mat n n) (r : Fin n) (u v : Fin n → Q) :
    det (setRow M r (fun j => u j + v j)) = det (setRow M r u) + det (setRow M r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det_succ, ← sumFin_add]
    apply sumFin_congr
    intro i
    by_cases hir : i = r
    · subst hir
      simp only [setRow, ↓reduceIte, submatCol0_setRow_eq]
      rat_ring
    · rcases submatCol0_setRow_ne M hir (fun j => u j + v j) with ⟨r', hr', hsubUV⟩
      rcases submatCol0_setRow_ne M hir u with ⟨r'u, hr'u, hsubU⟩
      rcases submatCol0_setRow_ne M hir v with ⟨r'v, hr'v, hsubV⟩
      have hru : r'u = r' := succAbove_injective i (hr'u.trans hr'.symm)
      have hrv : r'v = r' := succAbove_injective i (hr'v.trans hr'.symm)
      rw [hru] at hsubU
      rw [hrv] at hsubV
      simp only [setRow, hir, ↓reduceIte]
      rw [hsubUV, hsubU, hsubV, ih (submatCol0 M i) r' (fun c => u c.succ) (fun c => v c.succ)]
      rat_ring

theorem det_setRow_smul {n : Nat} (M : Mat n n) (r : Fin n) (c : Q) (u : Fin n → Q) :
    det (setRow M r (fun j => c * u j)) = c * det (setRow M r u) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det_succ, ← sumFin_const_mul]
    apply sumFin_congr
    intro i
    by_cases hir : i = r
    · subst hir
      simp only [setRow, ↓reduceIte, submatCol0_setRow_eq]
      rat_ring
    · rcases submatCol0_setRow_ne M hir (fun j => c * u j) with ⟨r', hr', hsubC⟩
      rcases submatCol0_setRow_ne M hir u with ⟨r'u, hr'u, hsubU⟩
      have hru : r'u = r' := succAbove_injective i (hr'u.trans hr'.symm)
      rw [hru] at hsubU
      simp only [setRow, hir, ↓reduceIte]
      rw [hsubC, hsubU, ih (submatCol0 M i) r' (fun j => u j.succ)]
      rat_ring

theorem det_row_zero {n : Nat} (M : Mat n n) (r : Fin n) (hz : ∀ j, M r j = 0) :
    det M = 0 := by
  have hM : M = setRow M r (fun j => 0 * M r j) := by
    funext i j
    dsimp [setRow]
    by_cases h : i = r
    · subst h; simp [hz j, Q.zero_mul]
    · simp [h]
  rw [hM, det_setRow_smul, Q.zero_mul]

theorem det_mat1 (M : Mat 1 1) : det M = M 0 0 := by
  rw [det_succ, sumFin_succ, sumFin_zero, det_zero]
  change negOnePow 0 * M 0 0 * 1 + 0 = M 0 0
  rw [negOnePow_zero]
  rat_ring

theorem det_mat2 (M : Mat 2 2) : det M = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [det_succ, sumFin_succ, sumFin_succ, sumFin_zero, Q.add_zero]
  rw [det_mat1, det_mat1]
  have h0 : submatCol0 M 0 0 0 = M 1 1 := rfl
  have h1 : submatCol0 M 1 0 0 = M 0 1 := rfl
  change negOnePow 0 * M 0 0 * submatCol0 M 0 0 0 +
    negOnePow 1 * M 1 0 * submatCol0 M 1 0 0 = M 0 0 * M 1 1 - M 1 0 * M 0 1
  rw [h0, h1, negOnePow_succ, negOnePow_zero]
  rat_ring

private theorem sumFin3_expand (f : Fin 3 → Q) : sumFin f = f 0 + f 1 + f 2 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_zero]
  change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2
  rat_ring

theorem det_mat3 (M : Mat 3 3) :
    det M =
      M 0 0 * (M 1 1 * M 2 2 - M 2 1 * M 1 2) -
      M 1 0 * (M 0 1 * M 2 2 - M 2 1 * M 0 2) +
      M 2 0 * (M 0 1 * M 1 2 - M 1 1 * M 0 2) := by
  rw [det_succ, sumFin3_expand, det_mat2, det_mat2, det_mat2]
  have s000 : submatCol0 M 0 0 0 = M 1 1 := rfl
  have s010 : submatCol0 M 0 1 0 = M 2 1 := rfl
  have s001 : submatCol0 M 0 0 1 = M 1 2 := rfl
  have s011 : submatCol0 M 0 1 1 = M 2 2 := rfl
  have s100 : submatCol0 M 1 0 0 = M 0 1 := rfl
  have s110 : submatCol0 M 1 1 0 = M 2 1 := rfl
  have s101 : submatCol0 M 1 0 1 = M 0 2 := rfl
  have s111 : submatCol0 M 1 1 1 = M 2 2 := rfl
  have s200 : submatCol0 M 2 0 0 = M 0 1 := rfl
  have s210 : submatCol0 M 2 1 0 = M 1 1 := rfl
  have s201 : submatCol0 M 2 0 1 = M 0 2 := rfl
  have s211 : submatCol0 M 2 1 1 = M 1 2 := rfl
  rw [s000, s010, s001, s011, s100, s110, s101, s111, s200, s210, s201, s211]
  have hn0 : negOnePow (0 : Fin 3).val = 1 := rfl
  have hn1 : negOnePow (1 : Fin 3).val = -1 := rfl
  have hn2 : negOnePow (2 : Fin 3).val = 1 := rfl
  have hneg1 : ∀ x : Q, (-1 : Q) * x = -x := fun x => by rat_ring
  rw [hn0, hn1, hn2]
  simp only [Q.one_mul, hneg1, Q.neg_mul]
  rw [← Q.sub_eq_add_neg]

private theorem det3_transpose_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) :
    a00 * (a11 * a22 - a21 * a12) - a10 * (a01 * a22 - a21 * a02) +
      a20 * (a01 * a12 - a11 * a02) =
    a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20) := by
  have h0 : a11 * a22 - a21 * a12 = a11 * a22 - a12 * a21 := by rw [Q.mul_comm a21 a12]
  have p1 : a10 * (a01 * a22 - a21 * a02) = a01 * (a10 * a22) - a02 * (a10 * a21) := by
    simp only [Q.mul_sub]
    rw [Q.mul_left_comm a10 a01 a22, Q.mul_comm a21 a02, Q.mul_left_comm a10 a02 a21]
  have p2 : a20 * (a01 * a12 - a11 * a02) = a01 * (a12 * a20) - a02 * (a11 * a20) := by
    simp only [Q.mul_sub]
    rw [Q.mul_left_comm a20 a01 a12, Q.mul_comm a20 a12,
        Q.mul_comm a11 a02, Q.mul_left_comm a20 a02 a11, Q.mul_comm a20 a11]
  have p3 : a01 * (a10 * a22 - a12 * a20) = a01 * (a10 * a22) - a01 * (a12 * a20) := by
    simp only [Q.mul_sub]
  have p4 : a02 * (a10 * a21 - a11 * a20) = a02 * (a10 * a21) - a02 * (a11 * a20) := by
    simp only [Q.mul_sub]
  rw [h0, p1, p2, p3, p4]
  have comb : ∀ x0 y1 y2 z1 z2 : Q,
      x0 - (y1 - z1) + (y2 - z2) = x0 - (y1 - y2) + (z1 - z2) := by
    intro x0 y1 y2 z1 z2
    simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_assoc]
    rw [Q.add_left_comm z1 y2 (-z2)]
  exact comb (a00 * (a11 * a22 - a12 * a21)) (a01 * (a10 * a22)) (a01 * (a12 * a20))
    (a02 * (a10 * a21)) (a02 * (a11 * a20))

private theorem factor2_helper (c1 c2 a b f1 f2 g1 g2 : Q) :
    -(c1 * (a * f1 - b * g1)) + c2 * (a * f2 - b * g2) =
    -(a * (c1 * f1 - c2 * f2)) + b * (c1 * g1 - c2 * g2) := by
  simp only [Q.mul_sub]
  rw [Q.mul_left_comm c1 a f1, Q.mul_left_comm c1 b g1,
      Q.mul_left_comm c2 a f2, Q.mul_left_comm c2 b g2]
  have comb4 : ∀ x y z w : Q, -(x - y) + (z - w) = -(x - z) + (y - w) :=
    fun x y z w => by rat_ring
  rw [comb4]

theorem det_eq_det4 (M : Mat 4 4) : det M = det4 M := by
  rw [det_succ, sumFin4_expand, det_mat3, det_mat3, det_mat3, det_mat3]
  have hn0 : negOnePow (0 : Fin 4).val = 1 := rfl
  have hn1 : negOnePow (1 : Fin 4).val = -1 := rfl
  have hn2 : negOnePow (2 : Fin 4).val = 1 := rfl
  have hn3 : negOnePow (3 : Fin 4).val = -1 := rfl
  rw [hn0, hn1, hn2, hn3]
  have s000 : submatCol0 M 0 0 0 = M 1 1 := rfl
  have s001 : submatCol0 M 0 0 1 = M 1 2 := rfl
  have s002 : submatCol0 M 0 0 2 = M 1 3 := rfl
  have s010 : submatCol0 M 0 1 0 = M 2 1 := rfl
  have s011 : submatCol0 M 0 1 1 = M 2 2 := rfl
  have s012 : submatCol0 M 0 1 2 = M 2 3 := rfl
  have s020 : submatCol0 M 0 2 0 = M 3 1 := rfl
  have s021 : submatCol0 M 0 2 1 = M 3 2 := rfl
  have s022 : submatCol0 M 0 2 2 = M 3 3 := rfl
  have s100 : submatCol0 M 1 0 0 = M 0 1 := rfl
  have s101 : submatCol0 M 1 0 1 = M 0 2 := rfl
  have s102 : submatCol0 M 1 0 2 = M 0 3 := rfl
  have s110 : submatCol0 M 1 1 0 = M 2 1 := rfl
  have s111 : submatCol0 M 1 1 1 = M 2 2 := rfl
  have s112 : submatCol0 M 1 1 2 = M 2 3 := rfl
  have s120 : submatCol0 M 1 2 0 = M 3 1 := rfl
  have s121 : submatCol0 M 1 2 1 = M 3 2 := rfl
  have s122 : submatCol0 M 1 2 2 = M 3 3 := rfl
  have s200 : submatCol0 M 2 0 0 = M 0 1 := rfl
  have s201 : submatCol0 M 2 0 1 = M 0 2 := rfl
  have s202 : submatCol0 M 2 0 2 = M 0 3 := rfl
  have s210 : submatCol0 M 2 1 0 = M 1 1 := rfl
  have s211 : submatCol0 M 2 1 1 = M 1 2 := rfl
  have s212 : submatCol0 M 2 1 2 = M 1 3 := rfl
  have s220 : submatCol0 M 2 2 0 = M 3 1 := rfl
  have s221 : submatCol0 M 2 2 1 = M 3 2 := rfl
  have s222 : submatCol0 M 2 2 2 = M 3 3 := rfl
  have s300 : submatCol0 M 3 0 0 = M 0 1 := rfl
  have s301 : submatCol0 M 3 0 1 = M 0 2 := rfl
  have s302 : submatCol0 M 3 0 2 = M 0 3 := rfl
  have s310 : submatCol0 M 3 1 0 = M 1 1 := rfl
  have s311 : submatCol0 M 3 1 1 = M 1 2 := rfl
  have s312 : submatCol0 M 3 1 2 = M 1 3 := rfl
  have s320 : submatCol0 M 3 2 0 = M 2 1 := rfl
  have s321 : submatCol0 M 3 2 1 = M 2 2 := rfl
  have s322 : submatCol0 M 3 2 2 = M 2 3 := rfl
  rw [s000, s001, s002, s010, s011, s012, s020, s021, s022,
      s100, s101, s102, s110, s111, s112, s120, s121, s122,
      s200, s201, s202, s210, s211, s212, s220, s221, s222,
      s300, s301, s302, s310, s311, s312, s320, s321, s322]
  dsimp [det4]
  rw [det3_transpose_eq (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)]
  rw [det3_transpose_eq (M 0 1) (M 0 2) (M 0 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)]
  rw [det3_transpose_eq (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 3 1) (M 3 2) (M 3 3)]
  rw [det3_transpose_eq (M 0 1) (M 0 2) (M 0 3) (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3)]
  have split1 : ∀ a10 x1 x2 x3 : Q,
      (-1 : Q) * a10 * (M 0 1 * x1 - M 0 2 * x2 + M 0 3 * x3) =
      -(M 0 1 * (a10 * x1)) + M 0 2 * (a10 * x2) - M 0 3 * (a10 * x3) := by
    intro a10 x1 x2 x3; rat_ring
  have split2 : ∀ a20 x1 x2 x3 : Q,
      (1 : Q) * a20 * (M 0 1 * x1 - M 0 2 * x2 + M 0 3 * x3) =
      M 0 1 * (a20 * x1) - M 0 2 * (a20 * x2) + M 0 3 * (a20 * x3) := by
    intro a20 x1 x2 x3; rat_ring
  have split3 : ∀ a30 x1 x2 x3 : Q,
      (-1 : Q) * a30 * (M 0 1 * x1 - M 0 2 * x2 + M 0 3 * x3) =
      -(M 0 1 * (a30 * x1)) + M 0 2 * (a30 * x2) - M 0 3 * (a30 * x3) := by
    intro a30 x1 x2 x3; rat_ring
  rw [split1, split2, split3, Q.one_mul]
  have g01 : ∀ t1 t2 t3 : Q,
      -(M 0 1 * t1) + (M 0 1 * t2 + -(M 0 1 * t3)) = -(M 0 1 * (t1 - t2 + t3)) := by
    intro t1 t2 t3; rat_ring
  have g02 : ∀ u1 u2 u3 : Q,
      M 0 2 * u1 + (-(M 0 2 * u2) + M 0 2 * u3) = M 0 2 * (u1 - u2 + u3) := by
    intro u1 u2 u3; rat_ring
  have g03 : ∀ v1 v2 v3 : Q,
      -(M 0 3 * v1) + (M 0 3 * v2 + -(M 0 3 * v3)) = -(M 0 3 * (v1 - v2 + v3)) := by
    intro v1 v2 v3; rat_ring
  have r1 : ∀ c0 c1 c2 c3 : Q,
      (c0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
       c1 * (M 1 2 * M 3 3 - M 1 3 * M 3 2) +
       c2 * (M 1 2 * M 2 3 - M 1 3 * M 2 2)) =
      c0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
      M 1 2 * (c1 * M 3 3 - c2 * M 2 3) +
      M 1 3 * (c1 * M 3 2 - c2 * M 2 2) + 0 * c3 := by
    intro c0 c1 c2 c3
    rw [Q.zero_mul, Q.add_zero, Q.sub_eq_add_neg, Q.add_assoc]
    rw [Q.sub_eq_add_neg (c0 * _), Q.add_assoc]
    rw [factor2_helper c1 c2 (M 1 2) (M 1 3) (M 3 3) (M 2 3) (M 3 2) (M 2 2)]
  have r2 : ∀ c0 c1 c2 : Q,
      (c0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
       c1 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
       c2 * (M 1 1 * M 2 3 - M 1 3 * M 2 1)) =
      c0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
      M 1 1 * (c1 * M 3 3 - c2 * M 2 3) +
      M 1 3 * (c1 * M 3 1 - c2 * M 2 1) := by
    intro c0 c1 c2
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.sub_eq_add_neg (c0 * _), Q.add_assoc]
    rw [factor2_helper c1 c2 (M 1 1) (M 1 3) (M 3 3) (M 2 3) (M 3 1) (M 2 1)]
  have r3 : ∀ c0 c1 c2 : Q,
      (c0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
       c1 * (M 1 1 * M 3 2 - M 1 2 * M 3 1) +
       c2 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)) =
      c0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
      M 1 1 * (c1 * M 3 2 - c2 * M 2 2) +
      M 1 2 * (c1 * M 3 1 - c2 * M 2 1) := by
    intro c0 c1 c2
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.sub_eq_add_neg (c0 * _), Q.add_assoc]
    rw [factor2_helper c1 c2 (M 1 1) (M 1 2) (M 3 2) (M 2 2) (M 3 1) (M 2 1)]
  -- Combine by separating M 0 0, M 0 1, M 0 2, M 0 3 terms cleanly:
  have combine : ∀ A0 T1 T2 T3 U1 U2 U3 V1 V2 V3 : Q,
      A0 + ((-(M 0 1 * T1) + M 0 2 * U1 - M 0 3 * V1) +
            ((M 0 1 * T2 - M 0 2 * U2 + M 0 3 * V2) +
             (-(M 0 1 * T3) + M 0 2 * U3 - M 0 3 * V3))) =
      A0 - M 0 1 * (T1 - T2 + T3) + M 0 2 * (U1 - U2 + U3) - M 0 3 * (V1 - V2 + V3) := by
    intro A0 T1 T2 T3 U1 U2 U3 V1 V2 V3
    have dist1 : ∀ c x y z : Q, -(c * x) + c * y - c * z = -(c * (x - y + z)) :=
      fun c x y z => by rat_ring
    have dist2 : ∀ c x y z : Q, c * x - c * y + c * z = c * (x - y + z) :=
      fun c x y z => by rat_ring
    have a1 := dist1 (M 0 1) T1 T2 T3
    have a2 := dist2 (M 0 2) U1 U2 U3
    have a3 := dist1 (M 0 3) V1 V2 V3
    have g3 : ∀ x1 y1 z1 x2 y2 z2 x3 y3 z3 : Q,
        ((-x1 + y1 - z1) + ((x2 - y2 + z2) + (-x3 + y3 - z3))) =
          (-x1 + x2 - x3) + (y1 - y2 + y3) + (-z1 + z2 - z3) := by
      intro x1 y1 z1 x2 y2 z2 x3 y3 z3
      have s2 : ∀ a1 b1 c1 a2 b2 c2 : Q,
          (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
        intro a1 b1 c1 a2 b2 c2
        simp only [Q.add_assoc]
        rw [Q.add_left_comm b1 c1 (a2 + (b2 + c2)),
            Q.add_left_comm b1 a2 (b2 + c2),
            Q.add_left_comm c1 a2 (a2 |> fun _ => b1 + (b2 + c2))]
        rw [Q.add_left_comm c1 b1 (b2 + c2), Q.add_left_comm c1 b2 c2]
      simp only [Q.sub_eq_add_neg]
      rw [s2 x2 (-y2) z2 (-x3) y3 (-z3),
          s2 (-x1) y1 (-z1) (x2 + -x3) (-y2 + y3) (z2 + -z3)]
      simp only [Q.add_assoc]
    rw [g3, a1, a2, a3]
    have fin4 : ∀ p q r s : Q, p + (-q + r + -s) = p - q + r - s := by
      intro p q r s
      simp only [Q.sub_eq_add_neg, Q.add_assoc]
    exact fin4 A0 (M 0 1 * (T1 - T2 + T3)) (M 0 2 * (U1 - U2 + U3)) (M 0 3 * (V1 - V2 + V3))
  simp only [Q.add_assoc] at *
  rw [combine]
  have e1 : (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 2 0 * (M 1 2 * M 3 3 - M 1 3 * M 3 2) +
      M 3 0 * (M 1 2 * M 2 3 - M 1 3 * M 2 2)) =
      (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
      M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) := by
    have s := r1 (M 1 0) (M 2 0) (M 3 0) 0
    rw [Q.zero_mul, Q.add_zero] at s
    rw [s]
    have t1 : M 2 0 * M 3 3 - M 3 0 * M 2 3 = M 2 0 * M 3 3 - M 2 3 * M 3 0 := by rat_ring
    have t2 : M 2 0 * M 3 2 - M 3 0 * M 2 2 = M 2 0 * M 3 2 - M 2 2 * M 3 0 := by rat_ring
    rw [t1, t2]
  have e2 : (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 2 0 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
      M 3 0 * (M 1 1 * M 2 3 - M 1 3 * M 2 1)) =
      (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
      M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    rw [r2 (M 1 0) (M 2 0) (M 3 0)]
    have t1 : M 2 0 * M 3 3 - M 3 0 * M 2 3 = M 2 0 * M 3 3 - M 2 3 * M 3 0 := by rat_ring
    have t2 : M 2 0 * M 3 1 - M 3 0 * M 2 1 = M 2 0 * M 3 1 - M 2 1 * M 3 0 := by rat_ring
    rw [t1, t2]
  have e3 : (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 2 0 * (M 1 1 * M 3 2 - M 1 2 * M 3 1) +
      M 3 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)) =
      (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
      M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    rw [r3 (M 1 0) (M 2 0) (M 3 0)]
    have t1 : M 2 0 * M 3 2 - M 3 0 * M 2 2 = M 2 0 * M 3 2 - M 2 2 * M 3 0 := by rat_ring
    have t2 : M 2 0 * M 3 1 - M 3 0 * M 2 1 = M 2 0 * M 3 1 - M 2 1 * M 3 0 := by rat_ring
    rw [t1, t2]
  rw [e1, e2, e3]

theorem det_eq_zero_of_adj_rows_eq {n : Nat} (M : Mat (n + 2) (n + 2)) (k : Fin (n + 1))
    (hEq : ∀ j, M k.castSucc j = M k.succ j) : det M = 0 := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    rw [det_mat2]
    have h0 : M 0 0 = M 1 0 := hEq 0
    have h1 : M 0 1 = M 1 1 := hEq 1
    rw [h0, h1, Q.mul_comm (M 1 0) (M 1 1), Q.sub_self]
  | succ m ih =>
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      rw [det_succ, sumFin_succ, sumFin_succ]
      have hsubEq : submatCol0 M 0 = submatCol0 M 1 := by
        funext r c
        dsimp [submatCol0]
        refine Fin.cases ?_ ?_ r
        · rw [succAbove_zero_eq_succ, succAbove_one_zero]
          exact (hEq c.succ).symm
        · intro r'
          rw [succAbove_zero_eq_succ, succAbove_one_succ]
      have htail : sumFin
          (fun i : Fin (m + 1) =>
            negOnePow i.succ.succ.val * M i.succ.succ 0 * det (submatCol0 M i.succ.succ)) = 0 := by
        rw [sumFin_congr (fun i => by
          have hz : det (submatCol0 M i.succ.succ) = 0 := by
            apply ih (submatCol0 M i.succ.succ) 0
            intro j
            dsimp [submatCol0]
            have ha0 : succAbove i.succ.succ (0 : Fin (m + 2)) = (0 : Fin (m + 3)) := by
              apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
            have ha1 : succAbove i.succ.succ (1 : Fin (m + 2)) = (1 : Fin (m + 3)) := by
              apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
            change M (succAbove i.succ.succ 0) j.succ = M (succAbove i.succ.succ 1) j.succ
            rw [ha0, ha1]
            exact hEq j.succ
          rw [hz, Q.mul_zero])]
        exact sumFin_zero_fn (m + 1)
      have h0eq : M 0 0 = M 1 0 := hEq 0
      rw [htail, Q.add_zero]
      change negOnePow 0 * M 0 0 * det (submatCol0 M 0) +
        negOnePow 1 * M 1 0 * det (submatCol0 M 1) = 0
      rw [hsubEq, h0eq, negOnePow_succ, negOnePow_zero]
      rat_ring
    · rw [det_succ]
      have hterm : ∀ i : Fin (m + 3),
          i ≠ k.castSucc → i ≠ k.succ → det (submatCol0 M i) = 0 := by
        intro i hi1 hi2
        by_cases hlt : i.val < k.val
        · apply ih (submatCol0 M i) ⟨k.val - 1, by omega⟩
          intro j
          dsimp [submatCol0]
          have ha1 : succAbove i (⟨k.val - 1, by omega⟩ : Fin (m + 2)) = k.castSucc := by
            apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
          have ha2 : succAbove i (⟨k.val - 1 + 1, by omega⟩ : Fin (m + 2)) = k.succ := by
            apply Fin.ext; rw [succAbove_val_of_ge (by dsimp; omega)]; dsimp; omega
          rw [ha1, ha2]
          exact hEq j.succ
        · have hgt : k.val + 1 < i.val := by
            have h1 : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
            have h2 : i.val ≠ k.val + 1 := fun h => hi2 (Fin.ext h)
            omega
          apply ih (submatCol0 M i) ⟨k.val, by omega⟩
          intro j
          dsimp [submatCol0]
          have ha1 : succAbove i k = k.castSucc := by
            apply Fin.ext; rw [succAbove_val_of_lt (by omega)]; rfl
          have ha2 : succAbove i (⟨k.val + 1, by omega⟩ : Fin (m + 2)) = k.succ := by
            apply Fin.ext; rw [succAbove_val_of_lt (by dsimp; omega)]; rfl
          rw [ha1, ha2]
          exact hEq j.succ
      have hsubPair : submatCol0 M k.castSucc = submatCol0 M k.succ := by
        funext r c
        dsimp [submatCol0]
        by_cases hr : r.val < k.val
        · have h1 : succAbove k.castSucc r = r.castSucc := by
            apply Fin.ext; exact succAbove_val_of_lt hr
          have h2 : succAbove k.succ r = r.castSucc := by
            apply Fin.ext; exact succAbove_val_of_lt (by dsimp [Fin.succ]; omega)
          rw [h1, h2]
        · by_cases hreq : r.val = k.val
          · have h1 : succAbove k.castSucc r = k.succ := by
              apply Fin.ext; rw [succAbove_val_of_ge hr]; dsimp [Fin.succ]; omega
            have h2 : succAbove k.succ r = k.castSucc := by
              apply Fin.ext; rw [succAbove_val_of_lt (by dsimp [Fin.succ]; omega)]; dsimp; omega
            rw [h1, h2]
            exact (hEq c.succ).symm
          · have h1 : succAbove k.castSucc r = r.succ := by
              apply Fin.ext; exact succAbove_val_of_ge hr
            have h2 : succAbove k.succ r = r.succ := by
              apply Fin.ext; exact succAbove_val_of_ge (by dsimp [Fin.succ]; omega)
            rw [h1, h2]
      let f := fun i : Fin (m + 3) => negOnePow i.val * M i 0 * det (submatCol0 M i)
      have htwo : ∀ i : Fin (m + 3), f i =
          (if i = k.castSucc then f k.castSucc else 0) + (if i = k.succ then f k.succ else 0) := by
        intro i
        have hnePair : k.castSucc ≠ k.succ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        by_cases h1 : i = k.castSucc
        · subst h1; simp [hnePair, Q.add_zero]
        · by_cases h2 : i = k.succ
          · subst h2; simp [hnePair.symm, Q.zero_add]
          · simp [h1, h2, f, hterm i h1 h2, Q.mul_zero, Q.add_zero]
      rw [sumFin_congr htwo, sumFin_add, sumFin_single, sumFin_single]
      dsimp [f]
      rw [hsubPair, hEq 0]
      change negOnePow k.val * M k.succ 0 * det (submatCol0 M k.succ) +
        negOnePow (k.val + 1) * M k.succ 0 * det (submatCol0 M k.succ) = 0
      rw [negOnePow_succ]
      rat_ring

def swapRows {n : Nat} (r1 r2 : Fin n) (M : Mat n n) : Mat n n :=
  fun i j => if i = r1 then M r2 j else if i = r2 then M r1 j else M i j

theorem swapRows_self {n : Nat} (r : Fin n) (M : Mat n n) : swapRows r r M = M := by
  funext i j
  dsimp [swapRows]
  by_cases h : i = r <;> simp [h]

theorem swapRows_comm {n : Nat} (r1 r2 : Fin n) (M : Mat n n) :
    swapRows r1 r2 M = swapRows r2 r1 M := by
  funext i j
  dsimp [swapRows]
  by_cases h1 : i = r1
  · subst h1
    by_cases h2 : i = r2
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem det_swap_adj {n : Nat} (M : Mat (n + 2) (n + 2)) (k : Fin (n + 1)) :
    det (swapRows k.castSucc k.succ M) = -det M := by
  let u := fun j => M k.castSucc j
  let v := fun j => M k.succ j
  let uv := fun j => u j + v j
  have hne : k.castSucc ≠ k.succ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hzero : det (setRow (setRow M k.castSucc uv) k.succ uv) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k
    intro j
    dsimp [setRow]
    rw [if_neg hne, if_pos rfl, if_pos rfl]
  have h1 : det (setRow (setRow M k.castSucc uv) k.succ uv) =
      det (setRow (setRow M k.castSucc uv) k.succ u) +
        det (setRow (setRow M k.castSucc uv) k.succ v) :=
    det_setRow_add _ k.succ u v
  have hsetComm : ∀ (a b : Fin (n + 2) → Q),
      setRow (setRow M k.castSucc a) k.succ b = setRow (setRow M k.succ b) k.castSucc a := by
    intro a b; funext i j; dsimp [setRow]
    by_cases h1 : i = k.succ
    · subst h1; rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
    · by_cases h2 : i = k.castSucc
      · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
  have h2 : det (setRow (setRow M k.castSucc uv) k.succ u) =
      det (setRow (setRow M k.succ u) k.castSucc u) +
        det (setRow (setRow M k.succ u) k.castSucc v) := by
    rw [hsetComm uv u]
    exact det_setRow_add _ k.castSucc u v
  have h3 : det (setRow (setRow M k.castSucc uv) k.succ v) =
      det (setRow (setRow M k.succ v) k.castSucc u) +
        det (setRow (setRow M k.succ v) k.castSucc v) := by
    rw [hsetComm uv v]
    exact det_setRow_add _ k.castSucc u v
  have huu : det (setRow (setRow M k.succ u) k.castSucc u) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k; intro j; dsimp [setRow]
    rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
  have hvv : det (setRow (setRow M k.succ v) k.castSucc v) = 0 := by
    apply det_eq_zero_of_adj_rows_eq _ k; intro j; dsimp [setRow]
    rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
  have hvu : setRow (setRow M k.succ u) k.castSucc v = swapRows k.castSucc k.succ M := by
    funext i j; dsimp [setRow, swapRows, u, v]
  have huv : setRow (setRow M k.succ v) k.castSucc u = M := by
    funext i j; dsimp [setRow, u, v]
    by_cases h1 : i = k.castSucc
    · subst h1; simp
    · by_cases h2 : i = k.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [h2, h3, huu, hvv, hvu, huv, Q.zero_add, Q.add_zero] at h1
  rw [hzero] at h1
  have hsub : det (swapRows k.castSucc k.succ M) - (-det M) = 0 := by
    calc det (swapRows k.castSucc k.succ M) - (-det M)
      _ = det (swapRows k.castSucc k.succ M) + det M := by rat_ring
      _ = 0 := h1.symm
  exact Q.eq_of_sub_eq_zero hsub

private theorem det_swap_lt {n : Nat} :
    ∀ (d : Nat) (M : Mat n n) (r1 r2 : Fin n),
      r1.val + d + 1 = r2.val → det (swapRows r1 r2 M) = -det M := by
  intro d
  induction d with
  | zero =>
    intro M r1 r2 h
    match n with
    | 0 => exact Fin.elim0 r1
    | 1 => exact False.elim (by omega)
    | m + 2 =>
      let k : Fin (m + 1) := ⟨r1.val, by omega⟩
      have hr1 : r1 = k.castSucc := Fin.ext rfl
      have hr2 : r2 = k.succ := Fin.ext (by dsimp [k]; omega)
      rw [hr1, hr2]
      exact det_swap_adj M k
  | succ d ih =>
    intro M r1 r2 h
    match n with
    | 0 => exact Fin.elim0 r1
    | 1 => exact False.elim (by omega)
    | m + 2 =>
      let rm : Fin (m + 2) := ⟨r1.val + 1, by omega⟩
      have hdecomp : swapRows r1 r2 M =
          swapRows r1 rm (swapRows rm r2 (swapRows r1 rm M)) := by
        funext i j
        dsimp [swapRows]
        have h1m : r1 ≠ rm := by intro hEq; have := congrArg Fin.val hEq; dsimp [rm] at this; omega
        have h12 : r1 ≠ r2 := by intro hEq; have := congrArg Fin.val hEq; omega
        have hm2 : rm ≠ r2 := by intro hEq; have := congrArg Fin.val hEq; dsimp [rm] at this; omega
        by_cases hi1 : i = r1
        · subst hi1
          simp [h12.symm, hm2.symm]
        · by_cases him : i = rm
          · subst him
            simp [hi1, h1m, h12, hm2]
          · by_cases hi2 : i = r2
            · subst hi2
              simp [hi1, him, h1m.symm]
            · simp [hi1, him, hi2]
      let k : Fin (m + 1) := ⟨r1.val, by omega⟩
      have hr1k : r1 = k.castSucc := Fin.ext rfl
      have hrmk : rm = k.succ := Fin.ext rfl
      rw [hdecomp, hr1k, hrmk, det_swap_adj, ← hr1k, ← hrmk]
      rw [ih (swapRows r1 rm M) rm r2 (by dsimp [rm]; omega)]
      rw [hr1k, hrmk, det_swap_adj]
      rat_ring

theorem det_swap_rows {n : Nat} (M : Mat n n) {r1 r2 : Fin n} (hne : r1 ≠ r2) :
    det (swapRows r1 r2 M) = -det M := by
  have hval : r1.val < r2.val ∨ r2.val < r1.val := by
    have hv : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
    omega
  rcases hval with hlt | hgt
  · exact det_swap_lt (r2.val - r1.val - 1) M r1 r2 (by omega)
  · rw [swapRows_comm]
    exact det_swap_lt (r1.val - r2.val - 1) M r2 r1 (by omega)

theorem det_eq_zero_of_rows_eq {n : Nat} (M : Mat n n) {r1 r2 : Fin n} (hne : r1 ≠ r2)
    (hEq : ∀ j, M r1 j = M r2 j) : det M = 0 := by
  have hsw : swapRows r1 r2 M = M := by
    funext i j
    dsimp [swapRows]
    by_cases h1 : i = r1
    · subst h1; simp [hEq j]
    · by_cases h2 : i = r2
      · subst h2; simp [h1, hEq j]
      · simp [h1, h2]
  have hneg := det_swap_rows M hne
  rw [hsw] at hneg
  have h2 : 2 * det M = 0 := by
    calc 2 * det M = det M + det M := Q.two_mul _
      _ = det M + -det M := by rw [← hneg]
      _ = 0 := Q.add_neg_cancel _
  exact (Q.mul_eq_zero.mp h2).resolve_left q_two_ne_zero

def smulRow {n : Nat} (r : Fin n) (c : Q) (M : Mat n n) : Mat n n :=
  setRow M r (fun j => c * M r j)

def addMulRow {n : Nat} (src dst : Fin n) (c : Q) (M : Mat n n) : Mat n n :=
  setRow M dst (fun j => M dst j + c * M src j)

theorem det_smulRow {n : Nat} (r : Fin n) (c : Q) (M : Mat n n) :
    det (smulRow r c M) = c * det M := by
  have hset : setRow M r (fun j => M r j) = M := by
    funext i j; dsimp [setRow]; split <;> rename_i h
    · subst h; rfl
    · rfl
  unfold smulRow
  rw [det_setRow_smul, hset]

theorem det_addMulRow {n : Nat} {src dst : Fin n} (hne : src ≠ dst) (c : Q) (M : Mat n n) :
    det (addMulRow src dst c M) = det M := by
  unfold addMulRow
  rw [det_setRow_add, det_setRow_smul]
  have hset : setRow M dst (fun j => M dst j) = M := by
    funext i j; dsimp [setRow]; split <;> rename_i h
    · subst h; rfl
    · rfl
  have hdup : det (setRow M dst (fun j => M src j)) = 0 := by
    apply det_eq_zero_of_rows_eq _ hne
    intro j
    simp [setRow, hne]
  rw [hset, hdup, Q.mul_zero, Q.add_zero]

theorem det_col0_e0 {n : Nat} (M : Mat (n + 1) (n + 1)) (h0 : M 0 0 = 1)
    (hrest : ∀ i : Fin n, M i.succ 0 = 0) :
    det M = det (fun r c : Fin n => M r.succ c.succ) := by
  rw [det_succ, sumFin_succ]
  have htail : sumFin (fun i : Fin n =>
      negOnePow i.succ.val * M i.succ 0 * det (submatCol0 M i.succ)) = 0 := by
    rw [sumFin_congr (fun i => by rw [hrest i, Q.mul_zero, Q.zero_mul])]
    exact sumFin_zero_fn n
  have hsub : submatCol0 M 0 = fun r c : Fin n => M r.succ c.succ := by
    funext r c
    dsimp [submatCol0]
    rw [succAbove_zero_eq_succ]
  rw [htail, Q.add_zero, h0, hsub]
  change negOnePow 0 * 1 * det (fun r c => M r.succ c.succ) = det (fun r c => M r.succ c.succ)
  rw [negOnePow_zero, Q.one_mul, Q.one_mul]

theorem det_matId (n : Nat) : det (idMat n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [det_col0_e0 (idMat (n + 1)) (by simp [idMat]) (fun i => by simp [idMat, Fin.succ_ne_zero])]
    have heq : (fun r c : Fin n => idMat (n + 1) r.succ c.succ) = idMat n := by
      funext r c
      dsimp [idMat]
      by_cases h : r = c
      · subst h; simp
      · have hs : r.succ ≠ c.succ := fun hs => h (Fin.succ_inj.mp hs)
        simp [h, hs]
    rw [heq, ih]

theorem det_matSmul {n : Nat} (c : Q) (M : Mat n n) :
    det (matSmul c M) = qPow c n * det M := by
  induction n with
  | zero => simp [det_zero, qPow, Q.one_mul]
  | succ n ih =>
    rw [det_succ, det_succ]
    simp only [qPow]
    have hcongr : (fun i : Fin (n + 1) =>
        negOnePow i.val * matSmul c M i 0 * det (submatCol0 (matSmul c M) i)) =
        (fun i : Fin (n + 1) =>
        (c * qPow c n) * (negOnePow i.val * M i 0 * det (submatCol0 M i))) := by
      funext i
      have hsub : submatCol0 (matSmul c M) i = matSmul c (submatCol0 M i) := rfl
      rw [hsub, ih]
      dsimp [matSmul]
      rat_ring
    rw [hcongr, sumFin_const_mul]

private theorem matMul_swapRows {n : Nat} (r1 r2 : Fin n) (A B : Mat n n) :
    matMul (swapRows r1 r2 A) B = swapRows r1 r2 (matMul A B) := by
  funext i j
  dsimp [matMul, swapRows]
  by_cases h1 : i = r1
  · subst h1; simp
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem matMul_smulRow {n : Nat} (r : Fin n) (c : Q) (A B : Mat n n) :
    matMul (smulRow r c A) B = smulRow r c (matMul A B) := by
  funext i j
  dsimp [matMul, smulRow, setRow]
  by_cases h : i = r
  · subst h
    simp only [↓reduceIte]
    rw [← sumFin_const_mul]
    exact sumFin_congr (fun k => Q.mul_assoc c (A i k) (B k j))
  · simp [h]

private theorem matMul_addMulRow {n : Nat} (src dst : Fin n) (c : Q) (A B : Mat n n) :
    matMul (addMulRow src dst c A) B = addMulRow src dst c (matMul A B) := by
  funext i j
  dsimp [matMul, addMulRow, setRow]
  by_cases h : i = dst
  · subst h
    simp only [↓reduceIte]
    calc sumFin (fun k => (A i k + c * A src k) * B k j)
      _ = sumFin (fun k => A i k * B k j + c * (A src k * B k j)) := by
        exact sumFin_congr (fun k => by rat_ring)
      _ = sumFin (fun k => A i k * B k j) + c * sumFin (fun k => A src k * B k j) := by
        rw [sumFin_add, sumFin_const_mul]
  · simp [h]

private def findPivotAux {n : Nat} (A : Mat n n) (col : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let idx : Fin n := ⟨n - (k + 1), by omega⟩
    if A idx col ≠ 0 then some idx else findPivotAux A col k (by omega)

private theorem findPivotAux_spec {n : Nat} (A : Mat n n) (col : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      (∀ p, findPivotAux A col k hk = some p → n - k ≤ p.val ∧ A p col ≠ 0) ∧
      (findPivotAux A col k hk = none → ∀ i : Fin n, n - k ≤ i.val → A i col = 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro p hp; cases hp
    · intro _ i hi; exact False.elim (by omega)
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    rcases ih hk' with ⟨hsome, hnone⟩
    dsimp [findPivotAux]
    split
    · rename_i hne
      constructor
      · intro p hp
        cases hp
        exact ⟨Nat.le_refl _, hne⟩
      · intro hno; cases hno
    · rename_i heq
      have h0 : A ⟨n - (k + 1), by omega⟩ col = 0 := by
        by_cases hz : A ⟨n - (k + 1), by omega⟩ col = 0
        · exact hz
        · exact (heq hz).elim
      constructor
      · intro p hp
        rcases hsome p hp with ⟨hge, hpne⟩
        exact ⟨by omega, hpne⟩
      · intro hno i hi
        by_cases hiEq : i.val = n - (k + 1)
        · have : i = ⟨n - (k + 1), by omega⟩ := Fin.ext hiEq
          rw [this]; exact h0
        · exact hnone hno i (by omega)

private def elimColLoop {n : Nat} (pivRow col : Fin n) :
    (k : Nat) → k ≤ n → Mat n n → Mat n n
  | 0, _, A => A
  | k + 1, hk, A =>
    let i : Fin n := ⟨k, by omega⟩
    let A' := if i = pivRow then A else addMulRow pivRow i (-(A i col)) A
    elimColLoop pivRow col k (by omega) A'

private theorem elimColLoop_det_mul {n : Nat} (pivRow col : Fin n) (B : Mat n n) :
    ∀ (k : Nat) (hk : k ≤ n) (A : Mat n n),
      det (elimColLoop pivRow col k hk A) = det A ∧
      det (matMul (elimColLoop pivRow col k hk A) B) = det (matMul A B) := by
  intro k
  induction k with
  | zero => intro _ A; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk A
    dsimp [elimColLoop]
    split
    · exact ih (by omega) A
    · rename_i hne
      rcases ih (by omega) (addMulRow pivRow ⟨k, by omega⟩ (-(A ⟨k, by omega⟩ col)) A) with ⟨h1, h2⟩
      rw [h1, h2, det_addMulRow (Ne.symm hne), matMul_addMulRow, det_addMulRow (Ne.symm hne)]
      exact ⟨rfl, rfl⟩

private theorem elimColLoop_entries {n : Nat} (pivRow col : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (A : Mat n n),
      A pivRow col = 1 →
      (∀ j : Fin n, j.val < col.val → A pivRow j = 0) →
      (∀ i j : Fin n, j.val < col.val → elimColLoop pivRow col k hk A i j = A i j) ∧
      (elimColLoop pivRow col k hk A pivRow col = 1) ∧
      (∀ i : Fin n, i.val < k → i ≠ pivRow → elimColLoop pivRow col k hk A i col = 0) ∧
      (∀ i : Fin n, k ≤ i.val → elimColLoop pivRow col k hk A i col = A i col) := by
  intro k
  induction k with
  | zero =>
    intro hk A hp1 _
    exact ⟨fun _ _ _ => rfl, hp1, fun i hi _ => False.elim (by omega), fun _ _ => rfl⟩
  | succ k ih =>
    intro hk A hp1 hpzero
    dsimp [elimColLoop]
    let ik : Fin n := ⟨k, by omega⟩
    let A' := if ik = pivRow then A else addMulRow pivRow ik (-(A ik col)) A
    have hA'prev : ∀ i j : Fin n, j.val < col.val → A' i j = A i j := by
      intro i j hj
      dsimp [A']
      split
      · rfl
      · dsimp [addMulRow, setRow]
        split
        · rename_i hiEq
          subst hiEq
          rw [hpzero j hj, Q.mul_zero, Q.add_zero]
        · rfl
    have hA'p1 : A' pivRow col = 1 := by
      dsimp [A']
      split
      · exact hp1
      · rename_i hne
        dsimp [addMulRow, setRow]
        rw [if_neg (Ne.symm hne)]
        exact hp1
    have hA'pzero : ∀ j : Fin n, j.val < col.val → A' pivRow j = 0 := by
      intro j hj
      rw [hA'prev pivRow j hj]
      exact hpzero j hj
    rcases ih (by omega) A' hA'p1 hA'pzero with ⟨hprev, h1, hlt, hge⟩
    refine ⟨?_, h1, ?_, ?_⟩
    · intro i j hj
      rw [hprev i j hj, hA'prev i j hj]
    · intro i hi hine
      by_cases hik : i.val < k
      · exact hlt i hik hine
      · have hiEq : i = ik := Fin.ext (by dsimp [ik]; omega)
        subst hiEq
        rw [hge ik (by dsimp [ik]; omega)]
        dsimp [A']
        rw [if_neg hine]
        dsimp [addMulRow, setRow]
        rw [if_pos rfl, hp1]
        rat_ring
    · intro i hi
      rw [hge i (by omega)]
      dsimp [A']
      split
      · rfl
      · dsimp [addMulRow, setRow]
        have hne : i ≠ ik := by intro hEq; have := congrArg Fin.val hEq; dsimp [ik] at this; omega
        rw [if_neg hne]

private theorem det_mul_rref_step {n : Nat} (B : Mat n n) :
    ∀ (rem : Nat) (_hrem : rem ≤ n) (r : Nat) (A : Mat n n),
      r ≤ n - rem →
      (∀ i j : Fin n, r ≤ i.val → j.val < n - rem → A i j = 0) →
      (∀ i j : Fin n, r = n - rem → j.val < n - rem → A i j = if i = j then 1 else 0) →
      det (matMul A B) = det A * det B := by
  intro rem
  induction rem with
  | zero =>
    intro _ r A hrc hzero hdiag
    have hc : n - 0 = n := Nat.sub_zero n
    rw [hc] at hrc hzero hdiag
    by_cases hfull : r = n
    · have hId : A = idMat n := by
        funext i j
        exact hdiag i j hfull j.isLt
      rw [hId, matMul_id_left, det_matId, Q.one_mul]
    · have hrlt : r < n := by omega
      let rFin : Fin n := ⟨r, hrlt⟩
      have hrowA : ∀ j : Fin n, A rFin j = 0 := fun j => hzero rFin j (Nat.le_refl r) j.isLt
      have hrowAB : ∀ j : Fin n, matMul A B rFin j = 0 := by
        intro j
        dsimp [matMul]
        rw [sumFin_congr (fun k => by rw [hrowA k, Q.zero_mul])]
        exact sumFin_zero_fn n
      rw [det_row_zero A rFin hrowA, det_row_zero (matMul A B) rFin hrowAB, Q.zero_mul]
  | succ rem ih =>
    intro hrem r A hrc hzero hdiag
    let c := n - (rem + 1)
    have hclt : c < n := by omega
    let col : Fin n := ⟨c, hclt⟩
    have hnr : n - r ≤ n := Nat.sub_le n r
    rcases findPivotAux_spec A col (n - r) hnr with ⟨hsome, hnone⟩
    match hp : findPivotAux A col (n - r) hnr with
    | none =>
      have hcolZero : ∀ i : Fin n, r ≤ i.val → A i col = 0 := by
        intro i hi
        exact hnone hp i (by omega)
      apply ih (by omega) r A (by omega)
      · intro i j hi hj
        by_cases hjlt : j.val < c
        · exact hzero i j hi hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          exact hcolZero i hi
      · intro _ _ heq _; exact False.elim (by omega)
    | some p =>
      rcases hsome p hp with ⟨hpge, hpne⟩
      have hpge' : r ≤ p.val := by omega
      have hrlt : r < n := by omega
      let rFin : Fin n := ⟨r, hrlt⟩
      let A1 := swapRows rFin p A
      have hA1_piv : A1 rFin col = A p col := by
        dsimp [A1, swapRows]; rw [if_pos rfl]
      have hA1_piv_ne : A1 rFin col ≠ 0 := by rw [hA1_piv]; exact hpne
      have hA1_prev : ∀ j : Fin n, j.val < c → A1 rFin j = 0 := by
        intro j hj
        dsimp [A1, swapRows]
        rw [if_pos rfl]
        exact hzero p j hpge' hj
      let invPiv := (A1 rFin col)⁻¹
      let A2 := smulRow rFin invPiv A1
      have hA2_piv : A2 rFin col = 1 := by
        dsimp [A2, smulRow, setRow, invPiv]
        rw [if_pos rfl, Q.inv_mul_cancel _ hA1_piv_ne]
      have hA2_prev : ∀ j : Fin n, j.val < c → A2 rFin j = 0 := by
        intro j hj
        dsimp [A2, smulRow, setRow]
        rw [if_pos rfl, hA1_prev j hj, Q.mul_zero]
      rcases elimColLoop_det_mul rFin col B n (Nat.le_refl n) A2 with ⟨hdet3A, hdet3AB⟩
      rcases elimColLoop_entries rFin col n (Nat.le_refl n) A2 hA2_piv hA2_prev with
        ⟨hA3_prev, hA3_p1, hA3_col0, _⟩
      have hA3_inv1 : ∀ i j : Fin n, r + 1 ≤ i.val → j.val < n - rem →
          elimColLoop rFin col n (Nat.le_refl n) A2 i j = 0 := by
        intro i j hi hj
        by_cases hjlt : j.val < c
        · rw [hA3_prev i j hjlt]
          dsimp [A2, smulRow, setRow]
          have hne_ir : i ≠ rFin := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
          rw [if_neg hne_ir]
          dsimp [A1, swapRows]
          rw [if_neg hne_ir]
          by_cases hip : i = p
          · subst hip
            rw [if_pos rfl]
            exact hzero rFin j (Nat.le_refl r) hjlt
          · rw [if_neg hip]
            exact hzero i j (by omega) hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          have hne_ir : i ≠ rFin := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
          exact hA3_col0 i i.isLt hne_ir
      have hA3_inv2 : ∀ i j : Fin n, r + 1 = n - rem → j.val < n - rem →
          elimColLoop rFin col n (Nat.le_refl n) A2 i j = if i = j then 1 else 0 := by
        intro i j heq hj
        have hrcEq : r = c := by omega
        by_cases hjlt : j.val < c
        · rw [hA3_prev i j hjlt]
          dsimp [A2, smulRow, setRow]
          by_cases hir : i = rFin
          · subst hir
            rw [if_pos rfl, hA1_prev j hjlt, Q.mul_zero]
            have hne : rFin ≠ j := by
              intro hEq; have := congrArg Fin.val hEq; dsimp [rFin] at this; omega
            rw [if_neg hne]
          · rw [if_neg hir]
            dsimp [A1, swapRows]
            rw [if_neg hir]
            by_cases hip : i = p
            · subst hip
              have h1 : A rFin j = 0 := hzero rFin j (Nat.le_refl r) hjlt
              have h2 : i ≠ j := by intro hEq; have := congrArg Fin.val hEq; omega
              rw [if_pos rfl, h1, if_neg h2]
            · rw [if_neg hip]
              exact hdiag i j hrcEq hjlt
        · have hjEq : j = col := Fin.ext (by dsimp [col]; omega)
          rw [hjEq]
          have hcolEq : col = rFin := Fin.ext (by dsimp [col, rFin]; omega)
          by_cases hir : i = rFin
          · subst hir
            rw [hA3_p1, hcolEq, if_pos rfl]
          · rw [hA3_col0 i i.isLt hir, hcolEq, if_neg hir]
      have hrec : det (matMul (elimColLoop rFin col n (Nat.le_refl n) A2) B) =
          det (elimColLoop rFin col n (Nat.le_refl n) A2) * det B :=
        ih (by omega) (r + 1) (elimColLoop rFin col n (Nat.le_refl n) A2) (by omega) hA3_inv1 hA3_inv2
      rw [hdet3AB, hdet3A] at hrec
      have hstep2 : det (matMul A1 B) = det A1 * det B := by
        have hinv_ne : invPiv ≠ 0 := q_inv_ne_zero hA1_piv_ne
        have h2 : invPiv * det (matMul A1 B) = invPiv * (det A1 * det B) := by
          calc invPiv * det (matMul A1 B)
            _ = det (smulRow rFin invPiv (matMul A1 B)) := (det_smulRow rFin invPiv _).symm
            _ = det (matMul A2 B) := by rw [← matMul_smulRow]
            _ = det A2 * det B := hrec
            _ = (invPiv * det A1) * det B := by rw [det_smulRow]
            _ = invPiv * (det A1 * det B) := Q.mul_assoc _ _ _
        exact q_mul_left_cancel hinv_ne h2
      by_cases hrp : rFin = p
      · have hA1eq : A1 = A := by dsimp [A1]; rw [hrp, swapRows_self]
        rw [hA1eq] at hstep2
        exact hstep2
      · have h1 : -det (matMul A B) = -(det A * det B) := by
          calc -det (matMul A B)
            _ = det (swapRows rFin p (matMul A B)) := (det_swap_rows _ hrp).symm
            _ = det (matMul A1 B) := by rw [← matMul_swapRows]
            _ = det A1 * det B := hstep2
            _ = (-det A) * det B := by rw [det_swap_rows A hrp]
            _ = -(det A * det B) := Q.neg_mul _ _
        have h2 := congrArg Neg.neg h1
        rw [Q.neg_neg, Q.neg_neg] at h2
        exact h2

theorem det_mul {n : Nat} (A B : Mat n n) : det (matMul A B) = det A * det B :=
  det_mul_rref_step B n (Nat.le_refl n) 0 A (Nat.zero_le _)
    (fun _ _ _ hj => False.elim (by omega)) (fun _ _ _ hj => False.elim (by omega))

/-! ## 2. Squared-Interval Tables `SqTable`, Gram Matrix, and Cayley–Menger Identity -/

/-- Symmetric zero-diagonal rational squared-interval table on `d + 1` vertices. -/
structure SqTable (d : Nat) where
  s : Fin (d + 1) → Fin (d + 1) → Q
  symm : ∀ i j, s i j = s j i
  diag : ∀ i, s i i = 0

/-- Rescale all squared intervals by `lam : Q`. -/
def scaleSqTable {d : Nat} (lam : Q) (T : SqTable d) : SqTable d where
  s i j := lam * T.s i j
  symm i j := by rw [T.symm i j]
  diag i := by rw [T.diag i, Q.mul_zero]

/-- Negate all squared intervals (`(-,+,+,+) ↔ (+,-,-,-)` signature flip). -/
def negateSqTable {d : Nat} (T : SqTable d) : SqTable d :=
  scaleSqTable (-1) T

/-- Vertex-0 Gram matrix `G_{ij} = (s_{0i} + s_{0j} - s_{ij}) / 2` (`1 ≤ i, j ≤ d`). -/
def gramMat {d : Nat} (T : SqTable d) : Mat d d :=
  fun i j => (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2

theorem gramMat_symm {d : Nat} (T : SqTable d) (i j : Fin d) :
    gramMat T i j = gramMat T j i := by
  dsimp [gramMat]
  rw [T.symm i.succ j.succ]
  rat_ring

theorem gramMat_scaleSqTable {d : Nat} (lam : Q) (T : SqTable d) :
    gramMat (scaleSqTable lam T) = matSmul lam (gramMat T) := by
  funext i j
  dsimp [gramMat, scaleSqTable, matSmul]
  rw [Q.div_def, Q.div_def]
  rat_ring

/-- Bordered `(d + 2) × (d + 2)` Cayley–Menger matrix of `T`. -/
def cmMat {d : Nat} (T : SqTable d) : Mat (d + 2) (d + 2) :=
  fun i j =>
    Fin.cases
      (Fin.cases 0 (fun _ => 1) j)
      (fun a => Fin.cases 1 (fun b => T.s a b) j)
      i

private def subRow1Loop {d : Nat} : (k : Nat) → k ≤ d → Mat (d + 2) (d + 2) → Mat (d + 2) (d + 2)
  | 0, _, M => M
  | k + 1, hk, M =>
    let dst : Fin (d + 2) := ⟨k + 2, by omega⟩
    subRow1Loop k (by omega) (addMulRow (1 : Fin (d + 2)) dst (-1) M)

private theorem subRow1Loop_det {d : Nat} :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 2) (d + 2)),
      det (subRow1Loop k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [subRow1Loop]
    rw [ih (by omega)]
    apply det_addMulRow
    intro hEq
    have := congrArg Fin.val hEq
    change 1 = k + 2 at this
    omega

private theorem subRow1Loop_entries {d : Nat} :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 2) (d + 2)) (i j : Fin (d + 2)),
      subRow1Loop k hk M i j =
        if 2 ≤ i.val ∧ i.val < k + 2 then M i j - M 1 j else M i j := by
  intro k
  induction k with
  | zero =>
    intro hk M i j
    dsimp [subRow1Loop]
    rw [if_neg (fun h => Nat.not_lt.mpr h.1 h.2)]
  | succ k ih =>
    intro hk M i j
    dsimp [subRow1Loop]
    rw [ih (by omega)]
    let dst : Fin (d + 2) := ⟨k + 2, by omega⟩
    have h1ne : (1 : Fin (d + 2)) ≠ dst := by
      intro hEq; have := congrArg Fin.val hEq; change 1 = k + 2 at this; omega
    by_cases hi1 : 2 ≤ i.val ∧ i.val < k + 2
    · rw [if_pos hi1, if_pos ⟨hi1.1, by omega⟩]
      have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
      dsimp [addMulRow, setRow]
      rw [if_neg hine, if_neg h1ne]
    · rw [if_neg hi1]
      by_cases hi2 : i.val = k + 2
      · have hiEq : i = dst := Fin.ext hi2
        rw [if_pos ⟨by omega, by omega⟩, hiEq]
        dsimp [addMulRow, setRow, dst]
        rw [if_pos rfl]
        rat_ring
      · rw [if_neg (fun h => hi1 ⟨h.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h.2) hi2⟩)]
        have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
        dsimp [addMulRow, setRow]
        rw [if_neg hine]

private def subRow0ScaledLoop {d : Nat} (T : SqTable d) :
    (k : Nat) → k ≤ d → Mat (d + 1) (d + 1) → Mat (d + 1) (d + 1)
  | 0, _, M => M
  | k + 1, hk, M =>
    let dst : Fin (d + 1) := ⟨k + 1, by omega⟩
    let c := -(T.s 0 ⟨k + 1, by omega⟩)
    subRow0ScaledLoop T k (by omega) (addMulRow (0 : Fin (d + 1)) dst c M)

private theorem subRow0ScaledLoop_det {d : Nat} (T : SqTable d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 1) (d + 1)),
      det (subRow0ScaledLoop T k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [subRow0ScaledLoop]
    rw [ih (by omega)]
    apply det_addMulRow
    intro hEq
    have := congrArg Fin.val hEq
    change 0 = k + 1 at this
    omega

private theorem subRow0ScaledLoop_entries {d : Nat} (T : SqTable d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat (d + 1) (d + 1)) (i j : Fin (d + 1)),
      subRow0ScaledLoop T k hk M i j =
        if 1 ≤ i.val ∧ i.val < k + 1 then M i j - T.s 0 i * M 0 j else M i j := by
  intro k
  induction k with
  | zero =>
    intro hk M i j
    dsimp [subRow0ScaledLoop]
    rw [if_neg (fun h => Nat.not_lt.mpr h.1 h.2)]
  | succ k ih =>
    intro hk M i j
    dsimp [subRow0ScaledLoop]
    rw [ih (by omega)]
    let dst : Fin (d + 1) := ⟨k + 1, by omega⟩
    by_cases hi1 : 1 ≤ i.val ∧ i.val < k + 1
    · rw [if_pos hi1, if_pos ⟨hi1.1, by omega⟩]
      have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
      dsimp [addMulRow, setRow]
      rw [if_neg hine]
    · rw [if_neg hi1]
      by_cases hi2 : i.val = k + 1
      · have hiEq : i = dst := Fin.ext hi2
        rw [if_pos ⟨by omega, by omega⟩, hiEq]
        dsimp [addMulRow, setRow, dst]
        rw [if_pos rfl]
        rat_ring
      · rw [if_neg (fun h => hi1 ⟨h.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h.2) hi2⟩)]
        have hine : i ≠ dst := by intro hEq; have := congrArg Fin.val hEq; dsimp [dst] at this; omega
        dsimp [addMulRow, setRow]
        rw [if_neg hine]

/-- General Cayley–Menger / Gram determinant identity for all dimensions `d : Nat`:
`det (cmMat T) = (-1)^(d + 1) * 2^d * det (gramMat T)`. -/
theorem det_cmMat_eq {d : Nat} (T : SqTable d) :
    det (cmMat T) = negOnePow (d + 1) * qPow 2 d * det (gramMat T) := by
  let M1 := subRow1Loop d (Nat.le_refl d) (cmMat T)
  have h1 : det (cmMat T) = det M1 := (subRow1Loop_det d (Nat.le_refl d) (cmMat T)).symm
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega
  let M2 := swapRows (0 : Fin (d + 2)) (1 : Fin (d + 2)) M1
  have h2 : det M1 = -det M2 := by
    have hs := det_swap_rows M1 h01
    have := congrArg Neg.neg hs
    rw [Q.neg_neg] at this
    exact this.symm
  have hM2_00 : M2 0 0 = 1 := by
    change subRow1Loop d (Nat.le_refl d) (cmMat T) 1 0 = 1
    rw [subRow1Loop_entries]
    rw [if_neg (by change ¬ (2 ≤ 1 ∧ 1 < d + 2); omega)]
    rfl
  have hM2_rest : ∀ i : Fin (d + 1), M2 i.succ 0 = 0 := by
    intro i
    dsimp [M2, swapRows, M1]
    have hi0 : i.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero i
    rw [if_neg hi0]
    by_cases hi1 : i.succ = (1 : Fin (d + 2))
    · rw [if_pos hi1, subRow1Loop_entries]
      rw [if_neg (by change ¬ (2 ≤ 0 ∧ 0 < d + 2); omega)]
      rfl
    · rw [if_neg hi1, subRow1Loop_entries]
      have hge2 : 2 ≤ i.succ.val ∧ i.succ.val < d + 2 := by
        have hne1 : i.succ.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hlt := i.succ.isLt
        dsimp [Fin.succ] at hne1 hlt ⊢
        exact ⟨by omega, hlt⟩
      rw [if_pos hge2]
      change (1 : Q) - 1 = 0
      exact Q.sub_self 1
  let N : Mat (d + 1) (d + 1) := fun r c => M2 r.succ c.succ
  have h3 : det M2 = det N := det_col0_e0 M2 hM2_00 hM2_rest
  let N1 := subRow0ScaledLoop T d (Nat.le_refl d) N
  have h4 : det N = det N1 := (subRow0ScaledLoop_det T d (Nat.le_refl d) N).symm
  have hN_row0 : ∀ c : Fin (d + 1), N 0 c = 1 := by
    intro c
    change subRow1Loop d (Nat.le_refl d) (cmMat T) 0 c.succ = 1
    rw [subRow1Loop_entries]
    rw [if_neg (by change ¬ (2 ≤ 0 ∧ 0 < d + 2); omega)]
    rfl
  have hN_succ_col0 : ∀ r : Fin d, N r.succ 0 = T.s 0 r.succ := by
    intro r
    dsimp [N, M2, swapRows, M1]
    have hne0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (d + 2)) := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
    rw [if_neg hne0, if_neg hne1, subRow1Loop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.succ.isLt⟩]
    change T.s r.succ 0 - T.s 0 0 = T.s 0 r.succ
    rw [T.symm r.succ 0, T.diag 0, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  have hN_succ_succ : ∀ r c : Fin d, N r.succ c.succ = T.s r.succ c.succ - T.s 0 c.succ := by
    intro r c
    dsimp [N, M2, swapRows, M1]
    have hne0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hne1 : r.succ.succ ≠ (1 : Fin (d + 2)) := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [Fin.succ] at this; omega
    rw [if_neg hne0, if_neg hne1, subRow1Loop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.succ.isLt⟩]
    rfl
  have hN1_00 : N1 0 0 = 1 := by
    dsimp [N1]
    rw [subRow0ScaledLoop_entries]
    rw [if_neg (by change ¬ (1 ≤ 0 ∧ 0 < d + 1); omega)]
    exact hN_row0 0
  have hN1_rest : ∀ r : Fin d, N1 r.succ 0 = 0 := by
    intro r
    dsimp [N1]
    rw [subRow0ScaledLoop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.isLt⟩]
    rw [hN_succ_col0 r, hN_row0 0, Q.mul_one, Q.sub_self]
  have h5 : det N1 = det (fun r c : Fin d => N1 r.succ c.succ) :=
    det_col0_e0 N1 hN1_00 hN1_rest
  have hblock : (fun r c : Fin d => N1 r.succ c.succ) = matSmul (-2) (gramMat T) := by
    funext r c
    dsimp [N1, matSmul, gramMat]
    rw [subRow0ScaledLoop_entries]
    rw [if_pos ⟨by dsimp [Fin.succ]; omega, r.succ.isLt⟩]
    rw [hN_succ_succ r c, hN_row0 c.succ, Q.mul_one]
    have htwo : (-2 : Q) * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2) =
        -(T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) := by
      calc (-2 : Q) * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2)
        _ = -(2 * ((T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) / 2)) := by rat_ring
        _ = -(T.s 0 r.succ + T.s 0 c.succ - T.s r.succ c.succ) := by rw [q_two_mul_div_two]
    rw [htwo]
    rat_ring
  rw [h1, h2, h3, h4, h5, hblock, det_matSmul, qPow_neg_two, negOnePow_succ]
  rat_ring

theorem cayley_menger_d1 (T : SqTable 1) :
    det (cmMat T) = 2 * det (gramMat T) := by
  rw [det_cmMat_eq T]
  have h2 : negOnePow 2 * qPow 2 1 = 2 := by decide
  rw [h2]

theorem cayley_menger_d2 (T : SqTable 2) :
    det (cmMat T) = -(4 * det (gramMat T)) := by
  rw [det_cmMat_eq T]
  have h4 : negOnePow 3 * qPow 2 2 = -4 := by decide
  rw [h4]
  rat_ring

theorem cayley_menger_d3 (T : SqTable 3) :
    det (cmMat T) = 8 * det (gramMat T) := by
  rw [det_cmMat_eq T]
  have h8 : negOnePow 4 * qPow 2 3 = 8 := by decide
  rw [h8]

theorem cayley_menger_d4 (T : SqTable 4) :
    det (cmMat T) = -(16 * det (gramMat T)) := by
  rw [det_cmMat_eq T]
  have h16 : negOnePow 5 * qPow 2 4 = -16 := by decide
  rw [h16]
  rat_ring

/-- Prefix sub-simplex `SqTable k` restricting `T : SqTable d` to vertices `{0, ..., k}`. -/
def prefixTable {d : Nat} (k : Nat) (hk : k ≤ d) (T : SqTable d) : SqTable k where
  s i j := T.s ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  symm i j := T.symm _ _
  diag i := T.diag _

/-- Vertex permutation swapping vertex `0` with vertex `p`. -/
def swapVertex0 {d : Nat} (p : Fin (d + 1)) (T : SqTable d) : SqTable d where
  s i j :=
    let f : Fin (d + 1) → Fin (d + 1) := fun k => if k = 0 then p else if k = p then 0 else k
    T.s (f i) (f j)
  symm _ _ := T.symm _ _
  diag _ := T.diag _

/-- Unimodular change-of-base-vertex matrix `U_p` (`U_p * U_p = I_d`, `(det U_p)^2 = 1`). -/
def reindexMat {d : Nat} (p : Fin d) : Mat d d :=
  fun i j =>
    if i = p then (if j = p then -1 else 0)
    else (if j = i then 1 else if j = p then -1 else 0)

theorem reindexMat_sq {d : Nat} (p : Fin d) :
    matMul (reindexMat p) (reindexMat p) = idMat d := by
  funext i j
  dsimp [matMul, reindexMat, idMat]
  by_cases hip : i = p
  · subst hip
    have hc : (fun k =>
        (if i = i then if k = i then (-1 : Q) else 0 else if k = i then 1 else if k = i then -1 else 0) *
        (if k = i then if j = i then -1 else 0 else if j = k then 1 else if j = i then -1 else 0)) =
        (fun k => if k = i then (if j = i then (1 : Q) else 0) else 0) := by
      funext k
      simp only [↓reduceIte]
      by_cases hk : k = i
      · subst hk; by_cases hj : j = k
        · subst hj; simp; decide
        · simp [hj, Q.mul_zero]
      · simp [hk, Q.zero_mul]
    rw [hc, sumFin_single]
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · have hc : (fun k =>
        (if i = p then if k = p then (-1 : Q) else 0 else if k = i then 1 else if k = p then -1 else 0) *
        (if k = p then if j = p then -1 else 0 else if j = k then 1 else if j = p then -1 else 0)) =
        (fun k =>
          (if k = i then (if j = i then (1 : Q) else if j = p then -1 else 0) else 0) +
          (if k = p then (if j = p then (1 : Q) else 0) else 0)) := by
      funext k
      simp only [hip, ↓reduceIte]
      by_cases hki : k = i
      · subst hki
        simp only [hip, ↓reduceIte]
        by_cases hji : j = k
        · subst hji; simp [Q.one_mul, Q.add_zero]
        · by_cases hjp : j = p <;> simp [hji, hjp, Q.one_mul, Q.add_zero]
      · by_cases hkp : k = p
        · subst hkp
          simp only [hki, ↓reduceIte]
          by_cases hjp : j = k
          · subst hjp; simp [Q.zero_add]; decide
          · simp [hjp, Q.mul_zero, Q.zero_add]
        · simp [hki, hkp, Q.zero_mul, Q.add_zero]
    rw [hc, sumFin_add, sumFin_single, sumFin_single]
    by_cases hij : i = j
    · subst hij; simp [hip, Q.add_zero]
    · by_cases hjp : j = p
      · subst hjp; simp [hij, Ne.symm hij]; rat_ring
      · simp [hij, Ne.symm hij, hjp, Q.add_zero]

theorem det_reindexMat_sq {d : Nat} (p : Fin d) :
    det (reindexMat p) * det (reindexMat p) = 1 := by
  rw [← det_mul, reindexMat_sq, det_matId]

theorem reindex_gramMat_eq {d : Nat} (T : SqTable d) (p : Fin d) :
    matMul (matMul (reindexMat p) (gramMat T)) (transpose (reindexMat p)) =
      gramMat (swapVertex0 p.succ T) := by
  funext i j
  dsimp [matMul, transpose, reindexMat, gramMat, swapVertex0]
  have hL : ∀ k : Fin d,
      sumFin (fun l =>
        (if i = p then if l = p then (-1 : Q) else 0 else if l = i then 1 else if l = p then -1 else 0) *
        ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
      if i = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2)
      else ((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) -
           ((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) := by
    intro k
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte]
      have hc : (fun l => (if l = i then (-1 : Q) else 0) *
          ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
          (fun l => if l = i then -((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) else 0) := by
        funext l; by_cases hl : l = i
        · subst hl; simp; rat_ring
        · simp [hl, Q.zero_mul]
      rw [hc, sumFin_single]
    · simp only [hip, ↓reduceIte]
      have hc : (fun l => (if l = i then (1 : Q) else if l = p then -1 else 0) *
          ((T.s 0 l.succ + T.s 0 k.succ - T.s l.succ k.succ) / 2)) =
          (fun l => (if l = i then ((T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2) else 0) +
            (if l = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) else 0)) := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [hip, Q.one_mul, Q.add_zero]
        · by_cases hlp : l = p
          · subst hlp; simp [hli, Q.zero_add]; rat_ring
          · simp [hli, hlp, Q.zero_mul, Q.add_zero]
      rw [hc, sumFin_add, sumFin_single, sumFin_single]
      rat_ring
  rw [sumFin_congr (fun k => by rw [hL k])]
  by_cases hjp : j = p
  · subst hjp
    simp only [↓reduceIte]
    have hc : (fun k =>
        (if i = j then -((T.s 0 j.succ + T.s 0 k.succ - T.s j.succ k.succ) / 2)
          else (T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2 -
               (T.s 0 j.succ + T.s 0 k.succ - T.s j.succ k.succ) / 2) *
        (if k = j then (-1 : Q) else 0)) =
        (fun k => if k = j then
          -(if i = j then -((T.s 0 j.succ + T.s 0 j.succ - T.s j.succ j.succ) / 2)
            else (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2 -
                 (T.s 0 j.succ + T.s 0 j.succ - T.s j.succ j.succ) / 2) else 0) := by
      funext k; by_cases hk : k = j
      · subst hk; simp; rat_ring
      · simp [hk, Q.mul_zero]
    rw [hc, sumFin_single]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm _ 0]
      simp only [Q.div_def]
      rat_ring
    · have his : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simp only [hij, his, ↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm j.succ 0, T.symm i.succ 0,
        T.symm i.succ j.succ]
      simp only [Q.div_def]
      rat_ring
  · simp only [hjp, ↓reduceIte]
    have hc : (fun k =>
        (if i = p then -((T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2)
          else (T.s 0 i.succ + T.s 0 k.succ - T.s i.succ k.succ) / 2 -
               (T.s 0 p.succ + T.s 0 k.succ - T.s p.succ k.succ) / 2) *
        (if k = j then (1 : Q) else if k = p then -1 else 0)) =
        (fun k =>
          (if k = j then
            (if i = p then -((T.s 0 p.succ + T.s 0 j.succ - T.s p.succ j.succ) / 2)
             else (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2 -
                  (T.s 0 p.succ + T.s 0 j.succ - T.s p.succ j.succ) / 2) else 0) +
          (if k = p then
            -(if i = p then -((T.s 0 p.succ + T.s 0 p.succ - T.s p.succ p.succ) / 2)
              else (T.s 0 i.succ + T.s 0 p.succ - T.s i.succ p.succ) / 2 -
                   (T.s 0 p.succ + T.s 0 p.succ - T.s p.succ p.succ) / 2) else 0)) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hjp, Q.mul_one, Q.add_zero]
      · by_cases hkp : k = p
        · subst hkp; simp [hkj, Q.zero_add]; rat_ring
        · simp [hkj, hkp, Q.mul_zero, Q.add_zero]
    rw [hc, sumFin_add, sumFin_single, sumFin_single]
    have hjs : j.succ ≠ p.succ := fun h => hjp (Fin.succ_inj.mp h)
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte, hjs, Fin.succ_ne_zero, T.diag, T.symm i.succ 0]
      simp only [Q.div_def]
      rat_ring
    · have his : i.succ ≠ p.succ := fun h => hip (Fin.succ_inj.mp h)
      simp only [hip, his, hjs, ↓reduceIte, Fin.succ_ne_zero, T.diag, T.symm p.succ i.succ, T.symm p.succ j.succ]
      have halg : ∀ (a b c d e f : Q),
          ((a + b - c) / 2 - (d + b - e) / 2) + -((a + d - f) / 2 - (d + d - 0) / 2) =
            (f + e - c) / 2 := by
        intro a b c d e f
        rw [Q.sub_div, Q.sub_div, ← Q.sub_eq_add_neg, Q.sub_div]
        congr 1
        have h1 : (a + b - c) - (d + b - e) = a - d + e - c := by rat_ring
        have h2 : (a + d - f) - (d + d - 0) = a - d - f := by rat_ring
        rw [h1, h2]
        have h3 : ∀ x e c f : Q, (x + e - c) - (x - f) = f + e - c := by intro x e c f; rat_ring
        exact h3 (a - d) e c f
      exact halg (T.s 0 i.succ) (T.s 0 j.succ) (T.s i.succ j.succ) (T.s 0 p.succ) (T.s j.succ p.succ) (T.s i.succ p.succ)

private def reindexMatBase {d : Nat} (p : Fin d) : Mat d d :=
  smulRow p (-1) (idMat d)

private theorem reindexMatBase_det {d : Nat} (p : Fin d) : det (reindexMatBase p) = -1 := by
  dsimp [reindexMatBase]
  rw [det_smulRow, det_matId, Q.mul_one]

private theorem reindexMatBase_entry {d : Nat} (p i j : Fin d) :
    reindexMatBase p i j = if i = p then (if j = p then -1 else 0) else (if i = j then 1 else 0) := by
  dsimp [reindexMatBase, smulRow, setRow, idMat]
  by_cases hip : i = p
  · subst hip
    by_cases hjp : i = j
    · subst hjp; simp [Q.mul_one]
    · simp [hjp, Ne.symm hjp, Q.mul_zero]
  · simp [hip]

private def reindexRowLoop {d : Nat} (p : Fin d) : (k : Nat) → k ≤ d → Mat d d → Mat d d
  | 0, _, M => M
  | k + 1, hk, M =>
    let ik : Fin d := ⟨k, by omega⟩
    let M' := if ik = p then M else addMulRow p ik 1 M
    reindexRowLoop p k (by omega) M'

private theorem reindexRowLoop_det {d : Nat} (p : Fin d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat d d), det (reindexRowLoop p k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [reindexRowLoop]
    split
    · exact ih (by omega) M
    · rename_i hne
      rw [ih (by omega), det_addMulRow (Ne.symm hne)]

private theorem reindexRowLoop_entries {d : Nat} (p : Fin d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat d d),
      (∀ j : Fin d, M p j = if j = p then -1 else 0) →
      ∀ i j : Fin d,
        reindexRowLoop p k hk M i j =
          if i = p then (if j = p then -1 else 0)
          else if i.val < k then M i j + (if j = p then -1 else 0)
          else M i j := by
  intro k
  induction k with
  | zero =>
    intro _ M hMp i j
    dsimp [reindexRowLoop]
    by_cases hip : i = p
    · subst hip; simp [hMp j]
    · have hnot : ¬ i.val < 0 := by omega
      simp [hip]
  | succ k ih =>
    intro hk M hMp i j
    dsimp [reindexRowLoop]
    let ik : Fin d := ⟨k, by omega⟩
    by_cases heq : ik = p
    · rw [if_pos heq, ih (by omega) M hMp i j]
      by_cases hip : i = p
      · simp [hip]
      · simp only [hip, ↓reduceIte]
        have hine : i.val ≠ k := fun h => hip (by rw [← heq]; exact Fin.ext h)
        by_cases hlt : i.val < k
        · simp [hlt, Nat.lt_trans hlt (Nat.lt_succ_self k)]
        · have hnot : ¬ i.val < k + 1 := by omega
          simp [hlt, hnot]
    · rw [if_neg heq]
      let M' := addMulRow p ik 1 M
      have hM'p : ∀ c : Fin d, M' p c = if c = p then -1 else 0 := by
        intro c
        dsimp [M', addMulRow, setRow]
        rw [if_neg (Ne.symm heq)]
        exact hMp c
      rw [ih (by omega) M' hM'p i j]
      by_cases hip : i = p
      · simp [hip]
      · simp only [hip, ↓reduceIte]
        by_cases hlt : i.val < k
        · have hik : i ≠ ik := fun h => by have := congrArg Fin.val h; dsimp [ik] at this; omega
          have hlt' : i.val < k + 1 := by omega
          have hM'ij : M' i j = M i j := by
            dsimp [M', addMulRow, setRow]; rw [if_neg hik]
          simp [hlt, hlt', hM'ij]
        · by_cases hiEq : i.val = k
          · have hik : i = ik := Fin.ext hiEq
            have hlt' : i.val < k + 1 := by omega
            have hM'ij : M' i j = M i j + (if j = p then -1 else 0) := by
              dsimp [M', addMulRow, setRow]
              rw [if_pos hik, hik, hMp j, Q.one_mul]
            simp [hlt, hlt', hM'ij]
          · have hlt' : ¬ i.val < k + 1 := by omega
            have hik : i ≠ ik := fun h => hiEq (congrArg Fin.val h)
            have hM'ij : M' i j = M i j := by
              dsimp [M', addMulRow, setRow]; rw [if_neg hik]
            simp [hlt, hlt', hM'ij]

private theorem det_reindexMat_eq_neg_one {d : Nat} (p : Fin d) :
    det (reindexMat p) = -1 := by
  have heq : reindexMat p = reindexRowLoop p d (Nat.le_refl d) (reindexMatBase p) := by
    funext i j
    rw [reindexRowLoop_entries p d (Nat.le_refl d) (reindexMatBase p)
        (fun c => by rw [reindexMatBase_entry]; simp)]
    rw [reindexMatBase_entry]
    dsimp [reindexMat]
    by_cases hip : i = p
    · simp [hip]
    · simp only [hip, ↓reduceIte, i.isLt]
      by_cases hji : j = i
      · subst hji; have hjp : j ≠ p := hip; simp [hjp, Q.add_zero]
      · have hij : i ≠ j := Ne.symm hji
        by_cases hjp : j = p
        · rw [if_neg hji, if_pos hjp, if_neg hij, Q.zero_add]
        · rw [if_neg hji, if_neg hjp, if_neg hij, Q.add_zero]
  rw [heq, reindexRowLoop_det, reindexMatBase_det]

private def transposeReindexLoop {d : Nat} (p : Fin d) : (k : Nat) → k ≤ d → Mat d d → Mat d d
  | 0, _, M => M
  | k + 1, hk, M =>
    let ik : Fin d := ⟨k, by omega⟩
    let M' := if ik = p then M else addMulRow ik p (-1) M
    transposeReindexLoop p k (by omega) M'

private theorem transposeReindexLoop_det {d : Nat} (p : Fin d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat d d), det (transposeReindexLoop p k hk M) = det M := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk M
    dsimp [transposeReindexLoop]
    split
    · exact ih (by omega) M
    · rename_i hne
      rw [ih (by omega), det_addMulRow hne]

private theorem transposeReindexLoop_entries {d : Nat} (p : Fin d) :
    ∀ (k : Nat) (hk : k ≤ d) (M : Mat d d),
      (∀ r c : Fin d, r ≠ p → M r c = if r = c then 1 else 0) →
      ∀ i j : Fin d,
        transposeReindexLoop p k hk M i j =
          if i = p then
            (if j ≠ p ∧ j.val < k then M p j - 1 else M p j)
          else M i j := by
  intro k
  induction k with
  | zero =>
    intro _ M _ i j
    dsimp [transposeReindexLoop]
    by_cases hip : i = p
    · have hnot : ¬ j.val < 0 := by omega
      simp [hip, hnot]
    · simp [hip]
  | succ k ih =>
    intro hk M hM i j
    dsimp [transposeReindexLoop]
    let ik : Fin d := ⟨k, by omega⟩
    by_cases heq : ik = p
    · rw [if_pos heq, ih (by omega) M hM i j]
      by_cases hip : i = p
      · simp only [hip, ↓reduceIte]
        by_cases hjp : j = p
        · simp [hjp]
        · have hjne : j.val ≠ k := fun h => hjp (by rw [← heq]; exact Fin.ext h)
          by_cases hlt : j.val < k
          · simp [hjp, hlt, Nat.lt_trans hlt (Nat.lt_succ_self k)]
          · have hnot : ¬ j.val < k + 1 := by omega
            simp [hjp, hlt, hnot]
      · simp [hip]
    · rw [if_neg heq]
      let M' := addMulRow ik p (-1) M
      have hM' : ∀ r c : Fin d, r ≠ p → M' r c = if r = c then 1 else 0 := by
        intro r c hrp
        dsimp [M', addMulRow, setRow]
        rw [if_neg hrp]
        exact hM r c hrp
      rw [ih (by omega) M' hM' i j]
      by_cases hip : i = p
      · simp only [hip, ↓reduceIte]
        have hM'pj : M' p j = M p j + (-1) * (if ik = j then 1 else 0) := by
          dsimp [M', addMulRow, setRow]
          rw [if_pos rfl, hM ik j heq]
        by_cases hjp : j = p
        · have hikj : ik ≠ p := heq
          have hMpp : M' p p = M p p := by
            have htmp := hM'pj
            rw [hjp] at htmp
            rw [htmp, if_neg hikj, Q.mul_zero, Q.add_zero]
          subst hjp
          simp [hMpp]
        · by_cases hlt : j.val < k
          · have hikj : ik ≠ j := fun h => by have := congrArg Fin.val h; dsimp [ik] at this; omega
            have hlt' : j.val < k + 1 := by omega
            simp [hjp, hlt, hlt', hM'pj, hikj, Q.mul_zero, Q.add_zero]
          · by_cases hjEq : j.val = k
            · have hikj : ik = j := Fin.ext hjEq.symm
              have hlt' : j.val < k + 1 := by omega
              simp only [hjp, ne_eq, not_false_eq_true, hlt, and_false, ↓reduceIte, hlt',
                and_self, hM'pj, hikj, Q.mul_one]
              rat_ring
            · have hlt' : ¬ j.val < k + 1 := by omega
              have hikj : ik ≠ j := fun h => hjEq (congrArg Fin.val h).symm
              simp [hjp, hlt, hlt', hM'pj, hikj, Q.mul_zero, Q.add_zero]
      · simp only [hip, ↓reduceIte]
        dsimp [M', addMulRow, setRow]
        rw [if_neg hip]

private theorem det_transpose_reindexMat_eq_neg_one {d : Nat} (p : Fin d) :
    det (transpose (reindexMat p)) = -1 := by
  have heq : transpose (reindexMat p) =
      transposeReindexLoop p d (Nat.le_refl d) (reindexMatBase p) := by
    funext i j
    rw [transposeReindexLoop_entries p d (Nat.le_refl d) (reindexMatBase p)
        (fun r c hrp => by rw [reindexMatBase_entry]; simp [hrp])]
    dsimp [transpose, reindexMat]
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte, j.isLt, and_true, reindexMatBase_entry]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
        rat_ring
    · rw [if_neg hip]
      dsimp only [reindexMatBase, smulRow, setRow, idMat]
      by_cases hjp : j = p
      · have hij : i ≠ j := fun h => hip (h.trans hjp)
        simp [hip, hjp]
      · by_cases hij : i = j
        · simp [hjp, hij]
        · simp [hip, hjp, hij]
  rw [heq, transposeReindexLoop_det, reindexMatBase_det]

private theorem det_reindexMat_mul_transpose_eq {d : Nat} (p : Fin d) (G : Mat d d) :
    det (matMul (matMul (reindexMat p) G) (transpose (reindexMat p))) = det G := by
  rw [det_mul, det_mul, det_reindexMat_eq_neg_one p, det_transpose_reindexMat_eq_neg_one p]
  rat_ring

theorem det_gramMat_swapVertex0 {d : Nat} (T : SqTable d) (p : Fin d) :
    det (gramMat (swapVertex0 p.succ T)) = det (gramMat T) := by
  rw [← reindex_gramMat_eq T p]
  exact det_reindexMat_mul_transpose_eq p (gramMat T)

theorem det_cmMat_swapVertex0 {d : Nat} (T : SqTable d) (p : Fin d) :
    det (cmMat (swapVertex0 p.succ T)) = det (cmMat T) := by
  rw [det_cmMat_eq (swapVertex0 p.succ T), det_cmMat_eq T, det_gramMat_swapVertex0 T p]

/-! ## 3. Causal Character & `(3, 1)` / `(1, 3)` Signed Cayley–Menger Minors -/

inductive CausalCharacter
  | timelike
  | null
  | spacelike
  deriving DecidableEq, Repr

/-- Classify an edge interval in `(-, +, +, +)` signature. -/
def classifyEdge {d : Nat} (T : SqTable d) (i j : Fin (d + 1)) : CausalCharacter :=
  let s := T.s i j
  if s < 0 then .timelike else if s = 0 then .null else .spacelike

private def minor2Expr (a00 a01 a10 a11 : Q) : Q :=
  a00 * a11 - a10 * a01

private def minor3Expr (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) : Q :=
  a00 * (a11 * a22 - a21 * a12) -
  a10 * (a01 * a22 - a21 * a02) +
  a20 * (a01 * a12 - a11 * a02)

/-- Leading principal minors `(d1, d2, d3, d4)` of a `4 × 4` matrix. -/
def leadingMinors4 (G : Mat 4 4) : Q × Q × Q × Q :=
  let d1 := G 0 0
  let d2 := minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1)
  let d3 := minor3Expr (G 0 0) (G 0 1) (G 0 2)
                       (G 1 0) (G 1 1) (G 1 2)
                       (G 2 0) (G 2 1) (G 2 2)
  let d4 := det4 G
  (d1, d2, d3, d4)

/-- Prefix Cayley–Menger determinants `(det CM_1, det CM_2, det CM_3, det CM_4)` of `T : SqTable 4`. -/
def cmPrefixDets4 (T : SqTable 4) : Q × Q × Q × Q :=
  ( det (cmMat (prefixTable 1 (by omega) T)),
    det (cmMat (prefixTable 2 (by omega) T)),
    det (cmMat (prefixTable 3 (by omega) T)),
    det (cmMat T) )

private theorem gram_prefix1 (T : SqTable 4) :
    det (gramMat (prefixTable 1 (by omega) T)) = (gramMat T) 0 0 := by
  rw [det_mat1]
  rfl

private theorem gram_prefix2 (T : SqTable 4) :
    det (gramMat (prefixTable 2 (by omega) T)) =
      minor2Expr (gramMat T 0 0) (gramMat T 0 1) (gramMat T 1 0) (gramMat T 1 1) := by
  rw [det_mat2]
  rfl

private theorem gram_prefix3 (T : SqTable 4) :
    det (gramMat (prefixTable 3 (by omega) T)) =
      minor3Expr (gramMat T 0 0) (gramMat T 0 1) (gramMat T 0 2)
                 (gramMat T 1 0) (gramMat T 1 1) (gramMat T 1 2)
                 (gramMat T 2 0) (gramMat T 2 1) (gramMat T 2 2) := by
  rw [det_mat3]
  rfl

theorem cmMinors_eq_gramMinors (T : SqTable 4) :
    let (d1, d2, d3, d4) := leadingMinors4 (gramMat T)
    cmPrefixDets4 T = (2 * d1, -(4 * d2), 8 * d3, -(16 * d4)) := by
  dsimp only [cmPrefixDets4, leadingMinors4]
  rw [cayley_menger_d1, cayley_menger_d2, cayley_menger_d3, cayley_menger_d4]
  rw [gram_prefix1, gram_prefix2, gram_prefix3, det_eq_det4]

/-- Count negative entries in Sylvester sign-change tuple `(d1, d1*d2, d2*d3, d3*d4)`. -/
def negSignChanges4 (d1 d2 d3 d4 : Q) : Nat :=
  (if d1 < 0 then 1 else 0) +
  (if d1 * d2 < 0 then 1 else 0) +
  (if d2 * d3 < 0 then 1 else 0) +
  (if d3 * d4 < 0 then 1 else 0)

/-- Sylvester leading-minor criterion for Lorentzian `(-, +, +, +)` signature `(3, 1)`. -/
def isLorentz31MinorsB (d1 d2 d3 d4 : Q) : Bool :=
  decide (d1 ≠ 0) && decide (d2 ≠ 0) && decide (d3 ≠ 0) && decide (d4 < 0) &&
    decide (negSignChanges4 d1 d2 d3 d4 = 1)

/-- Sylvester leading-minor criterion for Lorentzian `(+, -, -, -)` signature `(1, 3)`. -/
def isLorentz13MinorsB (d1 d2 d3 d4 : Q) : Bool :=
  decide (d1 ≠ 0) && decide (d2 ≠ 0) && decide (d3 ≠ 0) && decide (d4 < 0) &&
    decide (negSignChanges4 d1 d2 d3 d4 = 3)

/-- Spacelike 3-simplex (`(0, 3)` positive-definite Gram matrix) check. -/
def isSpacelikeTetB (T : SqTable 3) : Bool :=
  let G := gramMat T
  let d1 := G 0 0
  let d2 := minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1)
  let d3 := minor3Expr (G 0 0) (G 0 1) (G 0 2)
                       (G 1 0) (G 1 1) (G 1 2)
                       (G 2 0) (G 2 1) (G 2 2)
  decide (0 < d1) && decide (0 < d2) && decide (0 < d3)

/-- Swap any two vertices `a, b` in `SqTable d`. -/
def swapVertices {d : Nat} (a b : Fin (d + 1)) (T : SqTable d) : SqTable d where
  s i j :=
    let f : Fin (d + 1) → Fin (d + 1) := fun k => if k = a then b else if k = b then a else k
    T.s (f i) (f j)
  symm _ _ := T.symm _ _
  diag _ := T.diag _

private def find1x1Pivot4 (M : Mat 4 4) : List (Fin 4) → Option (Fin 4)
  | [] => none
  | i :: rest => if M i i ≠ 0 then some i else find1x1Pivot4 M rest

private def find2x2PairAux (M : Mat 4 4) (i : Fin 4) : List (Fin 4) → Option (Fin 4 × Fin 4)
  | [] => none
  | j :: rest => if M i j ≠ 0 then some (i, j) else find2x2PairAux M i rest

private def find2x2Pivot4 (M : Mat 4 4) : List (Fin 4) → Option (Fin 4 × Fin 4)
  | [] => none
  | i :: rest =>
    match find2x2PairAux M i rest with
    | some pair => some pair
    | none => find2x2Pivot4 M rest

private def pivot1x1Mat4 (M : Mat 4 4) (piv : Fin 4) : Mat 4 4 :=
  let diag := M piv piv
  fun r c =>
    if r = piv || c = piv then M r c
    else M r c - (M r piv * M c piv) / diag

private def pivot2x2Mat4 (M : Mat 4 4) (p1 p2 : Fin 4) : Mat 4 4 :=
  let off := M p1 p2
  fun r c =>
    if r = p1 || r = p2 || c = p1 || c = p2 then M r c
    else M r c - (M r p1 * M c p2 + M r p2 * M c p1) / off

private def sylvesterInertiaAux :
    Nat → Mat 4 4 → List (Fin 4) → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, active, nNeg, nPos, nZero => (nNeg, nPos, nZero + active.length)
  | _ + 1, _, [], nNeg, nPos, nZero => (nNeg, nPos, nZero)
  | fuel + 1, M, active, nNeg, nPos, nZero =>
    match find1x1Pivot4 M active with
    | some p =>
      let M' := pivot1x1Mat4 M p
      let active' := active.filter (fun x => x != p)
      if M p p < 0 then
        sylvesterInertiaAux fuel M' active' (nNeg + 1) nPos nZero
      else
        sylvesterInertiaAux fuel M' active' nNeg (nPos + 1) nZero
    | none =>
      match find2x2Pivot4 M active with
      | some (p1, p2) =>
        let M' := pivot2x2Mat4 M p1 p2
        let active' := active.filter (fun x => x != p1 && x != p2)
        sylvesterInertiaAux fuel M' active' (nNeg + 1) (nPos + 1) nZero
      | none => (nNeg, nPos, nZero + active.length)

/-- Exact `4 × 4` Sylvester congruence inertia `(n_neg, n_pos, n_zero)` via `1 × 1` diagonal
pivots and `2 × 2` hyperbolic off-diagonal pivots over `GR002.ExactRat.Q`. -/
def sylvesterInertia4 (G : Mat 4 4) : Nat × Nat × Nat :=
  sylvesterInertiaAux 4 G [0, 1, 2, 3] 0 0 0

/-- Permutation-invariant Lorentzian `(-, +, +, +)` `(3, 1)` table check via exact `4 × 4`
Sylvester congruence inertia `(n_neg = 1, n_pos = 3, n_zero = 0)`. -/
def isLorentzian31TableB (T : SqTable 4) : Bool :=
  decide (sylvesterInertia4 (gramMat T) = (1, 3, 0))

/-- Permutation-invariant Lorentzian `(+, -, -, -)` `(1, 3)` table check via exact `4 × 4`
Sylvester congruence inertia `(n_neg = 3, n_pos = 1, n_zero = 0)`. -/
def isLorentzian13TableB (T : SqTable 4) : Bool :=
  decide (sylvesterInertia4 (gramMat T) = (3, 1, 0))

private theorem q_neg_iff_pos_neg {x : Q} : -x < 0 ↔ 0 < x := by
  rw [Q.lt_iff_sub_pos (-x) 0, Q.lt_iff_sub_pos 0 x]
  have h1 : (0 : Q) - -x = x := by rat_ring
  have h2 : x - 0 = x := by rat_ring
  rw [h1, h2]

private theorem q_pos_iff_neg_lt {x : Q} : 0 < -x ↔ x < 0 := by
  rw [Q.lt_iff_sub_pos 0 (-x), Q.lt_iff_sub_pos x 0]
  have h1 : -x - 0 = -x := by rat_ring
  have h2 : (0 : Q) - x = -x := by rat_ring
  rw [h1, h2]

private theorem q_neg_of_pos_mul_neg {a b : Q} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hnb : 0 < -b := q_pos_iff_neg_lt.mpr hb
  have h1 : 0 < a * (-b) := Q.mul_pos ha hnb
  rw [Q.mul_neg] at h1
  exact q_pos_iff_neg_lt.mp h1

theorem lorentzian_det_cm_pos (T : SqTable 4)
    (h : let (d1, d2, d3, d4) := leadingMinors4 (gramMat T); isLorentz31MinorsB d1 d2 d3 d4 = true) :
    0 < det (cmMat T) := by
  dsimp only [isLorentz31MinorsB, leadingMinors4] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd4 : det4 (gramMat T) < 0 := h.1.2
  rw [cayley_menger_d4 T, det_eq_det4 (gramMat T)]
  have hnd : 0 < -det4 (gramMat T) := q_pos_iff_neg_lt.mpr hd4
  have h16 : (0 : Q) < 16 := by decide
  have hmul := Q.mul_pos h16 hnd
  have heq : 16 * (-det4 (gramMat T)) = -(16 * det4 (gramMat T)) := by rat_ring
  rwa [heq] at hmul

private theorem q_not_lt_zero_and_lt_zero {x : Q} (hne : x ≠ 0) :
    (if -x < 0 then (1 : Nat) else 0) + (if x < 0 then 1 else 0) = 1 := by
  rcases Q.le_total x 0 with hle | hge
  · have hlt : x < 0 := Q.lt_of_le_of_ne hle hne
    have hpos : 0 < -x := q_pos_iff_neg_lt.mpr hlt
    have hn : ¬ (-x < 0) := Q.not_lt_of_le (Q.le_of_lt hpos)
    rw [if_neg hn, if_pos hlt]
  · have hpos : 0 < x := Q.pos_of_nonneg_of_ne_zero hge hne
    have hneg : -x < 0 := q_neg_iff_pos_neg.mpr hpos
    have hn : ¬ (x < 0) := Q.not_lt_of_le (Q.le_of_lt hpos)
    rw [if_pos hneg, if_neg hn]

theorem negateSqTable_swaps_31_and_13 (T : SqTable 4) :
    let mT := leadingMinors4 (gramMat T)
    let mN := leadingMinors4 (gramMat (negateSqTable T))
    isLorentz31MinorsB mT.1 mT.2.1 mT.2.2.1 mT.2.2.2 =
      isLorentz13MinorsB mN.1 mN.2.1 mN.2.2.1 mN.2.2.2 := by
  dsimp only [negateSqTable, leadingMinors4]
  rw [gramMat_scaleSqTable (-1) T]
  let G := gramMat T
  have h1 : matSmul (-1 : Q) G 0 0 = -G 0 0 := by dsimp [matSmul]; rat_ring
  have h2 : minor2Expr (matSmul (-1 : Q) G 0 0) (matSmul (-1 : Q) G 0 1)
                       (matSmul (-1 : Q) G 1 0) (matSmul (-1 : Q) G 1 1) =
            minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1) := by
    dsimp [matSmul, minor2Expr]; rat_ring
  have h3 : minor3Expr (matSmul (-1 : Q) G 0 0) (matSmul (-1 : Q) G 0 1) (matSmul (-1 : Q) G 0 2)
                       (matSmul (-1 : Q) G 1 0) (matSmul (-1 : Q) G 1 1) (matSmul (-1 : Q) G 1 2)
                       (matSmul (-1 : Q) G 2 0) (matSmul (-1 : Q) G 2 1) (matSmul (-1 : Q) G 2 2) =
            -(minor3Expr (G 0 0) (G 0 1) (G 0 2)
                         (G 1 0) (G 1 1) (G 1 2)
                         (G 2 0) (G 2 1) (G 2 2)) := by
    dsimp [matSmul, minor3Expr]; rat_ring
  have h4 : det4 (matSmul (-1 : Q) G) = det4 G := by
    rw [← det_eq_det4, det_matSmul, det_eq_det4]
    have hp : qPow (-1 : Q) 4 = 1 := by decide
    rw [hp, Q.one_mul]
  change isLorentz31MinorsB (G 0 0)
      (minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1))
      (minor3Expr (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2))
      (det4 G) =
    isLorentz13MinorsB (matSmul (-1 : Q) G 0 0)
      (minor2Expr (matSmul (-1 : Q) G 0 0) (matSmul (-1 : Q) G 0 1)
                  (matSmul (-1 : Q) G 1 0) (matSmul (-1 : Q) G 1 1))
      (minor3Expr (matSmul (-1 : Q) G 0 0) (matSmul (-1 : Q) G 0 1) (matSmul (-1 : Q) G 0 2)
                  (matSmul (-1 : Q) G 1 0) (matSmul (-1 : Q) G 1 1) (matSmul (-1 : Q) G 1 2)
                  (matSmul (-1 : Q) G 2 0) (matSmul (-1 : Q) G 2 1) (matSmul (-1 : Q) G 2 2))
      (det4 (matSmul (-1 : Q) G))
  rw [h4, h3, h2, h1]
  let d1 := G 0 0
  let d2 := minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1)
  let d3 := minor3Expr (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2)
  let d4 := det4 G
  change isLorentz31MinorsB d1 d2 d3 d4 = isLorentz13MinorsB (-d1) d2 (-d3) d4
  by_cases h1z : d1 = 0
  · simp [isLorentz31MinorsB, isLorentz13MinorsB, h1z, Q.neg_zero]
  · by_cases h2z : d2 = 0
    · simp [isLorentz31MinorsB, isLorentz13MinorsB, h2z]
    · by_cases h3z : d3 = 0
      · simp [isLorentz31MinorsB, isLorentz13MinorsB, h3z, Q.neg_zero]
      · by_cases h4lt : d4 < 0
        · have hn1 : -d1 ≠ 0 := fun h => h1z (by have := congrArg Neg.neg h; rwa [Q.neg_neg, Q.neg_zero] at this)
          have hn3 : -d3 ≠ 0 := fun h => h3z (by have := congrArg Neg.neg h; rwa [Q.neg_neg, Q.neg_zero] at this)
          have h4ne : d4 ≠ 0 := (Q.ne_of_gt h4lt).symm
          have h12ne : d1 * d2 ≠ 0 := Q.mul_ne_zero h1z h2z
          have h23ne : d2 * d3 ≠ 0 := Q.mul_ne_zero h2z h3z
          have h34ne : d3 * d4 ≠ 0 := Q.mul_ne_zero h3z h4ne
          have hmul12 : (-d1) * d2 = -(d1 * d2) := by rat_ring
          have hmul23 : d2 * (-d3) = -(d2 * d3) := by rat_ring
          have hmul34 : (-d3) * d4 = -(d3 * d4) := by rat_ring
          have hcnt : negSignChanges4 (-d1) d2 (-d3) d4 =
              4 - negSignChanges4 d1 d2 d3 d4 := by
            dsimp only [negSignChanges4]
            rw [hmul12, hmul23, hmul34]
            have s1 := q_not_lt_zero_and_lt_zero h1z
            have s2 := q_not_lt_zero_and_lt_zero h12ne
            have s3 := q_not_lt_zero_and_lt_zero h23ne
            have s4 := q_not_lt_zero_and_lt_zero h34ne
            omega
          have hdec : decide (negSignChanges4 (-d1) d2 (-d3) d4 = 3) =
              decide (negSignChanges4 d1 d2 d3 d4 = 1) := by
            rw [hcnt]
            by_cases hc : negSignChanges4 d1 d2 d3 d4 = 1
            · rw [decide_eq_true hc, hc]; decide
            · rw [decide_eq_false hc]; apply decide_eq_false; omega
          dsimp only [isLorentz31MinorsB, isLorentz13MinorsB]
          simp only [h1z, h2z, h3z, hn1, hn3, h4lt, ne_eq, not_false_eq_true, decide_true,
            Bool.true_and]
          exact hdec.symm
        · simp [isLorentz31MinorsB, isLorentz13MinorsB, h4lt]

private theorem find1x1Pivot4_smul (c : Q) (hc : c ≠ 0) (M : Mat 4 4) :
    ∀ active : List (Fin 4),
      find1x1Pivot4 (matSmul c M) active = find1x1Pivot4 M active := by
  intro active
  induction active with
  | nil => rfl
  | cons i rest ih =>
    dsimp [find1x1Pivot4]
    by_cases h : M i i = 0
    · have h1 : matSmul c M i i = 0 := by dsimp [matSmul]; rw [h, Q.mul_zero]
      rw [if_neg (by intro hz; exact hz h1), if_neg (by intro hz; exact hz h), ih]
    · have h1 : matSmul c M i i ≠ 0 := by dsimp [matSmul]; exact Q.mul_ne_zero hc h
      rw [if_pos h1, if_pos h]

private theorem find1x1Pivot4_spec (M : Mat 4 4) :
    ∀ (active : List (Fin 4)) (p : Fin 4),
      find1x1Pivot4 M active = some p → M p p ≠ 0 := by
  intro active
  induction active with
  | nil => intro p hp; cases hp
  | cons i rest ih =>
    intro p hp
    dsimp [find1x1Pivot4] at hp
    split at hp
    · cases hp; assumption
    · exact ih p hp

private theorem find2x2PairAux_smul (c : Q) (hc : c ≠ 0) (M : Mat 4 4) (i : Fin 4) :
    ∀ active : List (Fin 4),
      find2x2PairAux (matSmul c M) i active = find2x2PairAux M i active := by
  intro active
  induction active with
  | nil => rfl
  | cons j rest ih =>
    dsimp [find2x2PairAux]
    by_cases h : M i j = 0
    · have h1 : matSmul c M i j = 0 := by dsimp [matSmul]; rw [h, Q.mul_zero]
      rw [if_neg (by intro hz; exact hz h1), if_neg (by intro hz; exact hz h), ih]
    · have h1 : matSmul c M i j ≠ 0 := by dsimp [matSmul]; exact Q.mul_ne_zero hc h
      rw [if_pos h1, if_pos h]

private theorem find2x2Pivot4_smul (c : Q) (hc : c ≠ 0) (M : Mat 4 4) :
    ∀ active : List (Fin 4),
      find2x2Pivot4 (matSmul c M) active = find2x2Pivot4 M active := by
  intro active
  induction active with
  | nil => rfl
  | cons i rest ih =>
    dsimp [find2x2Pivot4]
    rw [find2x2PairAux_smul c hc M i rest, ih]

private theorem find2x2PairAux_spec (M : Mat 4 4) (i : Fin 4) :
    ∀ (active : List (Fin 4)) (p1 p2 : Fin 4),
      find2x2PairAux M i active = some (p1, p2) → M p1 p2 ≠ 0 := by
  intro active
  induction active with
  | nil => intro p1 p2 hp; cases hp
  | cons j rest ih =>
    intro p1 p2 hp
    dsimp [find2x2PairAux] at hp
    split at hp
    · cases hp; assumption
    · exact ih p1 p2 hp

private theorem find2x2Pivot4_spec (M : Mat 4 4) :
    ∀ (active : List (Fin 4)) (p1 p2 : Fin 4),
      find2x2Pivot4 M active = some (p1, p2) → M p1 p2 ≠ 0 := by
  intro active
  induction active with
  | nil => intro p1 p2 hp; cases hp
  | cons i rest ih =>
    intro p1 p2 hp
    dsimp [find2x2Pivot4] at hp
    match hpair : find2x2PairAux M i rest with
    | some pair =>
      rw [hpair] at hp
      cases hp
      exact find2x2PairAux_spec M i rest p1 p2 hpair
    | none =>
      rw [hpair] at hp
      exact ih p1 p2 hp

private theorem pivot1x1Mat4_smul (c : Q) (hc : c ≠ 0) (M : Mat 4 4) (p : Fin 4)
    (hp : M p p ≠ 0) :
    pivot1x1Mat4 (matSmul c M) p = matSmul c (pivot1x1Mat4 M p) := by
  funext r c'
  dsimp [pivot1x1Mat4, matSmul]
  split
  · rfl
  · have hden : c * M p p ≠ 0 := Q.mul_ne_zero hc hp
    have hdiv : ((c * M r p) * (c * M c' p)) / (c * M p p) =
        c * ((M r p * M c' p) / M p p) := by
      rw [Q.div_eq_iff hden]
      calc (c * M r p) * (c * M c' p)
        _ = (c * c) * (M r p * M c' p) := by rat_ring
        _ = (c * c) * (((M r p * M c' p) / M p p) * M p p) := by rw [Q.div_mul_cancel hp]
        _ = (c * ((M r p * M c' p) / M p p)) * (c * M p p) := by rat_ring
    rw [hdiv]
    rat_ring

private theorem pivot2x2Mat4_smul (c : Q) (hc : c ≠ 0) (M : Mat 4 4) (p1 p2 : Fin 4)
    (hoff : M p1 p2 ≠ 0) :
    pivot2x2Mat4 (matSmul c M) p1 p2 = matSmul c (pivot2x2Mat4 M p1 p2) := by
  funext r c'
  dsimp [pivot2x2Mat4, matSmul]
  split
  · rfl
  · have hden : c * M p1 p2 ≠ 0 := Q.mul_ne_zero hc hoff
    have hdiv : ((c * M r p1) * (c * M c' p2) + (c * M r p2) * (c * M c' p1)) / (c * M p1 p2) =
        c * ((M r p1 * M c' p2 + M r p2 * M c' p1) / M p1 p2) := by
      rw [Q.div_eq_iff hden]
      calc (c * M r p1) * (c * M c' p2) + (c * M r p2) * (c * M c' p1)
        _ = (c * c) * (M r p1 * M c' p2 + M r p2 * M c' p1) := by rat_ring
        _ = (c * c) * (((M r p1 * M c' p2 + M r p2 * M c' p1) / M p1 p2) * M p1 p2) := by
              rw [Q.div_mul_cancel hoff]
        _ = (c * ((M r p1 * M c' p2 + M r p2 * M c' p1) / M p1 p2)) * (c * M p1 p2) := by
              rat_ring
    rw [hdiv]
    rat_ring

private theorem sylvesterInertiaAux_neg :
    ∀ (fuel : Nat) (M : Mat 4 4) (active : List (Fin 4)) (nNeg nPos nZero : Nat),
      let r := sylvesterInertiaAux fuel M active nNeg nPos nZero
      sylvesterInertiaAux fuel (matSmul (-1) M) active nPos nNeg nZero = (r.2.1, r.1, r.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro M active nNeg nPos nZero
    rfl
  | succ fuel ih =>
    intro M active nNeg nPos nZero
    cases active with
    | nil => rfl
    | cons a rest =>
      dsimp only [sylvesterInertiaAux]
      have hneg1 : (-1 : Q) ≠ 0 := by decide
      rw [find1x1Pivot4_smul (-1) hneg1 M (a :: rest)]
      match h1 : find1x1Pivot4 M (a :: rest) with
      | some p =>
        dsimp only
        have hp : M p p ≠ 0 := find1x1Pivot4_spec M (a :: rest) p h1
        rw [pivot1x1Mat4_smul (-1) hneg1 M p hp]
        by_cases hlt : M p p < 0
        · rw [if_pos hlt]
          split
          · rename_i hlt'
            have hlt'' : -M p p < 0 := by
              change (-1 : Q) * M p p < 0 at hlt'
              have hmul : (-1 : Q) * M p p = -M p p := by rat_ring
              rwa [← hmul]
            have hpos : 0 < -M p p := q_pos_iff_neg_lt.mpr hlt
            exact False.elim (Q.not_lt_of_le (Q.le_of_lt hpos) hlt'')
          · exact ih (pivot1x1Mat4 M p) ((a :: rest).filter (fun x => x != p)) (nNeg + 1) nPos nZero
        · have hpos : 0 < M p p := by
            rcases Q.le_total (M p p) 0 with hle | hge
            · exact False.elim (hlt (Q.lt_of_le_of_ne hle hp))
            · exact Q.pos_of_nonneg_of_ne_zero hge hp
          have hneg : matSmul (-1) M p p < 0 := by
            dsimp [matSmul]
            have hmul : (-1 : Q) * M p p = -M p p := by rat_ring
            rw [hmul]
            exact q_neg_iff_pos_neg.mpr hpos
          rw [if_neg hlt]
          split
          · exact ih (pivot1x1Mat4 M p) ((a :: rest).filter (fun x => x != p)) nNeg (nPos + 1) nZero
          · rename_i hnot
            exact False.elim (hnot hneg)
      | none =>
        dsimp only
        rw [find2x2Pivot4_smul (-1) hneg1 M (a :: rest)]
        match h2 : find2x2Pivot4 M (a :: rest) with
        | some (p1, p2) =>
          dsimp only
          have hoff : M p1 p2 ≠ 0 := find2x2Pivot4_spec M (a :: rest) p1 p2 h2
          rw [pivot2x2Mat4_smul (-1) hneg1 M p1 p2 hoff]
          exact ih (pivot2x2Mat4 M p1 p2)
            ((a :: rest).filter (fun x => x != p1 && x != p2)) (nNeg + 1) (nPos + 1) nZero
        | none => rfl

theorem sylvesterInertia4_neg (G : Mat 4 4) :
    let r := sylvesterInertia4 G
    sylvesterInertia4 (matSmul (-1) G) = (r.2.1, r.1, r.2.2) :=
  sylvesterInertiaAux_neg 4 G [0, 1, 2, 3] 0 0 0

theorem isLorentzian31TableB_negate_eq_13 (T : SqTable 4) :
    isLorentzian31TableB T = isLorentzian13TableB (negateSqTable T) := by
  dsimp only [isLorentzian31TableB, isLorentzian13TableB, negateSqTable]
  rw [gramMat_scaleSqTable (-1) T]
  have hneg := sylvesterInertia4_neg (gramMat T)
  dsimp only at hneg
  rw [hneg]
  rcases sylvesterInertia4 (gramMat T) with ⟨nNeg, nPos, nZero⟩
  by_cases h : (nNeg, nPos, nZero) = (1, 3, 0)
  · cases h; decide
  · have h' : (nPos, nNeg, nZero) ≠ (3, 1, 0) := by
      intro heq
      apply h
      cases heq
      rfl
    rw [decide_eq_false h, decide_eq_false h']

theorem isLorentzian13TableB_negate_eq_31 (T : SqTable 4) :
    isLorentzian13TableB T = isLorentzian31TableB (negateSqTable T) := by
  dsimp only [isLorentzian13TableB, isLorentzian31TableB, negateSqTable]
  rw [gramMat_scaleSqTable (-1) T]
  have hneg := sylvesterInertia4_neg (gramMat T)
  dsimp only at hneg
  rw [hneg]
  rcases sylvesterInertia4 (gramMat T) with ⟨nNeg, nPos, nZero⟩
  by_cases h : (nNeg, nPos, nZero) = (3, 1, 0)
  · cases h; decide
  · have h' : (nPos, nNeg, nZero) ≠ (1, 3, 0) := by
      intro heq
      apply h
      cases heq
      rfl
    rw [decide_eq_false h, decide_eq_false h']

private theorem q_pos_mul_lt_zero_iff {c x : Q} (hc : 0 < c) : c * x < 0 ↔ x < 0 := by
  constructor
  · intro hcx
    rcases Q.le_total 0 x with hge | hle
    · have hnn : 0 ≤ c * x := Q.mul_nonneg (Q.le_of_lt hc) hge
      exact False.elim (Q.not_lt_of_le hnn hcx)
    · have hne : x ≠ 0 := by
        intro hx
        rw [hx, Q.mul_zero] at hcx
        exact Q.lt_irrefl 0 hcx
      exact Q.lt_of_le_of_ne hle hne
  · intro hx
    exact q_neg_of_pos_mul_neg hc hx

private theorem minor3Expr_smul (c a00 a01 a02 a10 a11 a12 a20 a21 a22 : Q) :
    minor3Expr (c * a00) (c * a01) (c * a02)
               (c * a10) (c * a11) (c * a12)
               (c * a20) (c * a21) (c * a22) =
    (c * c * c) * minor3Expr a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  dsimp [minor3Expr]
  have m1 : (c * a11) * (c * a22) - (c * a21) * (c * a12) = (c * c) * (a11 * a22 - a21 * a12) := by rat_ring
  have m2 : (c * a01) * (c * a22) - (c * a21) * (c * a02) = (c * c) * (a01 * a22 - a21 * a02) := by rat_ring
  have m3 : (c * a01) * (c * a12) - (c * a11) * (c * a02) = (c * c) * (a01 * a12 - a11 * a02) := by rat_ring
  rw [m1, m2, m3]
  have f3 : ∀ x y z : Q,
      (c * a00) * ((c * c) * x) - (c * a10) * ((c * c) * y) + (c * a20) * ((c * c) * z) =
      (c * c * c) * (a00 * x - a10 * y + a20 * z) := by
    intro x y z
    have h3 : ∀ u v : Q, (c * u) * ((c * c) * v) = (c * c * c) * (u * v) := by
      intro u v
      rw [Q.mul_assoc c u _, Q.mul_left_comm u (c * c) v,
          ← Q.mul_assoc c (c * c) _, ← Q.mul_assoc c c c]
    rw [h3 a00 x, h3 a10 y, h3 a20 z, Q.mul_add, Q.mul_sub]
  exact f3 _ _ _

theorem scaleSqTable_preserves_causal_and_31 {d : Nat} (lam : Q) (hlam : 0 < lam) (T : SqTable d) :
    (∀ i j, classifyEdge (scaleSqTable lam T) i j = classifyEdge T i j) ∧
    (∀ (h4 : d = 4),
      let T' := h4 ▸ T
      let mT := leadingMinors4 (gramMat T')
      let mS := leadingMinors4 (gramMat (scaleSqTable lam T'))
      isLorentz31MinorsB mS.1 mS.2.1 mS.2.2.1 mS.2.2.2 =
        isLorentz31MinorsB mT.1 mT.2.1 mT.2.2.1 mT.2.2.2) := by
  have hlam_ne : lam ≠ 0 := (Q.ne_of_gt hlam)
  have hlam2 : 0 < lam * lam := Q.mul_pos hlam hlam
  have hlam3 : 0 < lam * lam * lam := Q.mul_pos hlam2 hlam
  have hlam4 : 0 < lam * lam * lam * lam := Q.mul_pos hlam3 hlam
  have hlam5 : 0 < lam * lam * lam * lam * lam := Q.mul_pos hlam4 hlam
  constructor
  · intro i j
    dsimp [classifyEdge, scaleSqTable]
    have hlt : lam * T.s i j < 0 ↔ T.s i j < 0 := q_pos_mul_lt_zero_iff hlam
    have heq : lam * T.s i j = 0 ↔ T.s i j = 0 := by
      constructor
      · intro h; exact (Q.mul_eq_zero.mp h).resolve_left hlam_ne
      · intro h; rw [h, Q.mul_zero]
    by_cases h1 : T.s i j < 0
    · have h1' := hlt.mpr h1
      simp [h1, h1']
    · have h1' : ¬ (lam * T.s i j < 0) := fun h => h1 (hlt.mp h)
      by_cases h2 : T.s i j = 0
      · have h2' := heq.mpr h2
        rw [if_neg h1, if_neg h1', if_pos h2, if_pos h2']
      · have h2' : lam * T.s i j ≠ 0 := fun h => h2 (heq.mp h)
        rw [if_neg h1, if_neg h1', if_neg h2, if_neg h2']
  · intro h4
    subst h4
    dsimp only [leadingMinors4]
    rw [gramMat_scaleSqTable lam T]
    let G := gramMat T
    let d1 := G 0 0
    let d2 := minor2Expr (G 0 0) (G 0 1) (G 1 0) (G 1 1)
    let d3 := minor3Expr (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2)
    let d4 := det4 G
    have s1 : matSmul lam G 0 0 = lam * d1 := rfl
    have s2 : minor2Expr (matSmul lam G 0 0) (matSmul lam G 0 1)
                         (matSmul lam G 1 0) (matSmul lam G 1 1) = (lam * lam) * d2 := by
      dsimp [matSmul, minor2Expr, d2]; rat_ring
    have s3 : minor3Expr (matSmul lam G 0 0) (matSmul lam G 0 1) (matSmul lam G 0 2)
                         (matSmul lam G 1 0) (matSmul lam G 1 1) (matSmul lam G 1 2)
                         (matSmul lam G 2 0) (matSmul lam G 2 1) (matSmul lam G 2 2) =
              (lam * lam * lam) * d3 :=
      minor3Expr_smul lam (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2)
    have s4 : det4 (matSmul lam G) = (lam * lam * lam * lam) * d4 := by
      rw [← det_eq_det4, det_matSmul, det_eq_det4]
      change (lam * (lam * (lam * (lam * 1)))) * d4 = (lam * lam * lam * lam) * d4
      rat_ring
    change isLorentz31MinorsB (matSmul lam G 0 0)
        (minor2Expr (matSmul lam G 0 0) (matSmul lam G 0 1)
                    (matSmul lam G 1 0) (matSmul lam G 1 1))
        (minor3Expr (matSmul lam G 0 0) (matSmul lam G 0 1) (matSmul lam G 0 2)
                    (matSmul lam G 1 0) (matSmul lam G 1 1) (matSmul lam G 1 2)
                    (matSmul lam G 2 0) (matSmul lam G 2 1) (matSmul lam G 2 2))
        (det4 (matSmul lam G)) =
      isLorentz31MinorsB d1 d2 d3 d4
    rw [s4, s3, s2, s1]
    have n1 : (lam * d1 ≠ 0) ↔ (d1 ≠ 0) := by
      constructor
      · intro h h0; apply h; rw [h0, Q.mul_zero]
      · intro h; exact Q.mul_ne_zero hlam_ne h
    have n2 : ((lam * lam) * d2 ≠ 0) ↔ (d2 ≠ 0) := by
      constructor
      · intro h h0; apply h; rw [h0, Q.mul_zero]
      · intro h; exact Q.mul_ne_zero (Q.ne_of_gt hlam2) h
    have n3 : ((lam * lam * lam) * d3 ≠ 0) ↔ (d3 ≠ 0) := by
      constructor
      · intro h h0; apply h; rw [h0, Q.mul_zero]
      · intro h; exact Q.mul_ne_zero (Q.ne_of_gt hlam3) h
    have lt4 : ((lam * lam * lam * lam) * d4 < 0) ↔ (d4 < 0) := q_pos_mul_lt_zero_iff hlam4
    have sc1 : (lam * d1 < 0) ↔ (d1 < 0) := q_pos_mul_lt_zero_iff hlam
    have sc12 : ((lam * d1) * ((lam * lam) * d2) < 0) ↔ (d1 * d2 < 0) := by
      have heq : (lam * d1) * ((lam * lam) * d2) = (lam * lam * lam) * (d1 * d2) := by rat_ring
      rw [heq]; exact q_pos_mul_lt_zero_iff hlam3
    have sc23 : (((lam * lam) * d2) * ((lam * lam * lam) * d3) < 0) ↔ (d2 * d3 < 0) := by
      have heq : ((lam * lam) * d2) * ((lam * lam * lam) * d3) =
          (lam * lam * lam * lam * lam) * (d2 * d3) := by rat_ring
      rw [heq]; exact q_pos_mul_lt_zero_iff hlam5
    have sc34 : (((lam * lam * lam) * d3) * ((lam * lam * lam * lam) * d4) < 0) ↔ (d3 * d4 < 0) := by
      have heq : ((lam * lam * lam) * d3) * ((lam * lam * lam * lam) * d4) =
          ((lam * lam * lam) * (lam * lam * lam * lam)) * (d3 * d4) := by rat_ring
      rw [heq]
      exact q_pos_mul_lt_zero_iff (Q.mul_pos hlam3 hlam4)
    have e1 : decide (lam * d1 ≠ 0) = decide (d1 ≠ 0) := by
      by_cases h : d1 ≠ 0 <;> simp [n1, h]
    have e2 : decide ((lam * lam) * d2 ≠ 0) = decide (d2 ≠ 0) := by
      by_cases h : d2 ≠ 0 <;> simp [n2, h]
    have e3 : decide ((lam * lam * lam) * d3 ≠ 0) = decide (d3 ≠ 0) := by
      by_cases h : d3 ≠ 0 <;> simp [n3, h]
    have e4 : decide ((lam * lam * lam * lam) * d4 < 0) = decide (d4 < 0) := by
      by_cases h : d4 < 0 <;> simp [lt4, h]
    have e5 : (if lam * d1 < 0 then (1 : Nat) else 0) = (if d1 < 0 then 1 else 0) := by
      by_cases h : d1 < 0 <;> simp [sc1, h]
    have e6 : (if (lam * d1) * ((lam * lam) * d2) < 0 then (1 : Nat) else 0) =
        (if d1 * d2 < 0 then 1 else 0) := by
      by_cases h : d1 * d2 < 0 <;> simp [sc12, h]
    have e7 : (if ((lam * lam) * d2) * ((lam * lam * lam) * d3) < 0 then (1 : Nat) else 0) =
        (if d2 * d3 < 0 then 1 else 0) := by
      by_cases h : d2 * d3 < 0 <;> simp [sc23, h]
    have e8 : (if ((lam * lam * lam) * d3) * ((lam * lam * lam * lam) * d4) < 0 then (1 : Nat) else 0) =
        (if d3 * d4 < 0 then 1 else 0) := by
      by_cases h : d3 * d4 < 0 <;> simp [sc34, h]
    have hcnt : negSignChanges4 (lam * d1) ((lam * lam) * d2)
        ((lam * lam * lam) * d3) ((lam * lam * lam * lam) * d4) =
        negSignChanges4 d1 d2 d3 d4 := by
      dsimp only [negSignChanges4]; rw [e5, e6, e7, e8]
    have e_cnt : decide (negSignChanges4 (lam * d1) ((lam * lam) * d2)
        ((lam * lam * lam) * d3) ((lam * lam * lam * lam) * d4) = 1) =
        decide (negSignChanges4 d1 d2 d3 d4 = 1) := by
      rw [hcnt]
    dsimp only [isLorentz31MinorsB]
    rw [e1, e2, e3, e4, e_cnt]

private theorem sylvesterInertiaAux_pos_smul (lam : Q) (hlam : 0 < lam) :
    ∀ (fuel : Nat) (M : Mat 4 4) (active : List (Fin 4)) (nNeg nPos nZero : Nat),
      sylvesterInertiaAux fuel (matSmul lam M) active nNeg nPos nZero =
        sylvesterInertiaAux fuel M active nNeg nPos nZero := by
  have hne : lam ≠ 0 := Q.ne_of_gt hlam
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro M active nNeg nPos nZero
    cases active with
    | nil => rfl
    | cons a rest =>
      dsimp only [sylvesterInertiaAux]
      rw [find1x1Pivot4_smul lam hne M (a :: rest)]
      match h1 : find1x1Pivot4 M (a :: rest) with
      | some p =>
        dsimp only
        have hp : M p p ≠ 0 := find1x1Pivot4_spec M (a :: rest) p h1
        rw [pivot1x1Mat4_smul lam hne M p hp]
        have hlt_iff : matSmul lam M p p < 0 ↔ M p p < 0 := q_pos_mul_lt_zero_iff hlam
        by_cases hlt : M p p < 0
        · rw [if_pos hlt]
          split
          · exact ih (pivot1x1Mat4 M p) ((a :: rest).filter (fun x => x != p)) (nNeg + 1) nPos nZero
          · rename_i hnot
            exact False.elim (hnot (hlt_iff.mpr hlt))
        · rw [if_neg hlt]
          split
          · rename_i hlt'
            exact False.elim (hlt (hlt_iff.mp hlt'))
          · exact ih (pivot1x1Mat4 M p) ((a :: rest).filter (fun x => x != p)) nNeg (nPos + 1) nZero
      | none =>
        dsimp only
        rw [find2x2Pivot4_smul lam hne M (a :: rest)]
        match h2 : find2x2Pivot4 M (a :: rest) with
        | some (p1, p2) =>
          dsimp only
          have hoff : M p1 p2 ≠ 0 := find2x2Pivot4_spec M (a :: rest) p1 p2 h2
          rw [pivot2x2Mat4_smul lam hne M p1 p2 hoff]
          exact ih (pivot2x2Mat4 M p1 p2)
            ((a :: rest).filter (fun x => x != p1 && x != p2)) (nNeg + 1) (nPos + 1) nZero
        | none => rfl

theorem sylvesterInertia4_pos_smul (lam : Q) (hlam : 0 < lam) (G : Mat 4 4) :
    sylvesterInertia4 (matSmul lam G) = sylvesterInertia4 G :=
  sylvesterInertiaAux_pos_smul lam hlam 4 G [0, 1, 2, 3] 0 0 0

theorem scaleSqTable_preserves_31TableB (lam : Q) (hlam : 0 < lam) (T : SqTable 4) :
    isLorentzian31TableB (scaleSqTable lam T) = isLorentzian31TableB T := by
  dsimp only [isLorentzian31TableB]
  rw [gramMat_scaleSqTable lam T, sylvesterInertia4_pos_smul lam hlam (gramMat T)]

theorem scaleSqTable_preserves_13TableB (lam : Q) (hlam : 0 < lam) (T : SqTable 4) :
    isLorentzian13TableB (scaleSqTable lam T) = isLorentzian13TableB T := by
  dsimp only [isLorentzian13TableB]
  rw [gramMat_scaleSqTable lam T, sylvesterInertia4_pos_smul lam hlam (gramMat T)]

/-! ## 4. `So13Q`, `planeBoost03`, Schur Normal Boost & Cyclic Star Holonomy -/

def eta31 : Mat 4 4 :=
  fun i j => if i = j then (if i.val = 0 then -1 else 1) else 0

theorem eta31_sq : matMul eta31 eta31 = idMat 4 := by
  decide

theorem eta31_transpose : transpose eta31 = eta31 := by
  decide

def trace4 (M : Mat 4 4) : Q :=
  sumFin (fun i : Fin 4 => M i i)

theorem trace4_mul_comm (A B : Mat 4 4) : trace4 (matMul A B) = trace4 (matMul B A) := by
  dsimp [trace4, matMul]
  rw [sumFin_comm]
  apply sumFin_congr
  intro k
  apply sumFin_congr
  intro i
  exact Q.mul_comm (A i k) (B k i)

/-- Proper Lorentz group `SO(1, 3; Q)` preserving `η₃₁ = diag(-1, 1, 1, 1)` with `det4 = 1`. -/
structure So13Q where
  m : Mat 4 4
  isoLeft : matMul (matMul (transpose m) eta31) m = eta31
  isoRight : matMul (matMul m eta31) (transpose m) = eta31
  det1 : det4 m = 1

theorem So13Q.ext {A B : So13Q} (h : A.m = B.m) : A = B := by
  cases A; cases B; simp only [So13Q.mk.injEq]; exact h

instance : DecidableEq So13Q := fun A B =>
  if h : A.m = B.m then isTrue (So13Q.ext h)
  else isFalse (fun heq => h (congrArg So13Q.m heq))

def So13Q.id : So13Q where
  m := idMat 4
  isoLeft := by decide
  isoRight := by decide
  det1 := by decide

def So13Q.mul (A B : So13Q) : So13Q where
  m := matMul A.m B.m
  isoLeft := by
    rw [transpose_mul]
    calc matMul (matMul (matMul (transpose B.m) (transpose A.m)) eta31) (matMul A.m B.m)
      _ = matMul (transpose B.m) (matMul (matMul (matMul (transpose A.m) eta31) A.m) B.m) := by
            simp only [matMul_assoc]
      _ = matMul (transpose B.m) (matMul eta31 B.m) := by rw [A.isoLeft]
      _ = matMul (matMul (transpose B.m) eta31) B.m := by simp only [matMul_assoc]
      _ = eta31 := B.isoLeft
  isoRight := by
    rw [transpose_mul]
    calc matMul (matMul (matMul A.m B.m) eta31) (matMul (transpose B.m) (transpose A.m))
      _ = matMul A.m (matMul (matMul (matMul B.m eta31) (transpose B.m)) (transpose A.m)) := by
            simp only [matMul_assoc]
      _ = matMul A.m (matMul eta31 (transpose A.m)) := by rw [B.isoRight]
      _ = matMul (matMul A.m eta31) (transpose A.m) := by simp only [matMul_assoc]
      _ = eta31 := A.isoRight
  det1 := by
    rw [← det_eq_det4, det_mul, det_eq_det4, det_eq_det4, A.det1, B.det1, Q.one_mul]

def So13Q.inv (A : So13Q) : So13Q where
  m := matMul (matMul eta31 (transpose A.m)) eta31
  isoLeft := by
    have htr : transpose (matMul (matMul eta31 (transpose A.m)) eta31) =
        matMul (matMul eta31 A.m) eta31 := by
      rw [transpose_mul, transpose_mul, eta31_transpose, transpose_transpose, matMul_assoc]
    rw [htr]
    calc matMul (matMul (matMul (matMul eta31 A.m) eta31) eta31)
                (matMul (matMul eta31 (transpose A.m)) eta31)
      _ = matMul (matMul (matMul eta31 A.m) (matMul eta31 eta31))
                (matMul (matMul eta31 (transpose A.m)) eta31) := by simp only [matMul_assoc]
      _ = matMul (matMul eta31 A.m) (matMul (matMul eta31 (transpose A.m)) eta31) := by
            rw [eta31_sq, matMul_id_right]
      _ = matMul eta31 (matMul (matMul (matMul A.m eta31) (transpose A.m)) eta31) := by
            simp only [matMul_assoc]
      _ = matMul eta31 (matMul eta31 eta31) := by rw [A.isoRight]
      _ = eta31 := by rw [eta31_sq, matMul_id_right]
  isoRight := by
    have htr : transpose (matMul (matMul eta31 (transpose A.m)) eta31) =
        matMul (matMul eta31 A.m) eta31 := by
      rw [transpose_mul, transpose_mul, eta31_transpose, transpose_transpose, matMul_assoc]
    rw [htr]
    calc matMul (matMul (matMul (matMul eta31 (transpose A.m)) eta31) eta31)
                (matMul (matMul eta31 A.m) eta31)
      _ = matMul (matMul (matMul eta31 (transpose A.m)) (matMul eta31 eta31))
                (matMul (matMul eta31 A.m) eta31) := by simp only [matMul_assoc]
      _ = matMul (matMul eta31 (transpose A.m)) (matMul (matMul eta31 A.m) eta31) := by
            rw [eta31_sq, matMul_id_right]
      _ = matMul eta31 (matMul (matMul (matMul (transpose A.m) eta31) A.m) eta31) := by
            simp only [matMul_assoc]
      _ = matMul eta31 (matMul eta31 eta31) := by rw [A.isoLeft]
      _ = eta31 := by rw [eta31_sq, matMul_id_right]
  det1 := by
    have hdetEta : det eta31 = -1 := by decide
    have hinvMul : matMul (matMul (matMul eta31 (transpose A.m)) eta31) A.m = idMat 4 := by
      calc matMul (matMul (matMul eta31 (transpose A.m)) eta31) A.m
        _ = matMul eta31 (matMul (matMul (transpose A.m) eta31) A.m) := by
              simp only [matMul_assoc]
        _ = matMul eta31 eta31 := by rw [A.isoLeft]
        _ = idMat 4 := eta31_sq
    have hmul : det (matMul (matMul eta31 (transpose A.m)) eta31) * det A.m = 1 := by
      rw [← det_mul, hinvMul, det_matId]
    rw [det_eq_det4 A.m, A.det1, Q.mul_one] at hmul
    rw [← det_eq_det4]
    exact hmul

theorem So13Q.inv_mul (A : So13Q) : So13Q.mul A.inv A = So13Q.id := by
  apply So13Q.ext
  change matMul (matMul (matMul eta31 (transpose A.m)) eta31) A.m = idMat 4
  calc matMul (matMul (matMul eta31 (transpose A.m)) eta31) A.m
    _ = matMul eta31 (matMul (matMul (transpose A.m) eta31) A.m) := by simp only [matMul_assoc]
    _ = matMul eta31 eta31 := by rw [A.isoLeft]
    _ = idMat 4 := eta31_sq

theorem So13Q.mul_inv (A : So13Q) : So13Q.mul A A.inv = So13Q.id := by
  apply So13Q.ext
  change matMul A.m (matMul (matMul eta31 (transpose A.m)) eta31) = idMat 4
  calc matMul A.m (matMul (matMul eta31 (transpose A.m)) eta31)
    _ = matMul (matMul (matMul A.m eta31) (transpose A.m)) eta31 := by simp only [matMul_assoc]
    _ = matMul eta31 eta31 := by rw [A.isoRight]
    _ = idMat 4 := eta31_sq

def So13Q.conj (G R : So13Q) : So13Q :=
  So13Q.mul (So13Q.mul G R) G.inv

theorem So13Q.mul_assoc (A B C : So13Q) :
    So13Q.mul (So13Q.mul A B) C = So13Q.mul A (So13Q.mul B C) :=
  So13Q.ext (matMul_assoc A.m B.m C.m)

theorem So13Q.id_mul (A : So13Q) : So13Q.mul So13Q.id A = A :=
  So13Q.ext (matMul_id_left A.m)

theorem So13Q.mul_id (A : So13Q) : So13Q.mul A So13Q.id = A :=
  So13Q.ext (matMul_id_right A.m)

theorem So13Q.trace_conj (G R : So13Q) :
    trace4 (So13Q.conj G R).m = trace4 R.m := by
  change trace4 (matMul (matMul G.m R.m) G.inv.m) = trace4 R.m
  rw [trace4_mul_comm, ← matMul_assoc]
  have hinv : matMul G.inv.m G.m = idMat 4 := congrArg So13Q.m (So13Q.inv_mul G)
  rw [hinv, matMul_id_left]

theorem So13Q.conj_ne_id_of_ne_id (G R : So13Q) (hR : R ≠ So13Q.id) :
    So13Q.conj G R ≠ So13Q.id := by
  intro hEq
  apply hR
  calc R
    _ = So13Q.mul So13Q.id (So13Q.mul R So13Q.id) := by rw [So13Q.id_mul, So13Q.mul_id]
    _ = So13Q.mul (So13Q.mul G.inv G) (So13Q.mul R (So13Q.mul G.inv G)) := by
          rw [So13Q.inv_mul]
    _ = So13Q.mul G.inv (So13Q.mul (So13Q.conj G R) G) := by
          simp only [So13Q.conj, So13Q.mul_assoc]
    _ = So13Q.mul G.inv (So13Q.mul So13Q.id G) := by rw [hEq]
    _ = So13Q.id := by rw [So13Q.id_mul, So13Q.inv_mul]

/-- Hyperbolic normalization `a^2 - b^2 = 1`. -/
def NormalizedBoost (a b : Q) : Prop := a * a - b * b = 1

/-- Rational Doppler factor `k = a + b`. -/
def doppler (a b : Q) : Q := a + b

theorem normalized_compose {a b c d : Q}
    (hab : NormalizedBoost a b) (hcd : NormalizedBoost c d) :
    NormalizedBoost (a * c + b * d) (a * d + b * c) := by
  unfold NormalizedBoost at *
  calc (a * c + b * d) * (a * c + b * d) - (a * d + b * c) * (a * d + b * c)
    _ = (a * a - b * b) * (c * c - d * d) := by rat_ring
    _ = 1 * 1 := by rw [hab, hcd]
    _ = 1 := Q.one_mul 1

theorem doppler_compose (a b c d : Q) :
    doppler (a * c + b * d) (a * d + b * c) = doppler a b * doppler c d := by
  dsimp [doppler]
  rat_ring

private def boostMat03 (a b : Q) : Mat 4 4 :=
  fun i j =>
    if i = 0 then (if j = 0 then a else if j = 3 then b else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else if i = 2 then (if j = 2 then 1 else 0)
    else (if j = 0 then b else if j = 3 then a else 0)

private theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, hv⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem boostMat03_isoLeft (a b : Q) (hab : NormalizedBoost a b) :
    matMul (matMul (transpose (boostMat03 a b)) eta31) (boostMat03 a b) = eta31 := by
  have h0v : (0 : Fin 4).val = 0 := rfl
  have h1v : (1 : Fin 4).val = 1 := rfl
  have h2v : (2 : Fin 4).val = 2 := rfl
  have h3v : (3 : Fin 4).val = 3 := rfl
  have h1ne : (1 : Nat) ≠ 0 := by decide
  have h2ne : (2 : Nat) ≠ 0 := by decide
  have h3ne : (3 : Nat) ≠ 0 := by decide
  funext i j
  dsimp [matMul, transpose, boostMat03, eta31]
  simp only [sumFin4_expand]
  unfold NormalizedBoost at hab
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h0v, h1v, h2v, h3v,
       h1ne, h2ne, h3ne];
     try rat_ring)
  · rw [← Q.sub_eq_add_neg]; calc b * b - a * a = -(a * a - b * b) := by rat_ring
      _ = -1 := by rw [hab]
  · rw [← Q.sub_eq_add_neg, hab]

private theorem boostMat03_transpose (a b : Q) :
    transpose (boostMat03 a b) = boostMat03 a b := by
  funext i j
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> rfl

private theorem boostMat03_det1 (a b : Q) (hab : NormalizedBoost a b) :
    det4 (boostMat03 a b) = 1 := by
  have b00 : boostMat03 a b 0 0 = a := rfl
  have b01 : boostMat03 a b 0 1 = 0 := rfl
  have b02 : boostMat03 a b 0 2 = 0 := rfl
  have b03 : boostMat03 a b 0 3 = b := rfl
  have b10 : boostMat03 a b 1 0 = 0 := rfl
  have b11 : boostMat03 a b 1 1 = 1 := rfl
  have b12 : boostMat03 a b 1 2 = 0 := rfl
  have b13 : boostMat03 a b 1 3 = 0 := rfl
  have b20 : boostMat03 a b 2 0 = 0 := rfl
  have b21 : boostMat03 a b 2 1 = 0 := rfl
  have b22 : boostMat03 a b 2 2 = 1 := rfl
  have b23 : boostMat03 a b 2 3 = 0 := rfl
  have b30 : boostMat03 a b 3 0 = b := rfl
  have b31 : boostMat03 a b 3 1 = 0 := rfl
  have b32 : boostMat03 a b 3 2 = 0 := rfl
  have b33 : boostMat03 a b 3 3 = a := rfl
  dsimp [det4]
  rw [b00, b01, b02, b03, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]
  unfold NormalizedBoost at hab
  simp only [Q.zero_mul, Q.mul_zero, Q.one_mul, Q.sub_eq_add_neg, Q.neg_zero,
    Q.neg_neg, Q.add_zero, Q.zero_add]
  rw [← Q.sub_eq_add_neg, hab]

/-- Pure boost in the `(0, 3)` plane orthogonal to the spatial hinge plane `(1, 2)`. -/
def planeBoost03 (a b : Q) (hab : NormalizedBoost a b) : So13Q where
  m := boostMat03 a b
  isoLeft := boostMat03_isoLeft a b hab
  isoRight := by
    have hL := boostMat03_isoLeft a b hab
    rw [boostMat03_transpose] at hL ⊢
    exact hL
  det1 := boostMat03_det1 a b hab

theorem planeBoost03_id : planeBoost03 1 0 (by unfold NormalizedBoost; rat_ring) = So13Q.id := by
  apply So13Q.ext
  funext i j
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> rfl

theorem planeBoost03_mul (a b c d : Q) (hab : NormalizedBoost a b) (hcd : NormalizedBoost c d) :
    So13Q.mul (planeBoost03 a b hab) (planeBoost03 c d hcd) =
      planeBoost03 (a * c + b * d) (a * d + b * c) (normalized_compose hab hcd) := by
  apply So13Q.ext
  funext i j
  dsimp [So13Q.mul, planeBoost03, matMul, boostMat03]
  simp only [sumFin4_expand]
  revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rat_ring)

/-- Schur-complement normal `2 × 2` Gram entry at `(i, j)` across tangent hinge `[0, 1, 2]`. -/
def schurNormalEntry (T : SqTable 4) (i j : Fin 2) : Q :=
  let G := gramMat T
  let g00 := G 0 0
  let g01 := G 0 1
  let g11 := G 1 1
  let detT := g00 * g11 - g01 * g01
  let r : Fin 4 := if i = 0 then 2 else 3
  let c : Fin 4 := if j = 0 then 2 else 3
  let ur := G 0 r
  let vr := G 1 r
  let uc := G 0 c
  let vc := G 1 c
  G r c - (ur * (uc * g11 - vc * g01) + vr * (g00 * vc - g01 * uc)) / detT

theorem schurNormalEntry_scale (lam : Q) (hlam : lam ≠ 0) (T : SqTable 4) (i j : Fin 2) :
    schurNormalEntry (scaleSqTable lam T) i j = lam * schurNormalEntry T i j := by
  dsimp only [schurNormalEntry]
  rw [gramMat_scaleSqTable lam T]
  let G := gramMat T
  let g00 := G 0 0
  let g01 := G 0 1
  let g11 := G 1 1
  let detT := g00 * g11 - g01 * g01
  let r : Fin 4 := if i = 0 then 2 else 3
  let c : Fin 4 := if j = 0 then 2 else 3
  let ur := G 0 r
  let vr := G 1 r
  let uc := G 0 c
  let vc := G 1 c
  let num := ur * (uc * g11 - vc * g01) + vr * (g00 * vc - g01 * uc)
  change matSmul lam G r c -
      (matSmul lam G 0 r * (matSmul lam G 0 c * matSmul lam G 1 1 -
         matSmul lam G 1 c * matSmul lam G 0 1) +
       matSmul lam G 1 r * (matSmul lam G 0 0 * matSmul lam G 1 c -
         matSmul lam G 0 1 * matSmul lam G 0 c)) /
      (matSmul lam G 0 0 * matSmul lam G 1 1 - matSmul lam G 0 1 * matSmul lam G 0 1) =
    lam * (G r c - num / detT)
  dsimp only [matSmul]
  have hdet : (lam * g00) * (lam * g11) - (lam * g01) * (lam * g01) = (lam * lam) * detT := by
    dsimp [detT]; rat_ring
  have hnum : (lam * ur) * ((lam * uc) * (lam * g11) - (lam * vc) * (lam * g01)) +
      (lam * vr) * ((lam * g00) * (lam * vc) - (lam * g01) * (lam * uc)) =
      (lam * lam * lam) * num := by
    have p1 : (lam * uc) * (lam * g11) - (lam * vc) * (lam * g01) =
        (lam * lam) * (uc * g11 - vc * g01) := by rat_ring
    have p2 : (lam * g00) * (lam * vc) - (lam * g01) * (lam * uc) =
        (lam * lam) * (g00 * vc - g01 * uc) := by rat_ring
    have p3 : ∀ x y : Q, (lam * ur) * ((lam * lam) * x) + (lam * vr) * ((lam * lam) * y) =
        (lam * lam * lam) * (ur * x + vr * y) := by
      intro x y; rat_ring
    rw [p1, p2]
    exact p3 (uc * g11 - vc * g01) (g00 * vc - g01 * uc)
  rw [show (lam * G 0 r * (lam * G 0 c * (lam * G 1 1) - lam * G 1 c * (lam * G 0 1)) +
      lam * G 1 r * (lam * G 0 0 * (lam * G 1 c) - lam * G 0 1 * (lam * G 0 c))) =
      (lam * lam * lam) * num from hnum]
  rw [show lam * G 0 0 * (lam * G 1 1) - lam * G 0 1 * (lam * G 0 1) = (lam * lam) * detT from hdet]
  by_cases hd : detT = 0
  · rw [hd, Q.mul_zero, Q.div_def _ 0, Q.inv_zero, Q.mul_zero, Q.div_def _ 0, Q.inv_zero,
      Q.mul_zero, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero,
      Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  · have hdiv : ((lam * lam * lam) * num) / ((lam * lam) * detT) = lam * (num / detT) := by
      rw [Q.div_eq_iff (Q.mul_ne_zero (Q.mul_ne_zero hlam hlam) hd)]
      calc (lam * lam * lam) * num
        _ = (lam * lam * lam) * ((num / detT) * detT) := by rw [Q.div_mul_cancel hd]
        _ = (lam * (num / detT)) * ((lam * lam) * detT) := by
            rw [Q.mul_assoc lam (num / detT) _, Q.mul_left_comm (num / detT) (lam * lam) detT,
                ← Q.mul_assoc lam (lam * lam) _, ← Q.mul_assoc lam lam lam]
    rw [hdiv]
    exact (Q.mul_sub lam (G r c) (num / detT)).symm

theorem schurNormalRatio_scale_invariant (lam : Q) (hlam : 0 < lam) (T : SqTable 4)
    (haa : schurNormalEntry T 0 0 ≠ 0) (hbb : schurNormalEntry T 1 1 ≠ 0) :
    let T' := scaleSqTable lam T
    (schurNormalEntry T' 0 1 * schurNormalEntry T' 0 1) /
      (schurNormalEntry T' 0 0 * schurNormalEntry T' 1 1) =
    (schurNormalEntry T 0 1 * schurNormalEntry T 0 1) /
      (schurNormalEntry T 0 0 * schurNormalEntry T 1 1) := by
  have hne : lam ≠ 0 := Q.ne_of_gt hlam
  dsimp only
  rw [schurNormalEntry_scale lam hne T 0 1,
      schurNormalEntry_scale lam hne T 0 0,
      schurNormalEntry_scale lam hne T 1 1]
  have hden : (lam * schurNormalEntry T 0 0) * (lam * schurNormalEntry T 1 1) ≠ 0 :=
    Q.mul_ne_zero (Q.mul_ne_zero hne haa) (Q.mul_ne_zero hne hbb)
  have hden0 : schurNormalEntry T 0 0 * schurNormalEntry T 1 1 ≠ 0 := Q.mul_ne_zero haa hbb
  rw [Q.div_eq_iff hden]
  have hlhs : (schurNormalEntry T 0 1 * schurNormalEntry T 0 1) /
        (schurNormalEntry T 0 0 * schurNormalEntry T 1 1) *
        (lam * schurNormalEntry T 0 0 * (lam * schurNormalEntry T 1 1)) =
      (lam * lam) * (((schurNormalEntry T 0 1 * schurNormalEntry T 0 1) /
        (schurNormalEntry T 0 0 * schurNormalEntry T 1 1)) *
        (schurNormalEntry T 0 0 * schurNormalEntry T 1 1)) := by
    rat_ring
  rw [hlhs, Q.div_mul_cancel hden0]
  rat_ring

/-- Validated `(3, 1)` 4-simplex sector around a spacelike triangle hinge `[0, 1, 2]`,
with rational hyperbolic dihedral boost `(coshEta, sinhEta)`. -/
structure LorentzHingeSector where
  sqTable : SqTable 4
  coshEta : Q
  sinhEta : Q
  g00Pos : 0 < gramMat sqTable 0 0
  tangentPos : 0 < gramMat sqTable 0 0 * gramMat sqTable 1 1 -
                   gramMat sqTable 0 1 * gramMat sqTable 0 1
  gramDetNeg : det4 (gramMat sqTable) < 0
  aaPos : 0 < schurNormalEntry sqTable 0 0
  bbPos : 0 < schurNormalEntry sqTable 1 1
  normalDiscNeg : schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1 -
                    schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1 < 0
  coshPos : 0 < coshEta
  coshSqMatch : coshEta * coshEta * (schurNormalEntry sqTable 0 0 * schurNormalEntry sqTable 1 1) =
                schurNormalEntry sqTable 0 1 * schurNormalEntry sqTable 0 1
  coshSignMatch : 0 ≤ schurNormalEntry sqTable 0 1 * coshEta
  pyth : NormalizedBoost coshEta sinhEta

def LorentzHingeSector.linkSo13 (sec : LorentzHingeSector) : So13Q :=
  planeBoost03 sec.coshEta sec.sinhEta sec.pyth

def LorentzHingeSector.doppler (sec : LorentzHingeSector) : Q :=
  GR002.IntrinsicLorentzianRegge.doppler sec.coshEta sec.sinhEta

def inTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 3, T.s 1 3, T.s 2 3)

def outTetMetric (T : SqTable 4) : Q × Q × Q × Q × Q × Q :=
  (T.s 0 1, T.s 0 2, T.s 1 2, T.s 0 4, T.s 1 4, T.s 2 4)

private def adjGluedAux (firstIn : Q × Q × Q × Q × Q × Q) : List LorentzHingeSector → Bool
  | [] => false
  | [last] => decide (outTetMetric last.sqTable = firstIn)
  | s1 :: s2 :: rest =>
      decide (outTetMetric s1.sqTable = inTetMetric s2.sqTable) &&
      adjGluedAux firstIn (s2 :: rest)

/-- Cyclic shared-face tetrahedral metric compatibility around a hinge star (`≥ 3` sectors). -/
def sectorsMetricCompatibleB (secs : List LorentzHingeSector) : Bool :=
  decide (3 ≤ secs.length) &&
  match secs with
  | [] => false
  | first :: _ => adjGluedAux (inTetMetric first.sqTable) secs

structure LorentzHingeStar where
  sectors : List LorentzHingeSector
  minThree : 3 ≤ sectors.length
  glued : sectorsMetricCompatibleB sectors = true

def inducedStarHolonomy (star : LorentzHingeStar) : So13Q :=
  star.sectors.foldl (fun acc sec => So13Q.mul sec.linkSo13 acc) So13Q.id

def starDoppler (star : LorentzHingeStar) : Q :=
  star.sectors.foldl (fun acc sec => sec.doppler * acc) 1

private theorem foldl_planeBoost_eq (secs : List LorentzHingeSector)
    (a b : Q) (hab : NormalizedBoost a b) :
    ∃ a' b' : Q, ∃ h' : NormalizedBoost a' b',
      secs.foldl (fun acc sec => So13Q.mul sec.linkSo13 acc) (planeBoost03 a b hab) =
        planeBoost03 a' b' h' ∧
      doppler a' b' =
        secs.foldl (fun acc sec => sec.doppler * acc) (doppler a b) := by
  induction secs generalizing a b hab with
  | nil =>
    exact ⟨a, b, hab, rfl, rfl⟩
  | cons sec rest ih =>
    dsimp [List.foldl]
    rw [show sec.linkSo13 = planeBoost03 sec.coshEta sec.sinhEta sec.pyth from rfl]
    rw [planeBoost03_mul]
    rcases ih (sec.coshEta * a + sec.sinhEta * b) (sec.coshEta * b + sec.sinhEta * a)
        (normalized_compose sec.pyth hab) with ⟨a', b', h', hmat, hdop⟩
    refine ⟨a', b', h', hmat, ?_⟩
    rw [hdop]
    congr 1
    exact doppler_compose sec.coshEta sec.sinhEta a b

theorem inducedStarHolonomy_eq_planeBoost (star : LorentzHingeStar) :
    ∃ a b : Q, ∃ hab : NormalizedBoost a b,
      inducedStarHolonomy star = planeBoost03 a b hab ∧
      doppler a b = starDoppler star := by
  have hid : So13Q.id = planeBoost03 1 0 (by unfold NormalizedBoost; rat_ring) :=
    planeBoost03_id.symm
  have hd1 : doppler 1 0 = 1 := by decide
  dsimp [inducedStarHolonomy, starDoppler]
  rcases foldl_planeBoost_eq star.sectors 1 0 (by unfold NormalizedBoost; rat_ring) with
    ⟨a, b, hab, hmat, hdop⟩
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [← hid] at hmat; exact hmat
  · rw [hdop, hd1]

theorem deficit_zero_iff_doppler_one (star : LorentzHingeStar) :
    inducedStarHolonomy star = So13Q.id ↔ starDoppler star = 1 := by
  rcases inducedStarHolonomy_eq_planeBoost star with ⟨a, b, hab, hhol, hdop⟩
  rw [hhol, ← hdop]
  constructor
  · intro heq
    have hm0 := congrArg (fun x : So13Q => x.m 0 0) heq
    have hm3 := congrArg (fun x : So13Q => x.m 0 3) heq
    dsimp [planeBoost03, boostMat03, So13Q.id, idMat] at hm0 hm3
    dsimp [doppler]
    rw [hm0, hm3]
    decide
  · intro hk1
    have hconj : a - b = 1 := by
      have hmul : (a + b) * (a - b) = a * a - b * b := by rat_ring
      rw [show a + b = doppler a b from rfl, hk1, Q.one_mul] at hmul
      exact hmul.trans hab
    have ha2 : 2 * a = 2 := by
      calc 2 * a = (a + b) + (a - b) := by rat_ring
        _ = 1 + 1 := by rw [show a + b = doppler a b from rfl, hk1, hconj]
        _ = 2 := by decide
    have hb2 : 2 * b = 0 := by
      calc 2 * b = (a + b) - (a - b) := by rat_ring
        _ = 1 - 1 := by rw [show a + b = doppler a b from rfl, hk1, hconj]
        _ = 0 := by decide
    have ha1 : a = 1 := q_mul_left_cancel q_two_ne_zero (by rw [ha2, Q.mul_one])
    have hb0 : b = 0 := (Q.mul_eq_zero.mp hb2).resolve_left q_two_ne_zero
    apply So13Q.ext
    funext i j
    dsimp [planeBoost03, boostMat03, So13Q.id, idMat]
    rw [ha1, hb0]
    revert i j
    refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> rfl

/-! ## 5. Concrete Rational Witnesses -/

private def mkSymTable4 (e : Nat → Nat → Q) : SqTable 4 where
  s i j :=
    if i = j then 0
    else if i.val < j.val then e i.val j.val
    else e j.val i.val
  symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases h : i.val < j.val
      · have hnot : ¬ j.val < i.val := by omega
        simp [hij, hji, h, hnot]
      · have hj : j.val < i.val := by omega
        simp [hij, hji, h, hj]
  diag i := by simp

private def normalEdge4 (l03 l04 l34 : Q) : Nat → Nat → Q
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => l03
  | 0, 4 => l04
  | 1, 2 => 2
  | 1, 3 => 1 + l03
  | 1, 4 => 1 + l04
  | 2, 3 => 1 + l03
  | 2, 4 => 1 + l04
  | 3, 4 => l34
  | _, _ => 0

def boost345SqTable : SqTable 4 :=
  mkSymTable4 (normalEdge4 1 1 (-1 / 2))

def invBoost495SqTable : SqTable 4 :=
  mkSymTable4 (normalEdge4 1 1 (-9 / 4))

/-- Canonical null-face 4-simplex matching `build_canonical_lorentzian_4simplex(2, 1)`:
`s_04 = -4`, `s_12 = s_13 = s_23 = 2`, and 6 null edges `s_01 = s_02 = s_03 = s_14 = s_24 = s_34 = 0`. -/
private def canonNullEdge4 : Nat → Nat → Q
  | 0, 4 => -4
  | 1, 2 => 2
  | 1, 3 => 2
  | 2, 3 => 2
  | _, _ => 0

def canonNullFaceTable : SqTable 4 :=
  mkSymTable4 canonNullEdge4

private def regularUnitEdge4 : Nat → Nat → Q
  | _, _ => 1

def euclideanUnitTable : SqTable 4 :=
  mkSymTable4 regularUnitEdge4

/-- Tampered `(2, 2)` ultrahyperbolic 4-simplex with `det G > 0` and `det CM < 0`. -/
private def tampered22Edge4 : Nat → Nat → Q
  | 0, 1 => -1
  | 0, 2 => -1
  | 0, 3 => 1
  | 0, 4 => 1
  | 1, 2 => -2
  | 1, 3 => 0
  | 1, 4 => 0
  | 2, 3 => 0
  | 2, 4 => 0
  | 3, 4 => 2
  | _, _ => 0

def tampered22Table : SqTable 4 :=
  mkSymTable4 tampered22Edge4

theorem canonLorentz4Simplex_witness :
    isLorentzian31TableB boost345SqTable = true ∧
    leadingMinors4 (gramMat boost345SqTable) = (1, 1, 1, -9 / 16) ∧
    det (cmMat boost345SqTable) = 9 ∧
    0 < det (cmMat boost345SqTable) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [cayley_menger_d4, det_eq_det4]; decide
  · rw [cayley_menger_d4, det_eq_det4]; decide

theorem canonNullFace4Simplex_witness :
    classifyEdge canonNullFaceTable 0 1 = .null ∧
    classifyEdge canonNullFaceTable 0 4 = .timelike ∧
    classifyEdge canonNullFaceTable 1 2 = .spacelike ∧
    (let m0 := leadingMinors4 (gramMat canonNullFaceTable); isLorentz31MinorsB m0.1 m0.2.1 m0.2.2.1 m0.2.2.2 = false) ∧
    (let m4 := leadingMinors4 (gramMat (swapVertices 1 4 canonNullFaceTable)); isLorentz31MinorsB m4.1 m4.2.1 m4.2.2.1 m4.2.2.2 = true) ∧
    isLorentzian31TableB canonNullFaceTable = true ∧
    det (cmMat canonNullFaceTable) = 64 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [cayley_menger_d4, det_eq_det4]
  decide

def boost345Sector : LorentzHingeSector where
  sqTable := boost345SqTable
  coshEta := 5 / 4
  sinhEta := 3 / 4
  g00Pos := by decide
  tangentPos := by decide
  gramDetNeg := by decide
  aaPos := by decide
  bbPos := by decide
  normalDiscNeg := by decide
  coshPos := by decide
  coshSqMatch := by decide
  coshSignMatch := by decide
  pyth := by unfold NormalizedBoost; decide

def invBoost345Sector : LorentzHingeSector where
  sqTable := boost345SqTable
  coshEta := 5 / 4
  sinhEta := -3 / 4
  g00Pos := by decide
  tangentPos := by decide
  gramDetNeg := by decide
  aaPos := by decide
  bbPos := by decide
  normalDiscNeg := by decide
  coshPos := by decide
  coshSqMatch := by decide
  coshSignMatch := by decide
  pyth := by unfold NormalizedBoost; decide

def invBoost495Sector : LorentzHingeSector where
  sqTable := invBoost495SqTable
  coshEta := 17 / 8
  sinhEta := -15 / 8
  g00Pos := by decide
  tangentPos := by decide
  gramDetNeg := by decide
  aaPos := by decide
  bbPos := by decide
  normalDiscNeg := by decide
  coshPos := by decide
  coshSqMatch := by decide
  coshSignMatch := by decide
  pyth := by unfold NormalizedBoost; decide

theorem boost345Sector_values :
    schurNormalEntry boost345SqTable 0 0 = 1 ∧
    schurNormalEntry boost345SqTable 1 1 = 1 ∧
    schurNormalEntry boost345SqTable 0 1 = 5 / 4 ∧
    boost345Sector.doppler = 2 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

def flatBoostReturnStar : LorentzHingeStar where
  sectors := [boost345Sector, boost345Sector, invBoost495Sector]
  minThree := by decide
  glued := by decide

def curvedBoostStar : LorentzHingeStar where
  sectors := [boost345Sector, boost345Sector, boost345Sector]
  minThree := by decide
  glued := by decide

theorem flatBoostReturnStar_flat :
    starDoppler flatBoostReturnStar = 1 ∧
    inducedStarHolonomy flatBoostReturnStar = So13Q.id ∧
    trace4 (inducedStarHolonomy flatBoostReturnStar).m = 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (deficit_zero_iff_doppler_one flatBoostReturnStar).mpr (by decide)
  · rw [(deficit_zero_iff_doppler_one flatBoostReturnStar).mpr (by decide)]
    decide

private theorem trace4_planeBoost03 (a b : Q) (hab : NormalizedBoost a b) :
    trace4 (planeBoost03 a b hab).m = 2 * a + 2 := by
  dsimp [trace4, planeBoost03, boostMat03]
  rw [sumFin4_expand]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have h2 : (1 : Q) + 1 = 2 := rfl
  calc a + 1 + 1 + a = (a + a) + (1 + 1) := by rat_ring
    _ = 2 * a + 2 := by rw [h2]; rat_ring

theorem curvedBoostStar_nontrivial :
    starDoppler curvedBoostStar = 8 ∧
    inducedStarHolonomy curvedBoostStar ≠ So13Q.id ∧
    trace4 (inducedStarHolonomy curvedBoostStar).m = 81 / 8 ∧
    trace4 (inducedStarHolonomy curvedBoostStar).m ≠ 4 := by
  have hd8 : starDoppler curvedBoostStar = 8 := by decide
  have htr : trace4 (inducedStarHolonomy curvedBoostStar).m = 81 / 8 := by
    rcases inducedStarHolonomy_eq_planeBoost curvedBoostStar with ⟨a, b, hab, hhol, hdop⟩
    rw [hhol, trace4_planeBoost03]
    have hk : a + b = 8 := hdop.trans hd8
    have hconj : a - b = 1 / 8 := by
      have hmul : (a + b) * (a - b) = a * a - b * b := by rat_ring
      rw [hk, hab] at hmul
      rw [Q.eq_div_iff (by decide : (8 : Q) ≠ 0), Q.mul_comm]
      exact hmul
    have h2a : 2 * a = 8 + 1 / 8 := by
      calc 2 * a = (a + b) + (a - b) := by rat_ring
        _ = 8 + 1 / 8 := by rw [hk, hconj]
    rw [h2a]
    decide
  refine ⟨hd8, ?_, htr, ?_⟩
  · intro heq
    have h1 := (deficit_zero_iff_doppler_one curvedBoostStar).mp heq
    rw [hd8] at h1
    exact (by decide : (8 : Q) ≠ 1) h1
  · rw [htr]
    decide

theorem euclidean4Simplex_rejected :
    det4 (gramMat euclideanUnitTable) = 5 / 16 ∧
    det (cmMat euclideanUnitTable) = -5 ∧
    isLorentzian31TableB euclideanUnitTable = false := by
  refine ⟨by decide, ?_, by decide⟩
  rw [cayley_menger_d4, det_eq_det4]
  decide

theorem tampered22Simplex_rejected :
    det4 (gramMat tampered22Table) = 1 ∧
    det (cmMat tampered22Table) = -16 ∧
    isLorentzian31TableB tampered22Table = false := by
  refine ⟨by decide, ?_, by decide⟩
  rw [cayley_menger_d4, det_eq_det4]
  decide

private def ceEdge4 : Nat → Nat → Q
  | 0, 1 => 2
  | 0, 2 => 2
  | 0, 3 => 1
  | 0, 4 => 1
  | 1, 2 => 4
  | 1, 3 => 5
  | 1, 4 => 9
  | 2, 3 => 1
  | 2, 4 => 1
  | 3, 4 => 0
  | _, _ => 0

/-- Valid `(3, 1)` Lorentzian 4-simplex with null 3-faces `(0,1,2,3)` and `(0,1,2,4)` and
null edge `(3, 4)`. -/
def ceTable : SqTable 4 :=
  mkSymTable4 ceEdge4

theorem ceTable_det_gram_eq : det4 (gramMat ceTable) = -4 := by
  decide

theorem ceTable_is_lorentzian : isLorentzian31TableB ceTable = true := by
  decide

theorem ceTable_negated_is_13 : isLorentzian13TableB (negateSqTable ceTable) = true := by
  decide

theorem ceTable_negated_not_31 : isLorentzian31TableB (negateSqTable ceTable) = false := by
  decide

private def allNullFrom0Edge4 : Nat → Nat → Q
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 0, 4 => 0
  | 1, 2 => 2
  | 1, 3 => 2
  | 1, 4 => 4
  | 2, 3 => 2
  | 2, 4 => 2
  | 3, 4 => 2
  | _, _ => 0

/-- Valid `(3, 1)` Lorentzian 4-simplex whose edges incident to vertex `0` are all null
(`gramMat` diagonal is identically zero, requiring `2 × 2` hyperbolic pivoting). -/
def allNullFrom0Table : SqTable 4 :=
  mkSymTable4 allNullFrom0Edge4

theorem allNullFrom0Table_is_lorentzian : isLorentzian31TableB allNullFrom0Table = true := by
  decide

theorem allNullFrom0Table_negated_is_13 :
    isLorentzian13TableB (negateSqTable allNullFrom0Table) = true := by
  decide

end GR002.IntrinsicLorentzianRegge
