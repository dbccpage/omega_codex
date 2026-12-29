/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-
  MajoranaExactWitnesses.lean

  Core Lean 4.33.0 formalizations closing the remaining finite/algebraic
  witness gaps without Mathlib, without `sorry`, and without `native_decide`:
  1. Cleared-denominator Z[zeta_16] Ising fusion/braid/hexagon identities
     (d_sigma^2 = 2, F^2 = I, Yang-Baxter B1 B2 B1 = B2 B1 B2, and all
     four hexagon equations, resolving erratum MAJ-ISING-BRAID-CHECK / TFQ-1171).
  2. General finite weak-duality theorem for odd-parity-cut packing over Nat
     with cleared positive denominators (D_w * sum y_i <= D_y * sum w_e),
     closing MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING / TFQ-1181.
  3. General linear measurement kernel blindness vs augmented probe separation
     over Int, supporting MAJ-OPEN-EVIDENCE-ADEQUACY / TFQ-1182.

  Zero Mathlib. Zero `sorry`. Zero `native_decide`.
  AuthorityEffect: None.
-/

namespace MajoranaExactWitnesses

-- ============================================================================
-- 1. Exact Z[zeta_16] Ring Arithmetic and Ising Identities (TFQ-1171)
-- ============================================================================

structure Z16 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq, Repr

namespace Z16

def zero : Z16 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Z16 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def ofInt (k : Int) : Z16 := ⟨k, 0, 0, 0, 0, 0, 0, 0⟩
def zeta : Z16 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def sqrt2 : Z16 := ⟨0, 0, 1, 0, 0, 0, -1, 0⟩
def iImag : Z16 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

-- R^{sigma,sigma}_1 = e^{-i pi / 8} = -zeta^7
def r_ss_1 : Z16 := ⟨0, 0, 0, 0, 0, 0, 0, -1⟩
-- R^{sigma,sigma}_psi = e^{3 i pi / 8} = zeta^3
def r_ss_psi : Z16 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
-- R^{psi,sigma}_sigma = -i = -zeta^4
def r_ps_s : Z16 := ⟨0, 0, 0, 0, -1, 0, 0, 0⟩

def neg (a : Z16) : Z16 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def add (a b : Z16) : Z16 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

def sub (a b : Z16) : Z16 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩

def smul (k : Int) (a : Z16) : Z16 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3,
   k * a.c4, k * a.c5, k * a.c6, k * a.c7⟩

-- Product modulo zeta^8 + 1 = 0
def mul (a b : Z16) : Z16 :=
  let r0 := a.c0 * b.c0
  let r1 := a.c0 * b.c1 + a.c1 * b.c0
  let r2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let r3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let r4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let r5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let r6 := a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0
  let r7 := a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0
  let r8 := a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1
  let r9 := a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2
  let r10 := a.c3 * b.c7 + a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3
  let r11 := a.c4 * b.c7 + a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4
  let r12 := a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5
  let r13 := a.c6 * b.c7 + a.c7 * b.c6
  let r14 := a.c7 * b.c7
  ⟨r0 - r8, r1 - r9, r2 - r10, r3 - r11, r4 - r12, r5 - r13, r6 - r14, r7⟩

end Z16

structure Mat2 where
  a00 : Z16
  a01 : Z16
  a10 : Z16
  a11 : Z16
deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨Z16.add (Z16.mul A.a00 B.a00) (Z16.mul A.a01 B.a10),
   Z16.add (Z16.mul A.a00 B.a01) (Z16.mul A.a01 B.a11),
   Z16.add (Z16.mul A.a10 B.a00) (Z16.mul A.a11 B.a10),
   Z16.add (Z16.mul A.a10 B.a01) (Z16.mul A.a11 B.a11)⟩

def Mat2.smul (k : Int) (A : Mat2) : Mat2 :=
  ⟨Z16.smul k A.a00, Z16.smul k A.a01, Z16.smul k A.a10, Z16.smul k A.a11⟩

-- Cleared-denominator F = F_num / 2, where F_num = sqrt(2) * [[1, 1], [1, -1]]
def F_num : Mat2 :=
  ⟨Z16.sqrt2, Z16.sqrt2, Z16.sqrt2, Z16.neg Z16.sqrt2⟩

def R_mat : Mat2 :=
  ⟨Z16.r_ss_1, Z16.zero, Z16.zero, Z16.r_ss_psi⟩

def I2 : Mat2 :=
  ⟨Z16.one, Z16.zero, Z16.zero, Z16.one⟩

-- B2_num = 4 * B2 = F_num * R * F_num
def B2_num : Mat2 :=
  Mat2.mul (Mat2.mul F_num R_mat) F_num

theorem z16_sqrt2_sq_eq_two : Z16.mul Z16.sqrt2 Z16.sqrt2 = Z16.ofInt 2 := by
  decide

theorem z16_i_sq_eq_neg_one : Z16.mul Z16.iImag Z16.iImag = Z16.ofInt (-1) := by
  decide

theorem z16_ising_f_sq_eq_id : Mat2.mul F_num F_num = Mat2.smul 4 I2 := by
  decide

-- Cleared-denominator Yang-Baxter: B1 * B2 * B1 = B2 * B1 * B2 <=> 4 * R * B2_num * R = B2_num * R * B2_num
theorem z16_ising_yang_baxter :
    Mat2.smul 4 (Mat2.mul (Mat2.mul R_mat B2_num) R_mat) =
    Mat2.mul (Mat2.mul B2_num R_mat) B2_num := by
  decide

private def F_num_entry : Bool → Bool → Z16
  | false, false => Z16.sqrt2
  | false, true => Z16.sqrt2
  | true, false => Z16.sqrt2
  | true, true => Z16.neg Z16.sqrt2

private def r_ss_entry : Bool → Z16
  | false => Z16.r_ss_1
  | true => Z16.r_ss_psi

private def r_gs_entry : Bool → Z16
  | false => Z16.one
  | true => Z16.r_ps_s

-- Cleared-denominator Hexagon equations for all (d, e) in {0, 1}^2
theorem z16_ising_hexagon_all (d e : Bool) :
    Z16.smul 2 (Z16.mul (r_ss_entry d) (Z16.mul (F_num_entry d e) (r_ss_entry e))) =
    Z16.add
      (Z16.mul (F_num_entry d false) (Z16.mul (r_gs_entry false) (F_num_entry false e)))
      (Z16.mul (F_num_entry d true) (Z16.mul (r_gs_entry true) (F_num_entry true e))) := by
  cases d <;> cases e <;> decide

-- ============================================================================
-- 2. General Odd-Parity-Cut LP Weak Duality (TFQ-1181)
-- ============================================================================

private def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

private theorem sumList_add (f g : Nat → Nat) (xs : List Nat) :
    sumList (xs.map (fun i => f i + g i)) =
    sumList (xs.map f) + sumList (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumList, ih]
      omega

private theorem sumList_mul_const (c : Nat) (f : Nat → Nat) (xs : List Nat) :
    c * sumList (xs.map f) = sumList (xs.map (fun i => c * f i)) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [Nat.mul_add, ih]

private theorem sumList_const_mul (f : Nat → Nat) (c : Nat) (xs : List Nat) :
    sumList (xs.map f) * c = sumList (xs.map (fun i => f i * c)) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      rw [Nat.add_mul, ih]

private theorem sumList_le_sumList (f g : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumList (xs.map f) ≤ sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
      simp only [List.map_cons, sumList]
      have hx : f x ≤ g x := h x (by simp)
      have hxs : sumList (xs.map f) ≤ sumList (xs.map g) :=
        ih (fun z hz => h z (by simp [hz]))
      exact Nat.add_le_add hx hxs

private theorem sumList_swap (h : Nat → Nat → Nat) (xs ys : List Nat) :
    sumList (xs.map (fun x => sumList (ys.map (fun y => h x y)))) =
    sumList (ys.map (fun y => sumList (xs.map (fun x => h x y)))) := by
  induction xs with
  | nil =>
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_nil, List.map_cons, sumList] at ihy ⊢
          omega
  | cons x xs ihx =>
      simp only [List.map_cons, sumList, ihx]
      have h_split :
          sumList (ys.map (fun y => h x y + sumList (xs.map (fun x' => h x' y)))) =
          sumList (ys.map (fun y => h x y)) +
          sumList (ys.map (fun y => sumList (xs.map (fun x' => h x' y)))) :=
        sumList_add (fun y => h x y) (fun y => sumList (xs.map (fun x' => h x' y))) ys
      exact h_split.symm

def cutBitSum (c : Nat → Nat → Bool) (w : Nat → Nat) (edges : List Nat) (i : Nat) : Nat :=
  sumList (edges.map (fun e => if c i e then w e else 0))

def edgeDualSum (c : Nat → Nat → Bool) (y : Nat → Nat) (cuts : List Nat) (e : Nat) : Nat :=
  sumList (cuts.map (fun i => if c i e then y i else 0))

/--
  General rational LP weak duality for odd-parity-cut packing with cleared
  denominators Dw (primal w_e / Dw) and Dy (dual y_i / Dy):
  If every cut i has Dw <= sum_{e in cut i} w_e and every edge e has
  sum_{i containing e} y_i <= Dy, then Dw * sum_i y_i <= Dy * sum_e w_e,
  i.e., sum(y_i / Dy) <= sum(w_e / Dw).
-/
theorem odd_parity_cut_weak_duality
    (cuts edges : List Nat)
    (c : Nat → Nat → Bool)
    (w y : Nat → Nat)
    (Dw Dy : Nat)
    (h_primal : ∀ i ∈ cuts, Dw ≤ cutBitSum c w edges i)
    (h_dual : ∀ e ∈ edges, edgeDualSum c y cuts e ≤ Dy) :
    Dw * sumList (cuts.map y) ≤ Dy * sumList (edges.map w) := by
  have h1 :
      Dw * sumList (cuts.map y) ≤
      sumList (cuts.map (fun i => y i * cutBitSum c w edges i)) := by
    rw [sumList_mul_const]
    apply sumList_le_sumList
    intro i hi
    have hpi := h_primal i hi
    have hmul := Nat.mul_le_mul_left (y i) hpi
    rw [Nat.mul_comm (y i) Dw] at hmul
    exact hmul
  have h_mid1 :
      sumList (cuts.map (fun i => y i * cutBitSum c w edges i)) =
      sumList (cuts.map (fun i => sumList (edges.map (fun e => if c i e then y i * w e else 0)))) := by
    apply congrArg sumList
    apply List.map_congr_left
    intro i _
    simp only [cutBitSum, sumList_mul_const]
    apply congrArg sumList
    apply List.map_congr_left
    intro e _
    cases c i e <;> simp
  have h_swap :
      sumList (cuts.map (fun i => sumList (edges.map (fun e => if c i e then y i * w e else 0)))) =
      sumList (edges.map (fun e => sumList (cuts.map (fun i => if c i e then y i * w e else 0)))) :=
    sumList_swap (fun i e => if c i e then y i * w e else 0) cuts edges
  have h_mid2 :
      sumList (edges.map (fun e => sumList (cuts.map (fun i => if c i e then y i * w e else 0)))) =
      sumList (edges.map (fun e => edgeDualSum c y cuts e * w e)) := by
    apply congrArg sumList
    apply List.map_congr_left
    intro e _
    simp only [edgeDualSum, sumList_const_mul]
    apply congrArg sumList
    apply List.map_congr_left
    intro i _
    cases c i e <;> simp
  have h2 :
      sumList (edges.map (fun e => edgeDualSum c y cuts e * w e)) ≤
      Dy * sumList (edges.map w) := by
    rw [sumList_mul_const]
    apply sumList_le_sumList
    intro e he
    have hde := h_dual e he
    exact Nat.mul_le_mul_right (w e) hde
  exact Nat.le_trans h1 (by rw [h_mid1, h_swap, h_mid2]; exact h2)

-- ============================================================================
-- 3. Kernel Blindness & Augmented Probe Separation (TFQ-1182)
-- ============================================================================

theorem kernel_blocks_linear_decoder
    {State Meas Label : Type}
    (M : State → Meas) (D : Meas → Label)
    (rho_topo rho_abs : State)
    (h_eq : M rho_topo = M rho_abs) :
    D (M rho_topo) = D (M rho_abs) :=
  congrArg D h_eq

theorem augmented_probe_separates
    {State Meas Probe : Type}
    (M : State → Meas) (P : State → Probe)
    (rho_topo rho_abs : State)
    (h_diff : P rho_topo ≠ P rho_abs) :
    (M rho_topo, P rho_topo) ≠ (M rho_abs, P rho_abs) := by
  intro h
  injection h with _ hp
  exact h_diff hp

end MajoranaExactWitnesses
