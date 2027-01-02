/-
  ANA-301 Upgrade Module 4: M5 Congruence, Goursat Identity, AB-POL Counterexample, and V_G1
  Toolchain: leanprover/lean4:v4.35.0 (Lean 4 core ONLY; no Mathlib/Batteries; zero `sorry`).
-/

namespace ANA301.PolarizationAndGoursat

/-! ### Part 1: Exact 5×5 `Rat` congruence for `M5` -/

abbrev Mat5 := Fin 5 → Fin 5 → Rat

def finSum5 (f : Fin 5 → Rat) : Rat :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩

def matMul5 (A B : Mat5) : Mat5 :=
  fun i j => finSum5 (fun k => A i k * B k j)

def matTranspose5 (A : Mat5) : Mat5 := fun i j => A j i

def id5 : Mat5 := fun i j => if i = j then 1 else 0

def diag5 (d : Fin 5 → Rat) : Mat5 := fun i j => if i = j then d i else 0

def M5 : Mat5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 172 | 0, 1 => 48
  | 1, 0 => 48  | 1, 1 => 12
  | 2, 4 => 12
  | 3, 3 => 12
  | 4, 2 => 12
  | _, _ => 0

def P5 : Mat5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 12 / 43 | 1, 1 => 1
  | 2, 2 => 1       | 2, 4 => 1
  | 3, 3 => 1
  | 4, 2 => 1       | 4, 4 => -1
  | _, _ => 0

def P5inv : Mat5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => -12 / 43 | 1, 1 => 1
  | 2, 2 => 1 / 2    | 2, 4 => 1 / 2
  | 3, 3 => 1
  | 4, 2 => 1 / 2    | 4, 4 => -1 / 2
  | _, _ => 0

def D5vec : Fin 5 → Rat := fun i =>
  match i.val with
  | 0 => 172
  | 1 => -60 / 43
  | 2 => 6
  | 3 => 12
  | 4 => -6
  | _ => 0

def D5 : Mat5 := diag5 D5vec

theorem M5_congruence : matMul5 (matMul5 P5 D5) (matTranspose5 P5) = M5 := by
  funext i j; revert i j; decide +kernel

theorem P5_mul_P5inv : matMul5 P5 P5inv = id5 := by
  funext i j; revert i j; decide +kernel

theorem P5inv_mul_P5 : matMul5 P5inv P5 = id5 := by
  funext i j; revert i j; decide +kernel

def countPos5 (d : Fin 5 → Rat) : Nat :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldl (fun acc i => if 0 < d i then acc + 1 else acc) 0

def countNeg5 (d : Fin 5 → Rat) : Nat :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldl (fun acc i => if d i < 0 then acc + 1 else acc) 0

theorem M5_signature : countPos5 D5vec = 3 ∧ countNeg5 D5vec = 2 := by
  decide +kernel

/-! ### Part 2: Exact Goursat identity `R[V] = 2 uᴴ M5 u` over `QGaussian` (`ℚ[i]`) -/

structure QGaussian where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace QGaussian

def zero : QGaussian := ⟨0, 0⟩
def one : QGaussian := ⟨1, 0⟩
def ofRat (q : Rat) : QGaussian := ⟨q, 0⟩
def add (z w : QGaussian) : QGaussian := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QGaussian) : QGaussian := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QGaussian) : QGaussian := ⟨-z.re, -z.im⟩
def mul (z w : QGaussian) : QGaussian := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QGaussian) : QGaussian := ⟨z.re, -z.im⟩
def smulRat (c : Rat) (z : QGaussian) : QGaussian := ⟨c * z.re, c * z.im⟩

end QGaussian

abbrev Poly2R := List (Nat × Nat × Rat)

def insertR (i j : Nat) (c : Rat) : Poly2R → Poly2R
  | [] => if c == 0 then [] else [(i, j, c)]
  | (i0, j0, c0) :: rest =>
      if c == 0 then (i0, j0, c0) :: rest
      else if i < i0 || (i == i0 && j < j0) then (i, j, c) :: (i0, j0, c0) :: rest
      else if i == i0 && j == j0 then
        let nc := c + c0
        if nc == 0 then rest else (i0, j0, nc) :: rest
      else (i0, j0, c0) :: insertR i j c rest

def addR (p q : Poly2R) : Poly2R :=
  q.foldl (fun acc m => insertR m.1 m.2.1 m.2.2 acc) p

def scaleR (s : Rat) (p : Poly2R) : Poly2R :=
  p.foldl (fun acc m => insertR m.1 m.2.1 (s * m.2.2) acc) []

def mulR (p q : Poly2R) : Poly2R :=
  p.foldl (fun acc m1 =>
    q.foldl (fun acc2 m2 => insertR (m1.1 + m2.1) (m1.2.1 + m2.2.1) (m1.2.2 * m2.2.2) acc2) acc) []

def dxR (p : Poly2R) : Poly2R :=
  p.foldl (fun acc m => if m.1 == 0 then acc else insertR (m.1 - 1) m.2.1 ((m.1 : Rat) * m.2.2) acc) []

def dyR (p : Poly2R) : Poly2R :=
  p.foldl (fun acc m => if m.2.1 == 0 then acc else insertR m.1 (m.2.1 - 1) ((m.2.1 : Rat) * m.2.2) acc) []

def lapR (p : Poly2R) : Poly2R := addR (dxR (dxR p)) (dyR (dyR p))

def R_poly2R (V : Poly2R) : Poly2R :=
  let Q := lapR V
  let Vxx := dxR (dxR V); let Vxy := dyR (dxR V); let Vyy := dyR (dyR V)
  let Qxx := dxR (dxR Q); let Qxy := dyR (dxR Q); let Qyy := dyR (dyR Q)
  let T2 := addR (addR (mulR Vxx Qxx) (scaleR 2 (mulR Vxy Qxy))) (mulR Vyy Qyy)
  let Vxxx := dxR Vxx; let Vxxy := dyR Vxx; let Vxyy := dyR Vxy; let Vyyy := dyR Vyy
  let U3 := addR (addR (mulR Vxxx Vxxx) (scaleR 3 (mulR Vxxy Vxxy)))
                 (addR (scaleR 3 (mulR Vxyy Vxyy)) (mulR Vyyy Vyyy))
  let Qx := dxR Q; let Qy := dyR Q
  let W1 := addR (mulR Qx Qx) (mulR Qy Qy)
  addR (addR (scaleR 24 T2) (scaleR 6 U3)) (scaleR 17 W1)

abbrev Poly2G := List (Nat × Nat × QGaussian)

def insertG (i j : Nat) (c : QGaussian) : Poly2G → Poly2G
  | [] => if c == QGaussian.zero then [] else [(i, j, c)]
  | (i0, j0, c0) :: rest =>
      if c == QGaussian.zero then (i0, j0, c0) :: rest
      else if i < i0 || (i == i0 && j < j0) then (i, j, c) :: (i0, j0, c0) :: rest
      else if i == i0 && j == j0 then
        let nc := QGaussian.add c c0
        if nc == QGaussian.zero then rest else (i0, j0, nc) :: rest
      else (i0, j0, c0) :: insertG i j c rest

def addG (p q : Poly2G) : Poly2G :=
  q.foldl (fun acc m => insertG m.1 m.2.1 m.2.2 acc) p

def scaleRatG (s : Rat) (p : Poly2G) : Poly2G :=
  p.foldl (fun acc m => insertG m.1 m.2.1 (QGaussian.smulRat s m.2.2) acc) []

def scaleG (s : QGaussian) (p : Poly2G) : Poly2G :=
  p.foldl (fun acc m => insertG m.1 m.2.1 (QGaussian.mul s m.2.2) acc) []

def mulG (p q : Poly2G) : Poly2G :=
  p.foldl (fun acc m1 =>
    q.foldl (fun acc2 m2 =>
      insertG (m1.1 + m2.1) (m1.2.1 + m2.2.1) (QGaussian.mul m1.2.2 m2.2.2) acc2) acc) []

def conjG (p : Poly2G) : Poly2G :=
  p.foldl (fun acc m => insertG m.1 m.2.1 (QGaussian.conj m.2.2) acc) []

def rePartG (p : Poly2G) : Poly2R :=
  p.foldl (fun acc m => insertR m.1 m.2.1 m.2.2.re acc) []

def imPartG (p : Poly2G) : Poly2R :=
  p.foldl (fun acc m => insertR m.1 m.2.1 m.2.2.im acc) []

def zPolyG : Poly2G := [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
def zbPolyG : Poly2G := [(0, 1, ⟨0, -1⟩), (1, 0, ⟨1, 0⟩)]

def powG (p : Poly2G) : Nat → Poly2G
  | 0 => [(0, 0, QGaussian.one)]
  | k + 1 => mulG (powG p k) p

def fRepG : Poly2G :=
  addG (addG (scaleG ⟨1, 1⟩ (powG zPolyG 4)) (scaleG ⟨2, -1⟩ (powG zPolyG 3)))
       (powG zPolyG 2)

def gRepG : Poly2G :=
  addG (addG (scaleG ⟨1, -2⟩ (powG zPolyG 4)) (scaleG ⟨3, 1⟩ (powG zPolyG 3)))
       (scaleG ⟨0, -1⟩ (powG zPolyG 2))

def f2RepG : Poly2G :=
  addG (addG (scaleG ⟨12, 12⟩ (powG zPolyG 2)) (scaleG ⟨12, -6⟩ zPolyG))
       [(0, 0, ⟨2, 0⟩)]

def f3RepG : Poly2G :=
  addG (scaleG ⟨24, 24⟩ zPolyG) [(0, 0, ⟨12, -6⟩)]

def g2RepG : Poly2G :=
  addG (addG (scaleG ⟨12, -24⟩ (powG zPolyG 2)) (scaleG ⟨18, 6⟩ zPolyG))
       [(0, 0, ⟨0, -2⟩)]

def g3RepG : Poly2G :=
  addG (scaleG ⟨24, -48⟩ zPolyG) [(0, 0, ⟨18, 6⟩)]

def uRepG : Fin 5 → Poly2G := fun i =>
  match i.val with
  | 0 => f2RepG
  | 1 => mulG zPolyG f3RepG
  | 2 => f3RepG
  | 3 => g3RepG
  | 4 => addG (scaleRatG 4 g2RepG) (mulG zPolyG g3RepG)
  | _ => []

def VRepR : Poly2R := rePartG (addG (mulG zbPolyG fRepG) gRepG)

def two_uH_M5_u_Rep : Poly2G :=
  let idxs : List (Fin 5) := [0, 1, 2, 3, 4]
  let form :=
    idxs.foldl (fun acc i =>
      idxs.foldl (fun acc2 j =>
        let m := M5 i j
        if m == 0 then acc2
        else addG acc2 (scaleRatG m (mulG (conjG (uRepG i)) (uRepG j)))) acc) []
  scaleRatG 2 form

theorem VRep_biharmonic : lapR (lapR VRepR) = [] := by decide +kernel

theorem goursat_identity_rep :
    R_poly2R VRepR = rePartG two_uH_M5_u_Rep ∧
    imPartG two_uH_M5_u_Rep = [] := by
  decide +kernel

/-! ### Part 3: Exact `AB-POL` / `A6` Polarization Counterexample -/

abbrev Vec3 := Fin 3 → Rat
abbrev Mat3 := Fin 3 → Fin 3 → Rat

def M_pol : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => -1
  | _, _ => 0

def u_pol (t : Rat) : Vec3 := fun i =>
  match i.val with
  | 0 => 1 - t * t
  | 1 => 2 * t
  | 2 => 1 + t * t
  | _ => 0

def bilM3 (M : Mat3) (u v : Vec3) : Rat :=
  let s0 := u ⟨0, by decide⟩ * (M ⟨0, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩
              + M ⟨0, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩
              + M ⟨0, by decide⟩ ⟨2, by decide⟩ * v ⟨2, by decide⟩)
  let s1 := u ⟨1, by decide⟩ * (M ⟨1, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩
              + M ⟨1, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩
              + M ⟨1, by decide⟩ ⟨2, by decide⟩ * v ⟨2, by decide⟩)
  let s2 := u ⟨2, by decide⟩ * (M ⟨2, by decide⟩ ⟨0, by decide⟩ * v ⟨0, by decide⟩
              + M ⟨2, by decide⟩ ⟨1, by decide⟩ * v ⟨1, by decide⟩
              + M ⟨2, by decide⟩ ⟨2, by decide⟩ * v ⟨2, by decide⟩)
  s0 + s1 + s2

theorem ab_pol_diag_zero (t : Rat) : bilM3 M_pol (u_pol t) (u_pol t) = 0 := by
  simp only [bilM3, M_pol, u_pol]
  grind

theorem ab_pol_cross_formula (s t : Rat) :
    bilM3 M_pol (u_pol s) (u_pol t) = -2 * (s - t) * (s - t) := by
  simp only [bilM3, M_pol, u_pol]
  grind

theorem ab_pol_witness :
    bilM3 M_pol (u_pol 0) (u_pol 1) = -2 ∧ bilM3 M_pol (u_pol 0) (u_pol 1) ≠ 0 := by
  decide +kernel

/-! ### Part 4: Exact Verification of `V_G1` in `QS6 := ℚ[s]/(s² - 6)` -/

structure QS6 where
  a : Rat
  b : Rat
  deriving DecidableEq

namespace QS6

def zero : QS6 := ⟨0, 0⟩
def one : QS6 := ⟨1, 0⟩
def ofRat (q : Rat) : QS6 := ⟨q, 0⟩
def add (x y : QS6) : QS6 := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : QS6) : QS6 := ⟨x.a * y.a + 6 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def smulRat (c : Rat) (x : QS6) : QS6 := ⟨c * x.a, c * x.b⟩

end QS6

abbrev Poly2S6 := List (Nat × Nat × QS6)

def insertS6 (i j : Nat) (c : QS6) : Poly2S6 → Poly2S6
  | [] => if c == QS6.zero then [] else [(i, j, c)]
  | (i0, j0, c0) :: rest =>
      if c == QS6.zero then (i0, j0, c0) :: rest
      else if i < i0 || (i == i0 && j < j0) then (i, j, c) :: (i0, j0, c0) :: rest
      else if i == i0 && j == j0 then
        let nc := QS6.add c c0
        if nc == QS6.zero then rest else (i0, j0, nc) :: rest
      else (i0, j0, c0) :: insertS6 i j c rest

def addS6 (p q : Poly2S6) : Poly2S6 :=
  q.foldl (fun acc m => insertS6 m.1 m.2.1 m.2.2 acc) p

def scaleRatS6 (s : Rat) (p : Poly2S6) : Poly2S6 :=
  p.foldl (fun acc m => insertS6 m.1 m.2.1 (QS6.smulRat s m.2.2) acc) []

def mulS6 (p q : Poly2S6) : Poly2S6 :=
  p.foldl (fun acc m1 =>
    q.foldl (fun acc2 m2 =>
      insertS6 (m1.1 + m2.1) (m1.2.1 + m2.2.1) (QS6.mul m1.2.2 m2.2.2) acc2) acc) []

def dxS6 (p : Poly2S6) : Poly2S6 :=
  p.foldl (fun acc m =>
    if m.1 == 0 then acc else insertS6 (m.1 - 1) m.2.1 (QS6.smulRat (m.1 : Rat) m.2.2) acc) []

def dyS6 (p : Poly2S6) : Poly2S6 :=
  p.foldl (fun acc m =>
    if m.2.1 == 0 then acc else insertS6 m.1 (m.2.1 - 1) (QS6.smulRat (m.2.1 : Rat) m.2.2) acc) []

def r2S6 : Poly2S6 := [(0, 2, QS6.one), (2, 0, QS6.one)]
def xS6 : Poly2S6 := [(1, 0, QS6.one)]
def yS6 : Poly2S6 := [(0, 1, QS6.one)]

def dRatX (P : Poly2S6) (k : Nat) : Poly2S6 × Nat :=
  (addS6 (mulS6 r2S6 (dxS6 P)) (scaleRatS6 (-2 * (k : Rat)) (mulS6 xS6 P)), k + 1)

def dRatY (P : Poly2S6) (k : Nat) : Poly2S6 × Nat :=
  (addS6 (mulS6 r2S6 (dyS6 P)) (scaleRatS6 (-2 * (k : Rat)) (mulS6 yS6 P)), k + 1)

def evalAt10 (p : Poly2S6) : QS6 :=
  p.foldl (fun acc m => if m.2.1 == 0 then QS6.add acc m.2.2 else acc) QS6.zero

def V_G1_num : Poly2S6 :=
  [(0, 4, ⟨6, 1⟩), (2, 2, ⟨-36, 0⟩), (4, 0, ⟨6, -1⟩)]

def V_G1_pow : Nat := 3

def VG1_x : Poly2S6 × Nat := dRatX V_G1_num V_G1_pow
def VG1_y : Poly2S6 × Nat := dRatY V_G1_num V_G1_pow

def VG1_xx : Poly2S6 × Nat := dRatX VG1_x.1 VG1_x.2
def VG1_xy : Poly2S6 × Nat := dRatY VG1_x.1 VG1_x.2
def VG1_yy : Poly2S6 × Nat := dRatY VG1_y.1 VG1_y.2

def Q_G1 : Poly2S6 × Nat := (addS6 VG1_xx.1 VG1_yy.1, VG1_xx.2)

def VG1_xxx : Poly2S6 × Nat := dRatX VG1_xx.1 VG1_xx.2
def VG1_xxy : Poly2S6 × Nat := dRatY VG1_xx.1 VG1_xx.2
def VG1_xyy : Poly2S6 × Nat := dRatY VG1_xy.1 VG1_xy.2
def VG1_yyy : Poly2S6 × Nat := dRatY VG1_yy.1 VG1_yy.2

def QG1_x : Poly2S6 × Nat := dRatX Q_G1.1 Q_G1.2
def QG1_y : Poly2S6 × Nat := dRatY Q_G1.1 Q_G1.2

def QG1_xx : Poly2S6 × Nat := dRatX QG1_x.1 QG1_x.2
def QG1_xy : Poly2S6 × Nat := dRatY QG1_x.1 QG1_x.2
def QG1_yy : Poly2S6 × Nat := dRatY QG1_y.1 QG1_y.2

def lap2_VG1_num : Poly2S6 := addS6 QG1_xx.1 QG1_yy.1

def T2_VG1_num : Poly2S6 :=
  addS6 (addS6 (mulS6 VG1_xx.1 QG1_xx.1) (scaleRatS6 2 (mulS6 VG1_xy.1 QG1_xy.1)))
        (mulS6 VG1_yy.1 QG1_yy.1)

def U3_VG1_num : Poly2S6 :=
  addS6 (addS6 (mulS6 VG1_xxx.1 VG1_xxx.1) (scaleRatS6 3 (mulS6 VG1_xxy.1 VG1_xxy.1)))
        (addS6 (scaleRatS6 3 (mulS6 VG1_xyy.1 VG1_xyy.1)) (mulS6 VG1_yyy.1 VG1_yyy.1))

def W1_VG1_num : Poly2S6 :=
  addS6 (mulS6 QG1_x.1 QG1_x.1) (mulS6 QG1_y.1 QG1_y.1)

def R_VG1_num : Poly2S6 :=
  addS6 (addS6 (scaleRatS6 24 T2_VG1_num) (scaleRatS6 6 U3_VG1_num))
        (scaleRatS6 17 W1_VG1_num)

theorem VG1_biharmonic : lap2_VG1_num = [] := by decide +kernel

theorem VG1_R_eq_zero : R_VG1_num = [] := by decide +kernel

theorem VG1_U3_at_10 :
    evalAt10 U3_VG1_num = ⟨594432, -69120⟩ ∧ evalAt10 U3_VG1_num ≠ QS6.zero := by
  decide +kernel

theorem VG1_T2_at_10 : evalAt10 T2_VG1_num = ⟨-207360, 17280⟩ := by decide +kernel

theorem VG1_signs_from_sqrt6_bracket (s : Rat) (hs_lo : 2 < s) (hs_hi : s < 3) :
    (evalAt10 T2_VG1_num).a + (evalAt10 T2_VG1_num).b * s < 0 ∧
    0 < (evalAt10 U3_VG1_num).a + (evalAt10 U3_VG1_num).b * s := by
  rw [VG1_T2_at_10, VG1_U3_at_10.1]
  dsimp only
  grind

end ANA301.PolarizationAndGoursat
