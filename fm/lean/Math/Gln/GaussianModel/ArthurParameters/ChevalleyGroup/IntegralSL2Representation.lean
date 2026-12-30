import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.MatrixExponential
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.SL2
import Mathlib.RingTheory.LocalProperties.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix
open scoped Nat MatrixGroups
variable {n R S K : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field K]

def diagGL : (n → Rˣ) →* GL n R := (Units.map (diagonalRingHom n R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem coe_diagGL (z : n → Rˣ) : (diagGL z).1 = diagonal fun a => (z a).1 := rfl

variable (n) in
structure Triple where
  h : n → ℤ
  (e f : Matrix n n ℤ)
  wt_e : Homog h 2 e
  wt_f : Homog h (-2) f
  lie : e * f - f * e = diagonal h
  dvd_e (k a b) : (k ! : ℤ) ∣ (e ^ k) a b
  dvd_f (k a b) : (k ! : ℤ) ∣ (f ^ k) a b

namespace Triple
variable (T : Triple n)

def symm : Triple n where
  h := -T.h
  e := T.f
  f := T.e
  wt_e a b ne := by have := T.wt_f a b ne; simp; omega
  wt_f a b ne := by have := T.wt_e a b ne; simp; omega
  lie := by rw [← neg_sub, T.lie, diagonal_neg]; rfl
  dvd_e := T.dvd_f
  dvd_f := T.dvd_e

@[simp] theorem symm_symm : T.symm.symm = T := by simp [symm]
theorem divided : Divided T.e := ⟨T.wt_e.isNilpotent, T.dvd_e⟩
theorem divided_f : Divided T.f := T.symm.divided

def x (c : R) : GL n R := ⟨exp T.e c, exp T.e (-c), by simp [← T.divided.exp_add], by simp [← T.divided.exp_add]⟩
def d (z : Rˣ) : GL n R := diagGL fun a => z ^ T.h a
def w : GL n R := T.x 1 * T.symm.x (-1) * T.x 1

theorem x_add (c d : R) : T.x (c + d) = T.x c * T.x d := Units.ext (T.divided.exp_add c d)
@[simp] theorem x_zero : T.x (0 : R) = 1 := Units.ext exp_zero
theorem d_mul (y z : Rˣ) : T.d (y * z) = T.d y * T.d z := by simp only [d, ← map_mul, mul_zpow]; rfl
@[simp] theorem d_one : T.d (1 : Rˣ) = 1 := by simp only [d, _root_.one_zpow]; exact map_one _

theorem coe_w : (T.w : GL n R).1 = intMap R (T.w : GL n ℤ).1 := by
  simp only [w, x, Units.val_mul, intMap, RingHom.mapMatrix_apply, Matrix.map_mul, map_exp, map_neg, map_one]

theorem semiconj_w : SemiconjBy T.w.1 T.e (-T.f) ∧ SemiconjBy T.w.1 (diagonal T.h) (-diagonal T.h) := by
  have he : diagonal T.h * T.e - T.e * diagonal T.h = _ := T.wt_e.lie
  have hf : diagonal T.h * T.f - T.f * diagonal T.h = _ := T.wt_f.lie
  have ef := T.lie
  generalize diagonal T.h = h at *
  have ue := T.divided.exp_mul (Y := T.e) (Z := 0) (W := 0) (by simp) (by simp) (by simp)
  have uh := T.divided.exp_mul (Y := h) (Z := -(T.e + T.e)) (W := 0) (by linear_combination (norm := abel) -he) (by noncomm_ring) (by simp)
  have uf := T.divided.exp_mul (W := -T.e) ef (by linear_combination (norm := abel) -he) (by simp)
  have vh := T.divided_f.neg.exp_mul (Y := h) (Z := -(T.f + T.f)) (W := 0) (by linear_combination (norm := noncomm_ring) hf) (by noncomm_ring) (by simp)
  have ve := T.divided_f.neg.exp_mul (Y := T.e) (Z := h) (W := -T.f) (by rw [← ef]; noncomm_ring)
    (by linear_combination (norm := noncomm_ring) hf) (by simp)
  rw [T.divided_f.exp_neg] at vh ve
  rw [show T.w.1 = exp T.e (1 : ℤ) * exp T.f (-1) * exp T.e 1 from rfl]
  constructor
  · convert (((ue.add_right uh).add_right uf.neg_right).mul_left ve).mul_left (by simpa using ue) using 1; abel
  · convert (((uh.add_right (uf.add_right uf).neg_right).add_right
      (let p := (ue.add_right uh).add_right uf.neg_right; (p.add_right p).neg_right)).mul_left
      ((by simpa only [add_zero] using vh : SemiconjBy _ h (h + -(T.f + T.f))).add_right (ve.add_right ve).neg_right)).mul_left
      (by simpa only [add_zero] using uh) using 1
    abel

theorem h_w {a b} (ne : (T.w : GL n R) a b ≠ 0) : T.h a = -T.h b := by
  have := congr($(T.semiconj_w.2.eq) a b)
  simp only [diagonal_neg, mul_diagonal, diagonal_mul] at this
  exact mul_left_cancel₀ (a := (T.w : GL n ℤ) a b) (fun e => ne (by rw [coe_w]; simp [e])) (by linarith)

theorem diag_mul_x {k : n → ℤ} {j} (h : ∀ a b, T.h a - T.h b = 2 → k a = j + k b) (z : Rˣ) (c : R) :
    diagGL (z ^ k ·) * T.x c = T.x ((z ^ j).1 * c) * diagGL (z ^ k ·) :=
  Units.ext (diagonal_mul_exp (z := (z ^ k ·)) (fun a b ne => by simp only [h a b (T.wt_e a b ne), _root_.zpow_add]) c)

theorem diag_mul_w {y z : n → Rˣ} (h : ∀ a b, T.h a = -T.h b → y a = z b) : diagGL y * T.w = T.w * diagGL z := by
  ext a b
  simp only [Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal]
  classical
  exact if e : (T.w : GL n R) a b = 0 then by simp [e] else by rw [h a b (T.h_w e), mul_comm]

theorem x_y_x (z : Rˣ) : T.x z.1 * T.symm.x (-z⁻¹.1) * T.x z.1 = T.d z * T.w := by
  have p : SemiconjBy _ _ _ := T.diag_mul_x (k := (T.h · / 2)) (j := 1) (by omega) z 1
  have q : SemiconjBy _ _ _ := T.symm.diag_mul_x (k := (T.h · / 2)) (j := -1) (by simp [symm]; omega) z (-1)
  have r := T.diag_mul_w (y := fun a => z ^ (-T.h a / 2)) (z := fun a => z ^ (T.h a / 2)) (by simp +contextual)
  refine mul_right_cancel (b := diagGL fun a => z ^ (T.h a / 2)) ?_
  rw [mul_assoc (T.d z), ← r, ← mul_assoc (T.d z), d, ← map_mul]
  convert ((p.mul_right q).mul_right p).eq.symm using 2
  · simp
  · congr 1; ext1 a; simp only [Pi.mul_apply, ← _root_.zpow_add]; congr 1; omega
  · rfl

theorem x_mul_y {b c : K} {u : Kˣ} (e : u = 1 + b * c) : T.x b * T.symm.x c = T.symm.x (c / u) * T.d u * T.x (b / u) := by
  obtain rfl | ne := eq_or_ne c 0
  · obtain rfl : u = 1 := Units.ext (by simpa using e)
    simp
  lift c to Kˣ using ne.isUnit
  have y (c : Kˣ) : T.symm.x c.1 = T.x c.1⁻¹ * (T.d (-c⁻¹) * T.w) * T.x c.1⁻¹ := by
    rw [← x_y_x]; simp only [← mul_assoc, ← x_add]; simp [mul_assoc, ← x_add]
  have p (s : K) (g : GL n K) : T.x s * (T.d u * g) = T.d u * (T.x (s / u.1 ^ 2) * g) := by
    simp only [← mul_assoc, d, T.diag_mul_x (k := T.h) (j := 2) (by omega)]
    congr 3; simp; field_simp
  have q (g) : T.w * (T.d u * g) = T.d u⁻¹ * (T.w * g) := by
    simp only [← mul_assoc, d]; rw [T.diag_mul_w]; simp +contextual
  rw [← Units.val_div_eq_div_val c u, y, y]
  simp only [mul_assoc, p, q, ← x_add]
  simp only [← mul_assoc (T.d _) (T.d _), ← mul_assoc (T.x _) (T.x _), ← x_add, ← d_mul]
  congr 2
  · simp; field_simp; rw [e]; ring
  · congr 1; ext; simp; field_simp
  · congr 2; simp; field_simp; rw [e]; ring

def mean (a b : n) : ℤ := T.h a / 2 + (T.h b - T.h b / 2)

theorem gauss_apply (s t : K) (z : Kˣ) (a b) :
    (T.symm.x (t / z) * T.d z * T.x (s / z)) a b = z.1 ^ T.mean a b * (exp T.f t * exp T.e s) a b := by
  have p := T.diag_mul_x (k := fun a => T.h a - T.h a / 2) (j := 1) (by omega) z (s / z)
  have q := T.symm.diag_mul_x (k := (T.h · / 2)) (j := -1) (by simp [symm]; omega) z t
  rw [show (z ^ (1 : ℤ)).1 * (s / z) = s by simp; field_simp] at p
  rw [show (z ^ (-1 : ℤ)).1 * t = t / z by simp; field_simp] at q
  have r : T.d z = diagGL (fun a => z ^ (T.h a / 2)) * diagGL fun a => z ^ (T.h a - T.h a / 2) := by
    rw [d, ← map_mul]; congr 1; ext1 a; simp [← _root_.zpow_add]
  rw [r, ← mul_assoc, ← q, mul_assoc, p, ← mul_assoc, mul_assoc _ _ (T.x s)]
  simp only [Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal, mean, zpow_add₀ z.ne_zero, Units.val_zpow_eq_zpow_val, x, symm]
  ring

def mat (m : SL(2, R)) : Matrix n n R := of fun a b =>
  if 0 ≤ T.mean a b then m 0 0 ^ (T.mean a b).toNat * (exp T.f (m 1 0) * exp T.e (m 0 1)) a b
  else m 1 1 ^ (-T.mean a b).toNat * (exp T.e (m 0 1) * exp T.f (m 1 0)) a b

theorem map_mat (f : R →+* S) (m) : (T.mat m).map f = T.mat (m.map f) := by
  ext a b
  simp [mat, apply_ite f, mul_apply, exp_apply]

theorem mat_eq {m : SL(2, K)} (p : m 0 0 ≠ 0) (q : m 1 1 ≠ 0) :
    T.mat m = (T.symm.x (m 1 0 / m 0 0) * T.d (.mk0 _ p) * T.x (m 0 1 / m 0 0)).1 := by
  ext a b
  refine .trans ?_ (T.gauss_apply _ _ (.mk0 _ p) a b).symm
  rw [mat, of_apply]
  split_ifs with h
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]; rfl
  have := T.x_mul_y (b := m 0 1) (c := m 1 0) (u := .mk0 _ (mul_ne_zero p q)) (sub_eq_iff_eq_add.1 (SL2.det_eq m))
  rw [show (exp T.e (m 0 1) * exp T.f (m 1 0)) a b = _ from congr(($this).1 a b), gauss_apply, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  simp only [Units.val_mk0, mul_zpow, _root_.zpow_neg]
  field_simp

theorem mat_mul_generic {m m' : SL(2, K)} (p : ∀ i, m i i ≠ 0) (q : ∀ i, m' i i ≠ 0) (r : ∀ i, (m * m') i i ≠ 0) :
    T.mat (m * m') = T.mat m * T.mat m' := by
  rw [T.mat_eq (p 0) (p 1), T.mat_eq (q 0) (q 1), T.mat_eq (r 0) (r 1), ← Units.val_mul]
  congr 1
  obtain ⟨p0, q0, r0⟩ : _ ∧ _ ∧ _ := ⟨p 0, q 0, r 0⟩
  have g := T.x_mul_y (b := m 0 1 / m 0 0) (c := m' 1 0 / m' 0 0) (u := .mk0 _ r0 / (.mk0 _ p0 * .mk0 _ q0))
    (by simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, SL2.mul_apply]; field_simp)
  have dy (z : Kˣ) (c : K) (g) : T.d z * (T.symm.x c * g) = T.symm.x (c / z ^ 2) * (T.d z * g) := by
    simp only [← mul_assoc, d, T.symm.diag_mul_x (k := T.h) (j := -2) (by simp [symm]; omega)]
    congr 3; simp; field_simp
  have xd (z : Kˣ) (c : K) (g) : T.x c * (T.d z * g) = T.d z * (T.x (c / z ^ 2) * g) := by
    simp only [← mul_assoc, d, T.diag_mul_x (k := T.h) (j := 2) (by omega)]
    congr 3; simp; field_simp
  simp only [mul_assoc]
  rw [← mul_assoc (T.x _), g]
  simp only [mul_assoc, dy, xd, ← x_add]
  simp only [← mul_assoc (T.d _) (T.d _), ← mul_assoc (T.symm.x _) (T.symm.x _), ← x_add, ← d_mul,
    Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
  congr 2
  · field_simp; simp only [SL2.mul_apply]; linear_combination m' 1 0 * SL2.det_eq m
  · congr 1; ext; simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]; field_simp
  · congr 1; field_simp; simp only [SL2.mul_apply]; linear_combination m 0 1 * SL2.det_eq m'

theorem mat_mul_local [IsLocalRing R] (m m' : SL(2, R)) : T.mat (m * m') = T.mat m * T.mat m' := by
  have lift (m : SL(2, R)) : ∃ l : SL(2, MvPolynomial R ℤ),
      l.map (MvPolynomial.eval₂Hom (Int.castRingHom R) id) = m ∧ l.map MvPolynomial.constantCoeff = 1 := by
    obtain ⟨a, b, c, d, rfl⟩ := SL2.exists_word m
    exact ⟨SL2.lower (.X a) * (SL2.upper (.X b) * SL2.lower (.X c) * SL2.upper (.X d)), by simp, by simp⟩
  obtain ⟨⟨l, rfl, e⟩, l', rfl, e'⟩ := And.intro (lift m) (lift m')
  simp only [← map_mul, ← map_mat, ← Matrix.map_mul]
  have inj := IsFractionRing.injective (MvPolynomial R ℤ) (FractionRing (MvPolynomial R ℤ))
  have ne (l : SL(2, MvPolynomial R ℤ)) (e : l.map MvPolynomial.constantCoeff = 1) (i) : l.map (algebraMap _ (FractionRing (MvPolynomial R ℤ))) i i ≠ 0 :=
    (map_ne_zero_iff _ inj).2 fun h : l i i = 0 => by simpa [h] using congr($e i i)
  congr 1
  apply map_injective inj
  simp only [Matrix.map_mul, map_mat, map_mul]
  exact T.mat_mul_generic (ne l e) (ne l' e') (by rw [← map_mul]; exact ne _ (by simp [e, e']))

theorem mat_mul (m m' : SL(2, R)) : T.mat (m * m') = T.mat m * T.mat m' := by
  ext a b
  refine sub_eq_zero.1 (eq_zero_of_localization _ fun J _ => ?_)
  have := T.mat_mul_local (m.map (algebraMap R (Localization.AtPrime J))) (m'.map (algebraMap R _))
  simp only [← map_mul, ← map_mat, ← Matrix.map_mul] at this
  exact (map_sub _ _ _).trans (sub_eq_zero.2 congr($this a b))

def sl : SL(2, R) →* GL n R := MonoidHom.toHomUnits ⟨⟨T.mat, by ext; simp [mat]⟩, T.mat_mul⟩

theorem coe_sl (m : SL(2, R)) : (T.sl m).1 = T.mat m := rfl
theorem sl_upper (c : R) : T.sl (SL2.upper c) = T.x c := by ext; simp [coe_sl, mat, x]
theorem sl_lower (c : R) : T.sl (SL2.lower c) = T.symm.x c := by ext; simp [coe_sl, mat, x, symm]
theorem sl_weyl : T.sl SL2.weyl = (T.w : GL n R) := by simp [SL2.weyl_eq, sl_upper, sl_lower, w]

theorem sl_diag (z : Rˣ) : T.sl (SL2.diag z) = T.d z := by
  simpa [sl_upper, sl_lower, sl_weyl, x_y_x] using congr(T.sl $(SL2.diag_mul_weyl z))

theorem diag_mul_sl {z : n → Rˣ} {u : Rˣ} (p : ∀ a b, T.e a b ≠ 0 → z a = u * z b) (q : ∀ a b, T.f a b ≠ 0 → z a = u⁻¹ * z b) (m) :
    diagGL z * T.sl m = T.sl (SL2.twist u m) * diagGL z := by
  have p : SemiconjBy _ _ _ := diagonal_mul_exp p (m 0 1)
  have q : SemiconjBy _ _ _ := diagonal_mul_exp q (m 1 0)
  ext a b
  have r := congr($((p.mul_right q).eq) a b)
  have s := congr($((q.mul_right p).eq) a b)
  simp only [Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal, coe_sl, mat, of_apply] at r s ⊢
  split_ifs
  · rw [mul_left_comm, s]; simp [mul_assoc]
  · rw [mul_left_comm, r]; simp [mul_assoc]

end Triple
end ArthurParameters.Chevalley
