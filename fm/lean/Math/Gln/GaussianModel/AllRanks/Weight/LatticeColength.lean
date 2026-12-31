import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' : Type} [VField E] [VField E'] {a b c d d' m p q w x y : E} {X Y : (lin E).Sub Unit} {s r : ℝ} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ]

@[simp] theorem rk_lin_smul (g : 𝔖) : rk (g • X) = rk X := Converse.rk_smul g X

theorem rks_isometry_mul (h : Within 0 0 w) (s : ℝ) (a : E) : rks s (w * a) = rks s a := by simpa using h.rks_mul_left s a

theorem rks_mul_isometry (h : Within 0 0 w) (s : ℝ) (a : E) : rks s (a * w) = rks s a := by simpa using h.rks_mul_right s a

variable (E) in
theorem exists_const_apart (l : 0 ≤ r) (u : r ≤ 1) (z : γ) : ∃ e ∈ consts E, e * e = e ∧ ‖e‖ = r ∧ e ⫫ z := by
  obtain ⟨e, i, n⟩ := exists_idempotent (Const E) l u
  obtain ⟨g, h⟩ := exists_apart_copy e z
  exact ⟨(g • e : Const E), Const.mem _, by rw [← Const.coe_mul, ← smul_mul', i], by simpa, Const.coe_apart h⟩

structure Corner (q : E) {n : ℕ} (a b : Fin n → E) : Prop where
  left (i) : 0 ≤ v (a i)
  right (i) : 0 ≤ v (b i)
  sum : ∑ i, a i * b i = 1
  mul (i j) : b i * a j = if i = j then q else 0
  rank : n * ‖q‖ = 1

theorem exists_corner (i : p * p = p) (h : 0 ≤ v p) (t : p ≠ 0) (z : γ) :
    ∃ f ∈ consts E, f * f = f ∧ f ⫫ p ∧ f ⫫ z ∧ ∃ (n : ℕ) (a b : Fin n → E), Corner (f * p) a b := by
  have t := norm_pos_iff.2 t
  obtain ⟨n, l⟩ := exists_nat_one_div_lt t
  obtain ⟨f, m, j, r, k⟩ := exists_const_apart E (r := 1 / (n + 1) / ‖p‖) (by positivity) ((div_le_one t).2 l.le) (p, z)
  rw [apart_prod] at k
  obtain ⟨U, e, o, u⟩ := exists_matrix_units (Const E) (Fin (n + 1))
  have r : ‖f * p‖ = (n + 1 : ℝ)⁻¹ := by rw [k.1.rank_mul, r]; field_simp
  obtain ⟨w, W, c⟩ := exists_isometry_conj (e := (U 0 0 : E)) (f := f * p) (by simp [← Const.coe_mul, e])
    (IsIdempotentElem.mul_of_commute k.1.commute j i) (v_const_nonneg (Const.mem _)) (v_mul_nonneg (v_const_nonneg m) h) (by simp [u, r])
  obtain ⟨w', x, y, W'⟩ := Valued.Basic.exists_int_inv W
  refine ⟨f, m, j, k.1, k.2, n + 1, fun i => U i 0 * w, fun i => w' * U 0 i, fun _ => v_mul_nonneg (v_const_nonneg (Const.mem _)) W.le,
    fun _ => v_mul_nonneg W' (v_const_nonneg (Const.mem _)), ?_, fun i j => ?_, by rw [r]; push_cast; field_simp⟩
  · simp only [mul_assoc, ← mul_assoc w, x, one_mul, ← Const.coe_mul, e]
    simpa using congrArg (Const.incl E) o
  · rw [mul_assoc, ← mul_assoc _ _ w, ← Const.coe_mul, e]
    split <;> simp [c, ← mul_assoc w' w, y]

namespace Corner

variable {n : ℕ} {a b : Fin n → E} (h : Corner q a b)
include h

theorem smul (g : 𝔖) : Corner (g • q) (g • a) (g • b) := ⟨by simpa using h.left, by simpa using h.right,
  by simp [← smul_mul', ← Finset.smul_sum, h.sum], by simp [← smul_mul', h.mul], by simpa using h.rank⟩

theorem apply_mul (x : E) (i) : b i * ∑ j, a j * x * b j = q * x * b i := by simp [Finset.mul_sum, ← mul_assoc, h.mul]

theorem mul_right (i) : a i * q = a i := by simpa [Finset.sum_mul, mul_assoc, h.mul] using congrArg (· * a i) h.sum

theorem map_mul (x y : E) : (∑ i, a i * x * b i) * ∑ i, a i * y * b i = ∑ i, a i * (x * q * y) * b i := by
  rw [Finset.sum_mul]; congr 1; ext i
  rw [mul_assoc, h.apply_mul]; simp only [mul_assoc]

theorem rks_map (l : q * x = x) (r : x * q = x) (s : ℝ) : rks s (∑ i, a i * x * b i) = n * rks s x := by
  have k (y : E) i j : y * b i * a j = if i = j then y * q else 0 := by simp [mul_assoc, h.mul]
  have o : OrthogonalIdempotents fun i => a i * b i :=
    ⟨fun i => by simp [IsIdempotentElem, ← mul_assoc, k, h.mul_right], fun i j n => by simp [← mul_assoc, k, n]⟩
  have e i : rks s (a i * x * b i) = rks s x := le_antisymm ((rks_mul_int_le (h.right i) ..).trans (rks_int_mul_le (h.left i) ..)) <| by
    simpa [← mul_assoc, k, h.mul, l, r] using (rks_mul_int_le (h.left i) s _).trans (rks_int_mul_le (h.right i) s (a i * x * b i))
  rw [rks_sum_of_blocks o o fun i _ => by simp [v_mul_nonneg (h.left i) (h.right i), ← mul_assoc, k, h.mul_right, mul_assoc _ x q, r]]
  simp [e]

end Corner

theorem exists_square (i : p * p = p) (h : 0 ≤ v p) (a : E) : ∃ w, Within 0 0 w ∧ p * a * w * p = p * a * w := by
  obtain ⟨b, q, -, -, k⟩ := exists_quasi_int (p * a)
  obtain ⟨e, l, j, -, u, n⟩ := exists_part_int i h (norm_nonneg (b * (p * a))) ((rank_mul_le_right ..).trans (rank_mul_le_left ..))
  generalize p * a = x at *
  obtain ⟨w, W, c⟩ := exists_isometry_conj (by rw [mul_assoc, ← mul_assoc x, q]) j k l n.symm
  have : x * w = x * w * e := by rw [mul_assoc, ← c]; simp [← mul_assoc, q]
  exact ⟨w, W, by rw [this, mul_assoc, u]⟩

def HasLaw (X : (lin E).Sub Unit) (a d : E) : Prop := ∀ s, rksQuot s X a = (1 - rk X) * rks s d

theorem exists_hasLaw (t : rk X < 1) (a : E) (z : γ) : ∃ d, HasLaw X a d ∧ d ⫫ z := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨w, W, e⟩ := exists_square h.idem h.int a
  obtain ⟨f, m, i, k, l, n, α, β, c⟩ := exists_corner h.idem h.int (norm_pos_iff.1 (by simpa [h.rank])) (p * a * w)
  obtain ⟨g, o⟩ := exists_apart_copy (∑ i, α i * (f * (p * a * w)) * β i) z
  refine ⟨_, fun s => ?_, o⟩
  rw [rks_smul, c.rks_map (by rw [k.symm.commute.mul_mul_mul_comm, i]; simp [← mul_assoc p, h.idem]) (by rw [l.symm.commute.mul_mul_mul_comm, i, e]),
    rks_const_mul l m, rks_mul_isometry W, h.rksQuot, ← h.rank]
  linear_combination -rks s (p * a) * (c.rank - n * k.rank_mul)

theorem HasLaw.mul (h : HasLaw X a d) (k : HasLaw Y b d') (o : (X, a) ⫫ (Y, b)) (o' : d ⫫ d') : HasLaw (X ⊔ Y) (a * b) (d * d') := by
  obtain ⟨p, x, _⟩ := exists_projAlong_apart (prod_apart.1 o).1
  obtain ⟨q, y, _⟩ := exists_projAlong_apart (X := Y) (z := (p, a)) (by apart!)
  obtain ⟨e, m, -, r, _⟩ := exists_const_apart E (norm_nonneg p) (rank_le_one p) (d, d')
  obtain ⟨f, n, -, t, _⟩ := exists_const_apart E (norm_nonneg q) (rank_le_one q) (d, d', e)
  simp only [apart_prod, prod_apart] at *
  casesm* _ ∧ _
  have u : law (p * a) = law (e * d) := law_eq_iff.2 fun s => by rw [rks_const_mul ‹_› m, ← x.rksQuot, h, r, x.rank]
  have u' : law (q * b) = law (f * d') := law_eq_iff.2 fun s => by rw [rks_const_mul ‹_› n, ← y.rksQuot, k, t, y.rank]
  have l : law (p * a * (q * b)) = law (e * d * (f * d')) := by rw [law_mul (by apart), u, u', ← law_mul (by apart)]
  have c := x.mul y (Apart.commute (by apart))
  intro s
  rw [c.rksQuot, (Apart.commute ‹q ⫫ a›).mul_mul_mul_comm, law_eq_iff.1 l, (Apart.commute ‹f ⫫ d›).symm.mul_mul_mul_comm,
    rks_const_mul (by apart) (mul_mem m n), ← c.rank, Apart.rank_mul (by apart), Apart.rank_mul (by apart), r, t]

def extendedColength (X : (lin E).Sub Unit) (a : E) : ℝ≥0∞ := ∫⁻ s in Ioi 0, .ofReal (1 - rk X - rksQuot s X a)

def colen (X : (lin E).Sub Unit) (a : E) : ℝ := (extendedColength X a).toReal

@[simp] theorem colen_nonneg : 0 ≤ colen X a := ENNReal.toReal_nonneg

@[simp] theorem colen_smul (g : 𝔖) : colen (g • X) (g • a) = colen X a := by simp [colen, extendedColength]

theorem colen_eq_mul {Y : (lin E').Sub Unit} {b : E'} (l : 0 ≤ r) (h : 1 - rk X = r * (1 - rk Y)) (k : ∀ s, rksQuot s X a = r * rksQuot s Y b) :
    colen X a = r * colen Y b := by
  simp [colen, extendedColength, h, k, ← mul_sub, ENNReal.ofReal_mul l, lintegral_const_mul', l]

theorem HasLaw.colen (h : HasLaw X a d) : colen X a = (1 - rk X) * (len d).toReal := by
  rw [colen_eq_mul (Y := ⊥) (b := d) (sub_nonneg.2 (rk_le_one X)) (by simp) (by simpa [HasLaw] using h)]
  simp [Weight.colen, extendedColength, len]

theorem extendedColength_eq {t : ℝ} (h : Within t r a) (l : 0 ≤ r) (X) : extendedColength X a = .ofReal (r * (1 - rk X) - lenQuot r X a) := by
  have i : IntegrableOn (fun _ => 1 - rk X) (Ioc 0 r) := integrableOn_const (by simp)
  rw [extendedColength, ← Ioc_union_Ioi_eq_Ioi l, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_eq_zero measurableSet_Ioi fun s m => by simp [rksQuot_of_within h m.le], add_zero, ← ofReal_integral_eq_lintegral_ofReal,
    integral_sub i (integrableOn_rksQuot ..)]
  exacts [by simp [lenQuot, l], i.sub (integrableOn_rksQuot ..), .of_forall fun s => sub_nonneg.2 (rksQuot_le ..)]

theorem colen_eq {t : ℝ} (h : Within t r a) (l : 0 ≤ r) (X) : colen X a = r * (1 - rk X) - lenQuot r X a := by
  rw [colen, extendedColength_eq h l, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 ((lenQuot_le l ..).trans (by gcongr; exact sub_le_sub_right (rk_le_one _) _))

theorem colen_le (h : Within 0 r a) (X) : colen X a ≤ r * (1 - rk X - rksQuot 0 X a) := by
  have := lenQuot_le_add (X := X) (a := 0) (Y := X) (b := a) (ε := -rksQuot 0 X a) h.le_bound fun s m => by simpa using rksQuot_mono X a m.1.le
  rw [colen_eq h h.le_bound]
  simp only [lenQuot, rksQuot_zero, integral_zero] at this ⊢
  linarith

structure Pads (X : (lin E).Sub Unit) (a d : E) : Prop where
  int : 0 ≤ v d
  rks {s : ℝ} : 0 ≤ s → rks s d = rksQuot s X a + rk X

theorem Pads.len (h : Pads X a d) : len d = extendedColength X a :=
  setLIntegral_congr_fun measurableSet_Ioi fun s m => by rw [h.rks m.le]; ring_nf

theorem pads_add (i : p * p = p) (h : 0 ≤ v p) (n : ‖p‖ = 1 - rk X) (k : 0 ≤ v x) (l : p * x = x) (r : x * p = x) (e : ∀ s, rks s x = rksQuot s X a) :
    Pads X a (x + (1 - p)) := ⟨le_v_add k (Valued.Basic.int_one_sub h), fun o => by
  rw [rks_add_of_blocks h h l (by simp [mul_sub, i]) r (by simp [sub_mul, i]), e, rks_idem (IsIdempotentElem.one_sub i) o, rank_one_sub i, n]; ring⟩

theorem exists_pads (i : 0 ≤ v m) (j : 0 ≤ v a) (n : rk Y = rk X) (l : ∀ b, ran b ≤ X → ran (m * b) ≤ Y) :
    ∃ x y, Pads Y m x ∧ Pads X a y ∧ Pads Y (m * a) (x * y) := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨q, k⟩ := exists_projAlong Y
  obtain ⟨w, W, c⟩ := exists_isometry_conj h.idem k.idem h.int k.int (by rw [h.rank, k.rank, n])
  obtain ⟨u, U, yp⟩ := exists_square h.idem h.int a
  have e : q * m * p = q * m := by simpa [mul_sub, sub_eq_zero, mul_assoc, eq_comm] using (k.ran_le.1 (l _ h.ker.le) : _ = _)
  have px : p * (w * (q * m)) = w * (q * m) := by rw [← mul_assoc, c, mul_assoc, ← mul_assoc q, k.idem]
  have xp : w * (q * m) * p = w * (q * m) := by rw [mul_assoc, e]
  have py : p * (p * a * u) = p * a * u := by simp [← mul_assoc, h.idem]
  have vx := v_mul_nonneg W.le (v_mul_nonneg k.int i)
  have vy := v_mul_nonneg (v_mul_nonneg h.int j) U.le
  refine ⟨_, _, pads_add h.idem h.int (n ▸ h.rank) vx px xp fun s => by rw [rks_isometry_mul W, k.rksQuot],
    pads_add h.idem h.int h.rank vy py yp fun s => by rw [rks_mul_isometry U, h.rksQuot], ?_⟩
  convert pads_add (X := Y) (a := m * a) h.idem h.int (n ▸ h.rank) (v_mul_nonneg vx vy) (by rw [← mul_assoc, px]) (by rw [mul_assoc, yp]) fun s => ?_ using 1
  · simp only [add_mul, mul_add, mul_sub, sub_mul, xp, py, h.idem, one_mul, mul_one]; abel
  · rw [mul_assoc, rks_isometry_mul W, k.rksQuot]; simp only [← mul_assoc, e, rks_mul_isometry U]

theorem colen_mul (i : Within 0 r m) (j : Within 0 s a) (n : rk Y = rk X) (l : ∀ b, ran b ≤ X → ran (m * b) ≤ Y) :
    colen Y (m * a) = colen Y m + colen X a := by
  obtain ⟨x, y, p, q, k⟩ := exists_pads i.le j.le n l
  rw [colen, ← k.len, len_mul p.int q.int, p.len, q.len]
  exact ENNReal.toReal_add (by simp [extendedColength_eq i i.le_bound]) (by simp [extendedColength_eq j j.le_bound])

theorem rksQuot_sylvester (i : 0 ≤ v m) (j : 0 ≤ v a) (n : rk Y = rk X) (l : ∀ b, ran b ≤ X → ran (m * b) ≤ Y) (s r : ℝ) :
    rksQuot s Y m + rksQuot r X a ≤ 1 - rk X + rksQuot (s + r) Y (m * a) := by
  have := rksQuot_nonneg (s + r) Y (m * a)
  obtain u | u := lt_or_ge s 0
  · linarith [rksQuot_eq_zero i u Y, rksQuot_le r X a]
  obtain w | w := lt_or_ge r 0
  · linarith [rksQuot_eq_zero j w X, rksQuot_le s Y m]
  obtain ⟨x, y, p, q, k⟩ := exists_pads i j n l
  linarith [rks_sylvester s r x y, p.rks u, q.rks w, k.rks (add_nonneg u w)]

end Grand.Weight
