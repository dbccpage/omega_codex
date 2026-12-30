import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.QuadraticForms

noncomputable section

namespace Grand.Tube

open Matrix

def Coord (n : ℕ) : Type := Fin 3 × Fin n × Fin n → ℝ

namespace Coord

variable {n : ℕ} {x y : Coord n} {R R' s η δ : ℝ}

instance : NormedAddCommGroup (Coord n) := inferInstanceAs (NormedAddCommGroup (Fin 3 × Fin n × Fin n → ℝ))
instance : NormedSpace ℝ (Coord n) := inferInstanceAs (NormedSpace ℝ (Fin 3 × Fin n × Fin n → ℝ))
instance : FiniteDimensional ℝ (Coord n) := inferInstanceAs (FiniteDimensional ℝ (Fin 3 × Fin n × Fin n → ℝ))

def entries : Coord n ≃ₗᵢ[ℝ] (Fin 3 × Fin n × Fin n → ℝ) := LinearIsometryEquiv.refl ℝ (Fin 3 × Fin n × Fin n → ℝ)

def g (x : Coord n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => entries x (0, i, j)

def q (x : Coord n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => entries x (1, i, j)

def q' (x : Coord n) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => entries x (2, i, j)

def mk (g q q' : Matrix (Fin n) (Fin n) ℝ) : Coord n := entries.symm fun p => ![g, q, q'] p.1 p.2.1 p.2.2

@[simp] theorem g_mk (g q q' : Matrix (Fin n) (Fin n) ℝ) : (mk g q q').g = g := rfl

@[simp] theorem q_mk (g q q' : Matrix (Fin n) (Fin n) ℝ) : (mk g q q').q = q := rfl

@[simp] theorem q'_mk (g q q' : Matrix (Fin n) (Fin n) ℝ) : (mk g q q').q' = q' := rfl

@[ext] theorem ext (a : x.g = y.g) (b : x.q = y.q) (c : x.q' = y.q') : x = y := by
  refine entries.injective (funext fun ⟨k, i, j⟩ => ?_)
  fin_cases k
  exacts [congr($a i j), congr($b i j), congr($c i j)]

@[simp] theorem g_add (x y : Coord n) : (x + y).g = x.g + y.g := rfl
@[simp] theorem q_add (x y : Coord n) : (x + y).q = x.q + y.q := rfl
@[simp] theorem q'_add (x y : Coord n) : (x + y).q' = x.q' + y.q' := rfl
@[simp] theorem g_sub (x y : Coord n) : (x - y).g = x.g - y.g := rfl
@[simp] theorem q_sub (x y : Coord n) : (x - y).q = x.q - y.q := rfl
@[simp] theorem q'_sub (x y : Coord n) : (x - y).q' = x.q' - y.q' := rfl
@[simp] theorem g_smul (c : ℝ) (x : Coord n) : (c • x).g = c • x.g := rfl
@[simp] theorem q_smul (c : ℝ) (x : Coord n) : (c • x).q = c • x.q := rfl
@[simp] theorem q'_smul (c : ℝ) (x : Coord n) : (c • x).q' = c • x.q' := rfl

theorem abs_entries_le (x : Coord n) (p) : |entries x p| ≤ ‖x‖ := (norm_le_pi_norm (entries x) p).trans (entries.norm_map x).le

theorem abs_g_le (x : Coord n) (i j) : |x.g i j| ≤ ‖x‖ := x.abs_entries_le _
theorem abs_q_le (x : Coord n) (i j) : |x.q i j| ≤ ‖x‖ := x.abs_entries_le _
theorem abs_q'_le (x : Coord n) (i j) : |x.q' i j| ≤ ‖x‖ := x.abs_entries_le _

theorem norm_le (h : 0 ≤ δ) (a : ∀ i j, |x.g i j| ≤ δ) (b : ∀ i j, |x.q i j| ≤ δ) (c : ∀ i j, |x.q' i j| ≤ δ) : ‖x‖ ≤ δ := by
  rw [← entries.norm_map, pi_norm_le_iff_of_nonneg h]
  rintro ⟨k, i, j⟩
  fin_cases k
  exacts [a i j, b i j, c i j]

theorem contDiff_entries {k} (p) : ContDiff ℝ k fun x : Coord n => entries x p := contDiff_pi.1 entries.contDiff p

@[fun_prop] theorem contDiff_g {k} (i j) : ContDiff ℝ k fun x : Coord n => x.g i j := contDiff_entries _
@[fun_prop] theorem contDiff_q {k} (i j) : ContDiff ℝ k fun x : Coord n => x.q i j := contDiff_entries _
@[fun_prop] theorem contDiff_q' {k} (i j) : ContDiff ℝ k fun x : Coord n => x.q' i j := contDiff_entries _
@[fun_prop] theorem continuous_g : Continuous (g (n := n)) := continuous_matrix fun i j => (contDiff_g (k := 0) i j).continuous
@[fun_prop] theorem continuous_q : Continuous (q (n := n)) := continuous_matrix fun i j => (contDiff_q (k := 0) i j).continuous
@[fun_prop] theorem continuous_q' : Continuous (q' (n := n)) := continuous_matrix fun i j => (contDiff_q' (k := 0) i j).continuous

def Q (x : Coord n) : Matrix (Fin n) (Fin n) ℝ := form x.g x.q x.q'

def density (x : Coord n) : ℝ := (√x.Q.det)⁻¹

def act (x : Coord n) (γ : GL (Fin n) ℤ) : Coord n := mk (x.g * ofInt γ.1) ((ofInt γ.1)ᵀ * x.q * ofInt γ.1) x.q'

def flow (x : Coord n) (s : ℝ) : Coord n := mk x.g (s⁻¹ • x.q) (s • x.q')

@[simp] theorem g_act (x : Coord n) (γ) : (x.act γ).g = x.g * ofInt γ.1 := rfl
@[simp] theorem q_act (x : Coord n) (γ) : (x.act γ).q = (ofInt γ.1)ᵀ * x.q * ofInt γ.1 := rfl
@[simp] theorem q'_act (x : Coord n) (γ) : (x.act γ).q' = x.q' := rfl
@[simp] theorem g_flow (x : Coord n) (s) : (x.flow s).g = x.g := rfl
@[simp] theorem q_flow (x : Coord n) (s) : (x.flow s).q = s⁻¹ • x.q := rfl
@[simp] theorem q'_flow (x : Coord n) (s) : (x.flow s).q' = s • x.q' := rfl

@[simp] theorem act_one (x : Coord n) : x.act 1 = x := by ext1 <;> simp

theorem act_act (x : Coord n) (γ γ') : (x.act γ).act γ' = x.act (γ * γ') := by ext1 <;> simp [ofInt_mul, mul_assoc]

@[simp] theorem flow_one (x : Coord n) : x.flow 1 = x := by ext1 <;> simp

theorem flow_flow (x : Coord n) (s s') : (x.flow s).flow s' = x.flow (s * s') := by ext1 <;> simp [smul_smul, mul_comm]

theorem flow_act (x : Coord n) (s γ) : (x.flow s).act γ = (x.act γ).flow s := by ext1 <;> simp

theorem Q_act (x : Coord n) (γ) : (x.act γ).Q = (ofInt γ.1)ᵀ * x.Q * ofInt γ.1 := form_conj (g := x.g) (q := x.q) (q' := x.q') (ofInt γ.1)

theorem quad_act (x : Coord n) (γ t) : quad (x.act γ).Q t = quad x.Q (ofInt γ.1 *ᵥ t) := by rw [Q_act, quad_conj]

@[simp] theorem det_act (x : Coord n) (γ) : (x.act γ).Q.det = x.Q.det := by
  rw [Q_act, det_mul, det_mul, det_transpose]; linear_combination x.Q.det * det_ofInt_sq γ

@[simp] theorem density_act (x : Coord n) (γ) : (x.act γ).density = x.density := by simp [density]

structure Valid (x : Coord n) : Prop where
  q : x.q.PosSemidef
  q' : x.q'.PosSemidef

structure ShapeLE (x : Coord n) (R : ℝ) : Prop extends x.Valid where
  one_le : 1 ≤ R
  lower (t) : t ⬝ᵥ t ≤ R * quad x.Q t
  upper (t) : quad x.Q t ≤ R * (t ⬝ᵥ t)

structure HeightLE (x : Coord n) (R : ℝ) : Prop extends x.ShapeLE R where
  blur (ξ) : quad x.q' ξ ≤ R * (ξ ⬝ᵥ ξ)

theorem Valid.act (h : x.Valid) (γ) : (x.act γ).Valid := ⟨by simpa using h.q.conjTranspose_mul_mul_same (ofInt γ.1), h.q'⟩

theorem Valid.flow (h : x.Valid) (hs : 0 ≤ s) : (x.flow s).Valid := ⟨h.q.smul (inv_nonneg.2 hs), h.q'.smul hs⟩

theorem Valid.posSemidef (h : x.Valid) : x.Q.PosSemidef := form_posSemidef h.q h.q'

theorem Valid.nonneg (h : x.Valid) (t) : 0 ≤ quad x.Q t := quad_nonneg h.posSemidef t

theorem ShapeLE.pos (h : x.ShapeLE R) : 0 < R := zero_lt_one.trans_le h.one_le

theorem ShapeLE.posDef (h : x.ShapeLE R) : x.Q.PosDef := posDef_of_quad h.posSemidef.1 fun t ht =>
  pos_of_mul_pos_right (((dot_nonneg t).lt_of_ne' (by simpa using ht)).trans_le (h.lower t)) h.pos.le

theorem density_pos (h : x.Q.PosDef) : 0 < x.density := inv_pos.2 (Real.sqrt_pos.2 h.det_pos)

theorem ShapeLE.mono (h : x.ShapeLE R) (l : R ≤ R') : x.ShapeLE R' := ⟨h.1, h.one_le.trans l,
  fun t => (h.lower t).trans (mul_le_mul_of_nonneg_right l (h.nonneg t)),
  fun t => (h.upper t).trans (mul_le_mul_of_nonneg_right l (dot_nonneg t))⟩

theorem HeightLE.mono (h : x.HeightLE R) (l : R ≤ R') : x.HeightLE R' :=
  ⟨h.1.mono l, fun t => (h.blur t).trans (mul_le_mul_of_nonneg_right l (dot_nonneg t))⟩

theorem ShapeLE.of_le (h : x.ShapeLE R) (v : y.Valid) (hs : 1 ≤ s) (a : ∀ t, quad x.Q t ≤ s * quad y.Q t)
    (b : ∀ t, quad y.Q t ≤ s * quad x.Q t) : y.ShapeLE (s * R) :=
  ⟨v, one_le_mul_of_one_le_of_one_le hs h.one_le, fun t => by nlinarith [h.lower t, a t, h.pos], fun t => by nlinarith [h.upper t, b t]⟩

theorem Valid.flow_le (h : x.Valid) (hs : 1 ≤ s) (t) : quad (x.flow s).Q t ≤ quad x.Q t := form_flow_le _ h.q h.q' hs t

theorem Valid.le_flow (h : x.Valid) (p : 0 < s) (l : s ≤ R) (hR : 1 ≤ R) (t) : quad x.Q t ≤ R * quad (x.flow s).Q t := by
  have z := (h.flow p.le).nonneg t
  rcases le_total 1 s with a | a
  · exact (le_form_flow _ _ h.q' a t).trans (mul_le_mul_of_nonneg_right l z)
  · have := (h.flow p.le).flow_le ((one_le_inv₀ p).2 a) t
    rw [flow_flow, mul_inv_cancel₀ p.ne', flow_one] at this
    exact this.trans (le_mul_of_one_le_left z hR)

theorem one_le_of_le_of_inv_le (p : 0 < s) (l : s ≤ R) (l' : s⁻¹ ≤ R) : 1 ≤ R :=
  (le_total 1 s).elim (·.trans l) fun a => ((one_le_inv₀ p).2 a).trans l'

theorem ShapeLE.flow (h : x.ShapeLE R) (p : 0 < s) (l : s ≤ R') (l' : s⁻¹ ≤ R') : (x.flow s).ShapeLE (R' * R) :=
  have o := one_le_of_le_of_inv_le p l l'
  h.of_le (h.1.flow p.le) o (h.le_flow p l o) fun t => by
    simpa [flow_flow, p.ne'] using (h.1.flow p.le).le_flow (inv_pos.2 p) l' o t

theorem HeightLE.flow (h : x.HeightLE R) (p : 0 < s) (l : s ≤ R') (l' : s⁻¹ ≤ R') : (x.flow s).HeightLE (R' * R) :=
  ⟨h.1.flow p l l', fun t => by
    rw [q'_flow, quad_smul, mul_assoc]; exact mul_le_mul l (h.blur t) (quad_nonneg h.q' t) (p.le.trans l)⟩

theorem HeightLE.length_le (h : x.HeightLE R) (t) : quad x.q t + (x.g *ᵥ t) ⬝ᵥ (x.g *ᵥ t) ≤ 2 * R ^ 2 * (t ⬝ᵥ t) :=
  (length_le_form x.g h.q h.q' h.pos.le h.blur t).trans <|
    (mul_le_mul (by linarith [h.one_le] : 1 + R ≤ 2 * R) (h.upper t) (h.nonneg t) (by linarith [h.pos])).trans_eq (by ring)

theorem ShapeLE.le_length (h : x.ShapeLE R) (t) : t ⬝ᵥ t ≤ R * (quad x.q t + (x.g *ᵥ t) ⬝ᵥ (x.g *ᵥ t)) :=
  (h.lower t).trans (mul_le_mul_of_nonneg_left (form_le_length _ _ h.q' t) h.pos.le)

theorem ShapeLE.q_le (h : x.ShapeLE R) (t) : quad x.q t ≤ R * (t ⬝ᵥ t) := (quad_le_form x.g _ h.q' t).trans (h.upper t)

theorem HeightLE.norm_le (h : x.HeightLE R) : ‖x‖ ≤ 2 * R := by
  have p := h.pos
  refine Coord.norm_le (by positivity) (fun i j => abs_le_of_sq_le_sq ?_ (by positivity))
    (fun i j => by linarith [abs_entry_le h.q h.q_le i j]) fun i j => by linarith [abs_entry_le h.q' h.blur i j]
  have a := h.length_le (Pi.single j 1)
  have b : x.g i j ^ 2 ≤ _ := le_of_eq_of_le (by simp) (sq_le_dot (x.g *ᵥ Pi.single j 1) i)
  rw [single_dotProduct, Pi.single_eq_same] at a
  nlinarith [quad_nonneg h.q (Pi.single j 1)]

theorem ShapeLE.abs_le (h : x.ShapeLE R) {γ} (h' : (x.act γ).ShapeLE R') (i j) : |(γ.1 i j : ℝ)| ≤ R * R' := by
  have a := h'.upper (Pi.single j 1)
  rw [quad_act, single_dotProduct, Pi.single_eq_same] at a
  have b : (γ.1 i j : ℝ) ^ 2 ≤ _ := le_of_eq_of_le (by simp) ((sq_le_dot (ofInt γ.1 *ᵥ Pi.single j 1) i).trans (h.lower _))
  have c : |(γ.1 i j : ℝ)| ≤ (γ.1 i j : ℝ) ^ 2 := by exact_mod_cast (Int.abs_eq_natAbs _).trans_le (Int.natAbs_le_self_sq (γ.1 i j))
  nlinarith [h.pos]

theorem Valid.near (hx : x.Valid) (hy : y.Valid) (d : ‖y - x‖ ≤ δ) (t) :
    (1 - 2 * n * δ) * quad x.Q t ≤ quad y.Q t + 2 * n * δ * (t ⬝ᵥ t) := by
  obtain ⟨ξ, e, f⟩ := exists_quad_form x.g x.q hx.q' t
  have l := le_quad_form y.g y.q hy.q' t ξ
  have k {A : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, |A i j| ≤ ‖y - x‖) (u w) : -(n * δ * (u ⬝ᵥ u + w ⬝ᵥ w)) ≤ 2 * (u ⬝ᵥ A *ᵥ w) := by
    have := abs_dot_le (fun i j => (h i j).trans d) u w
    rw [Fintype.card_fin] at this; linarith [neg_abs_le (u ⬝ᵥ A *ᵥ w)]
  have a := k (y - x).abs_g_le ξ t
  have b := k (y - x).abs_q_le t t
  have c := k (norm_sub_rev x y ▸ (x - y).abs_q'_le) ξ ξ
  simp only [g_sub, q_sub, q'_sub, sub_mulVec, dotProduct_sub, e, dotProduct_add] at a b c
  have := mul_nonneg (mul_nonneg n.cast_nonneg ((norm_nonneg _).trans d)) (add_nonneg (quad_nonneg hx.q t) (quad_nonneg hx.q' ξ))
  rw [Q, Q, f]; unfold quad at *; linarith

theorem ShapeLE.near (h : x.ShapeLE R) (hy : y.Valid) (d : 8 * n * R * ‖y - x‖ ≤ η) (l : η ≤ 1) (t) :
    quad x.Q t ≤ (1 + η) * quad y.Q t ∧ quad y.Q t ≤ (1 + η) * quad x.Q t := by
  have a := h.1.near hy le_rfl t
  have b := hy.near h.1 (norm_sub_rev x y).le t
  have p : 0 ≤ 2 * n * ‖y - x‖ := by positivity
  have X := h.nonneg t
  have Y := hy.nonneg t
  have e : 2 * n * ‖y - x‖ ≤ η / 4 := by nlinarith [h.one_le]
  have f : 2 * n * ‖y - x‖ * (t ⬝ᵥ t) ≤ η / 4 * quad x.Q t := by nlinarith [mul_le_mul_of_nonneg_left (h.lower t) p]
  have z : 0 ≤ η := by linarith
  have a' : (1 - η / 2) * quad x.Q t ≤ quad y.Q t := by linarith [mul_le_mul_of_nonneg_right e X]
  have b' : (1 - η / 4) * quad y.Q t ≤ (1 + η / 4) * quad x.Q t := by linarith [mul_le_mul_of_nonneg_right e Y]
  have u : quad x.Q t ≤ 2 * quad y.Q t := by linarith [mul_le_mul_of_nonneg_right l X]
  have w : quad y.Q t ≤ 3 * quad x.Q t := by linarith [mul_le_mul_of_nonneg_right l X, mul_le_mul_of_nonneg_right l Y]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left u z], by linarith [mul_le_mul_of_nonneg_left w z]⟩

theorem HeightLE.of_near (h : x.HeightLE R) (hy : y.Valid) (d : 8 * n * R * ‖y - x‖ ≤ 1) : y.HeightLE (2 * R) := by
  refine ⟨h.of_le hy one_le_two (fun t => ?_) fun t => ?_, fun t => ?_⟩
  · linarith [(h.1.near hy d le_rfl t).1]
  · linarith [(h.1.near hy d le_rfl t).2]
  have a := abs_dot_le (y - x).abs_q'_le t t
  rw [← quad, q'_sub, quad_sub, Fintype.card_fin] at a
  have p : 0 ≤ n * ‖y - x‖ := by positivity
  have e : n * ‖y - x‖ ≤ R := by nlinarith [h.one_le]
  linarith [h.blur t, le_abs_self (quad y.q' t - quad x.q' t), mul_le_mul_of_nonneg_right e (dot_nonneg t)]

theorem HeightLE.blur_flow (h : x.HeightLE R) (p : 0 < s) (hR : 1 ≤ R') (l : ∀ t, t ⬝ᵥ t ≤ R' * quad (x.flow s).Q t) (ξ) :
    s * quad x.q' ξ ≤ 4 * R ^ 2 * R' * (ξ ⬝ᵥ ξ) := by
  have r := h.pos
  have X := dot_nonneg ξ
  have z := quad_nonneg h.q' ξ
  rcases le_total s (2 * R * R') with a | a
  · have : 0 ≤ R ^ 2 * R' * (ξ ⬝ᵥ ξ) := by positivity
    linarith [mul_le_mul a (h.blur ξ) z (by positivity)]
  have k (t w) (e : x.g *ᵥ t = x.q' *ᵥ w) : s * (t ⬝ᵥ t) ≤ 2 * R' * quad x.q' w := by
    have b : quad (x.flow s).Q t ≤ _ := quad_form_le x.g (s⁻¹ • x.q) (h.q'.smul p.le) t (s⁻¹ • w)
    rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ p.ne', e, sub_self, quad_smul_vec, quad_smul, quad_smul, zero_dotProduct] at b
    have c : s * quad (x.flow s).Q t ≤ quad x.q t + quad x.q' w := (mul_le_mul_of_nonneg_left b p.le).trans_eq (by field_simp; ring)
    have d := mul_le_mul_of_nonneg_left (c.trans (add_le_add_left (h.q_le t) _)) (zero_le_one.trans hR)
    linarith [mul_le_mul_of_nonneg_left (l t) p.le, mul_le_mul_of_nonneg_right a (dot_nonneg t)]
  have u : IsUnit x.g := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨t, ht, e⟩
    have := k t 0 (by simp [e])
    exact (mul_pos p ((dot_nonneg t).lt_of_ne' (by simpa using ht))).not_ge (by simpa using this)
  obtain ⟨t, e⟩ := mulVec_surjective_iff_isUnit.2 u (x.q' *ᵥ ξ)
  have b : quad x.q' ξ ^ 2 ≤ (ξ ⬝ᵥ ξ) * (2 * R ^ 2 * (t ⬝ᵥ t)) :=
    (dot_sq_le_dot _ _).trans (mul_le_mul_of_nonneg_left (by rw [← e]; linarith [h.length_le t, quad_nonneg h.q t]) X)
  rcases z.eq_or_lt with z | z
  · rw [← z, mul_zero]; positivity
  refine le_of_mul_le_mul_right ?_ z
  linarith [mul_le_mul_of_nonneg_left b p.le, mul_le_mul_of_nonneg_left (k t ξ e) (by positivity : 0 ≤ 2 * R ^ 2 * (ξ ⬝ᵥ ξ))]

end Coord

end Grand.Tube
