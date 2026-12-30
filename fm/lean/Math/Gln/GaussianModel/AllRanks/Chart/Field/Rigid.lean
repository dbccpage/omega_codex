import Gln.GaussianModel.AllRanks.Chart.CoordinateBoxes
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs

namespace Grand.Tube
open Matrix NumberField
noncomputable section
variable {n : ℕ} {R C : ℝ} {x y : Coord n}

namespace OverField

theorem sum_sq_le {D : Matrix (Fin n) (Fin n) ℝ} (a : D.trace = 0) (b : (D * D).trace = 0) (h : ∀ u, 0 ≤ quad (1 + D) u) :
    ∑ i, ∑ j, D i j ^ 2 ≤ 2 * (n * (n + 1)) ^ 2 := by
  have p (i) : 0 ≤ 1 + D i i := by simpa using h (Pi.single i 1)
  have u (i) : 1 + D i i ≤ n := (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i)).trans_eq <| by
    simpa [Finset.sum_add_distrib, trace] using a
  have e (i j) : (D i j + D j i) ^ 2 ≤ (2 * (n + 1)) ^ 2 := by
    have k (s : ℝ) := h (Pi.single i 1 + s • Pi.single j 1)
    simp only [quad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_single_one,
      single_one_dotProduct, col_apply, Matrix.add_apply, one_apply_eq, smul_eq_mul] at k
    obtain rfl | z := eq_or_ne i j
    · apply sq_le_sq' <;> linarith [p i, u i]
    · simp only [one_apply_ne z, one_apply_ne' z] at k
      apply sq_le_sq' <;> linarith [k 1, k (-1), u i, u j]
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e i j
  simp only [trace, diag, mul_apply] at b
  simp only [add_sq (D _ _), Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  rw [Finset.sum_comm (f := fun i j => D j i ^ 2)] at s
  linarith

theorem dot_mulVec_le (D : Matrix (Fin n) (Fin n) ℝ) (u) : (D *ᵥ u) ⬝ᵥ (D *ᵥ u) ≤ (∑ i, ∑ j, D i j ^ 2) * (u ⬝ᵥ u) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa only [mulVec, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq .univ (D i) u

theorem abs_trace_lt {D : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, (n + 1) ^ 2 * ((D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ u ⬝ᵥ u) : |D.trace| < 1 := by
  have e (i) : |D i i| ≤ (n + 1 : ℝ)⁻¹ := abs_le_of_sq_le_sq (by
    have := h (Pi.single i 1)
    grw [← sq_le_dot (D *ᵥ _) i] at this
    rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]; simpa using this) (by positivity)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => e i)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_lt_iff₀ (by positivity)]; linarith

theorem eq_zero_of_skew (h : x.ShapeLE R) {δ : Matrix (Fin n) (Fin n) ℤ} (small : ∀ t, (n + 1) ^ 2 * quad x.Q (ofInt δ *ᵥ t) ≤ quad x.Q t)
    (skew : ∀ t, 0 ≤ quad x.Q t + 2 * (n + 1) ^ 2 * R * (t ⬝ᵥ x.Q *ᵥ ofInt δ *ᵥ t)) : δ = 0 := by
  obtain ⟨P, e⟩ := exists_gram h.posDef.posSemidef
  have r := h.pos
  lift P to GL (Fin n) ℝ using isUnit_of_mul_isUnit_right (e ▸ h.posDef.isUnit)
  have dot (s t) : s ⬝ᵥ x.Q *ᵥ t = (P.1 *ᵥ s) ⬝ᵥ (P.1 *ᵥ t) := by rw [e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have on := mulVec_surjective_iff_isUnit.2 P.isUnit
  obtain ⟨D, hD⟩ : ∃ D, D = P.1 * ofInt δ * P⁻¹.1 := ⟨_, rfl⟩
  have app (t) : D *ᵥ P.1 *ᵥ t = P.1 *ᵥ ofInt δ *ᵥ t := by rw [hD, mulVec_mulVec, Units.inv_mul_cancel_right, mulVec_mulVec]
  have s : ∀ u, (n + 1) ^ 2 * ((D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ u ⬝ᵥ u := on.forall.2 fun t => by simpa only [app, quad, dot] using small t
  have zero (a : Matrix (Fin n) (Fin n) ℤ) {E} (e : E = P.1 * ofInt a * P⁻¹.1) (l : |E.trace| < 1) : E.trace = 0 := by
    rw [e, trace_units_conj, show (ofInt a).trace = a.trace by simp [trace]] at l ⊢
    exact_mod_cast Int.abs_lt_one_iff.1 (mod_cast l)
  have b := zero (δ * δ) (E := D * D) (by simp only [hD, ofInt_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]) <| abs_trace_lt fun u => by
    rw [← mulVec_mulVec]; exact (s _).trans ((le_mul_of_one_le_left (dot_nonneg _) (one_le_pow₀ (by simp))).trans (s u))
  have k := sum_sq_le (D := (2 * (n + 1) ^ 2 * R) • D) (by simp [zero δ hD (abs_trace_lt s)]) (by simp [b]) <| on.forall.2 fun t => by
    rw [quad_add, quad_smul, quad_one]; simpa only [quad, app, dot] using skew t
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow _ (D _ _), ← Finset.mul_sum] at k
  have k : 2 * (R ^ 2 * ∑ i, ∑ j, D i j ^ 2) ≤ 1 := le_of_mul_le_mul_left (a := 2 * ((n + 1 : ℝ) * (n + 1)) ^ 2)
    (by have : 2 * ((n : ℝ) * (n + 1)) ^ 2 ≤ 2 * ((n + 1) * (n + 1)) ^ 2 := by gcongr; linarith
        linarith) (by positivity)
  refine ext_of_mulVec_single fun j => .trans (by_contra fun z => ?_) (zero_mulVec _).symm
  have l := dot_mulVec_le D (P.1 *ᵥ Pi.single j 1)
  rw [app, ← dot, ← dot, ← quad, ← quad] at l
  have o := (one_le_dot z).trans (h.lower _)
  grw [← ofInt_mulVec, pt_single, l, h.upper] at o
  simp only [single_one_dotProduct, Pi.single_eq_same] at o; linarith

structure Acts (x : Coord n) (A ρ : Matrix (Fin n) (Fin n) ℝ) (C τ : ℝ) : Prop where
  g : x.g * ρ = A * x.g
  q (t) : 2 * (t ⬝ᵥ x.q *ᵥ ρ *ᵥ t) = τ * quad x.q t
  le : |τ| ≤ C
  Q (t) : quad x.Q (ρ *ᵥ t) ≤ C * quad x.Q t

variable {A ρ ρ' : Matrix (Fin n) (Fin n) ℝ} {τ τ' : ℝ} {b : Box n}

theorem Acts.near (h : Acts y A ρ' C τ') (hx : x ∈ b) (hy : y ∈ b) (t) : quad x.Q (ρ' *ᵥ t) ≤ 2 * C * quad x.Q t := by
  have o := (abs_nonneg _).trans h.le
  grw [Box.quad_le hx hy, h.Q, Box.quad_le hy hx]
  linarith [mul_nonneg o (hx.1.nonneg t)]

theorem Acts.skew (h : Acts x A ρ C τ) (h' : Acts y A ρ' C τ') (hx : x ∈ b) (hy : y ∈ b) (o : 1 ≤ C) (l : τ ≤ τ')
    (hA : ∀ ξ, (Aᵀ *ᵥ ξ) ⬝ᵥ (Aᵀ *ᵥ ξ) ≤ C * (ξ ⬝ᵥ ξ)) (t) : 0 ≤ C * quad x.Q t + b.height * (t ⬝ᵥ x.Q *ᵥ (ρ' - ρ) *ᵥ t) := by
  obtain ⟨ξ, e, s⟩ := exists_quad_form x.g x.q hx.1.q' t
  have p : (1 + x.q').PosDef := PosDef.one.add_posSemidef hx.1.q'
  have split (u) : t ⬝ᵥ x.Q *ᵥ u = t ⬝ᵥ x.q *ᵥ u + ξ ⬝ᵥ x.g *ᵥ u := by
    rw [Coord.Q, form, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t x.gᵀ, vecMul_transpose, dot_symm p.inv.1,
      show x.g *ᵥ t = (1 + x.q') *ᵥ ξ by rw [e, add_mulVec, one_mulVec], mulVec_mulVec, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mulVec, dotProduct_comm ξ]
  have H := b.one_le
  have Q0 := hx.1.nonneg t
  have low := (Box.heightLE hx).lower
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * b.height * (2 * C * quad x.Q t) := ⟨_, rfl⟩
  have c0 := le_mul_of_one_le_left Q0 o
  have c1 : C * quad x.Q t ≤ T := by nlinarith
  have a0 : ξ ⬝ᵥ ξ ≤ quad x.Q t := by rw [Coord.Q]; linarith [quad_nonneg hx.1.q t, quad_nonneg hx.1.q' ξ]
  have a1 : t ⬝ᵥ t ≤ T := (low t).trans (by rw [hT]; gcongr; linarith)
  have a2 : (ρ' *ᵥ t) ⬝ᵥ (ρ' *ᵥ t) ≤ T := by grw [low, h'.near hx hy, hT]
  have a3 : (Aᵀ *ᵥ ξ) ⬝ᵥ (Aᵀ *ᵥ ξ) ≤ T := by grw [hA, a0, c1]
  have est {g : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, |g i j| ≤ ‖y - x‖) {u v} (a : u ⬝ᵥ u ≤ T) (b : v ⬝ᵥ v ≤ T) : |u ⬝ᵥ g *ᵥ v| ≤ n * ‖y - x‖ * T := by
    have := abs_dot_le h u v
    grw [a, b, Fintype.card_fin] at this; linarith
  have e1 := (abs_le.1 (est (y - x).abs_q_le a1 a2)).2
  have e2 := (abs_le.1 (est (y - x).abs_g_le (a0.trans (c0.trans c1)) a2)).2
  have e3 := (abs_le.1 (est (y - x).abs_g_le a3 a1)).1
  have e4 : |τ' * (t ⬝ᵥ (y - x).q *ᵥ t)| ≤ n * ‖y - x‖ * T := by
    have k := abs_dot_le (y - x).abs_q_le t t
    grw [low t, Fintype.card_fin] at k
    grw [abs_mul, h'.le, hT]
    linarith [mul_le_mul_of_nonneg_left k (zero_le_one.trans o), show 0 ≤ C * |t ⬝ᵥ (y - x).q *ᵥ t| by positivity]
  replace e4 := (abs_le.1 e4).1
  have f {x : Coord n} {ρ τ} (h : Acts x A ρ C τ) : (Aᵀ *ᵥ ξ) ⬝ᵥ x.g *ᵥ t = ξ ⬝ᵥ x.g *ᵥ ρ *ᵥ t := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.g]
  simp only [Coord.q_sub, Coord.g_sub, sub_mulVec, dotProduct_sub, f h, f h'] at e1 e2 e3 e4
  have k : -(4 * (n * ‖y - x‖ * T)) ≤ t ⬝ᵥ x.Q *ᵥ (ρ' - ρ) *ᵥ t := by
    have u := h.q t
    have v := h'.q t
    have w := mul_le_mul_of_nonneg_right l (quad_nonneg hx.1.q t)
    simp only [quad] at u v w
    rw [split]; simp only [sub_mulVec, mulVec_sub, dotProduct_sub]
    linarith [show 0 ≤ n * ‖y - x‖ * T by rw [hT]; positivity]
  have r : 16 * n * b.height ^ 2 * ‖y - x‖ ≤ 1 := by
    grw [norm_sub_le_norm_sub_add_norm_sub y b.center x, norm_sub_rev _ x, hx.2, hy.2, radius]
    field_simp; nlinarith [show (0 : ℝ) ≤ n by positivity, mul_le_mul_of_nonneg_left H (sq_nonneg (n + 1 : ℝ))]
  grw [← k, hT]
  linarith [mul_le_mul_of_nonneg_right r (Q0.trans c0)]

theorem Acts.eq_zero (h : Acts x A ρ C τ) (h' : Acts y A ρ' C τ') (hx : x ∈ b) (hy : y ∈ b) (o : 1 ≤ C)
    (hA : ∀ ξ, (Aᵀ *ᵥ ξ) ⬝ᵥ (Aᵀ *ᵥ ξ) ≤ C * (ξ ⬝ᵥ ξ)) {m : ℝ} (hm : 6 * (n + 1) ^ 2 * C ≤ m) {δ} (e : ρ' - ρ = m • ofInt δ) : δ = 0 := by
  wlog l : τ ≤ τ' generalizing x y ρ ρ' τ τ' δ
  · exact neg_eq_zero.1 (this h' h hy hx (by rw [← neg_sub, e]; ext; simp) (le_of_not_ge l))
  have m1 : 1 ≤ m := by nlinarith [one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ n + 1 by simp)]
  refine eq_zero_of_skew (Box.heightLE hx).toShapeLE (fun t => ?_) fun t => ?_ <;> have Q0 := hx.1.nonneg t
  · have k := quad_sub_le hx.1.posSemidef (ρ' *ᵥ t) (ρ *ᵥ t)
    grw [← sub_mulVec, e, smul_mulVec, quad_smul_vec, h'.near hx hy, h.Q] at k
    refine le_of_mul_le_mul_left (a := m ^ 2) ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (n + 1 : ℝ)), mul_le_mul_of_nonneg_right (hm.trans (le_self_pow₀ m1 two_ne_zero)) Q0]
  · have k := h.skew h' hx hy o l hA t
    rw [e, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
    refine le_of_mul_le_mul_left (a := m) ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (n + 1 : ℝ)), mul_le_mul_of_nonneg_right hm Q0, show 0 ≤ (n + 1) ^ 2 * C * quad x.Q t by positivity]

end OverField

variable [HasField n]

variable (n) in
abbrev FieldAction := Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ

def FieldAction.on (ρ : FieldAction n) (R : Type) [CommRing R] [Algebra ℚ R] : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) R := (Algebra.ofId ℚ R).mapMatrix.comp ρ

theorem FieldAction.on_eq (ρ : FieldAction n) (R : Type) [CommRing R] [Algebra ℚ R] (a) : ρ.on R a = (ρ a).map (algebraMap ℚ R) := rfl

structure Coord.Over (x : Coord n) (ρ : FieldAction n) : Prop where
  g (a) : x.g * ρ.on ℝ a = multIn n ℝ a * x.g
  forms : ∃ w : InfinitePlace (Fld n), ∀ a, (∀ t, quad x.q (ρ.on ℝ a *ᵥ t) = w a ^ 2 * quad x.q t) ∧ multIn n ℝ a * x.q' * (multIn n ℝ a)ᵀ = w a ^ 2 • x.q'

namespace OverField

theorem exists_acts (a : Fld n) : ∃ C ≥ 1, (∀ ξ, ((multIn n ℝ a)ᵀ *ᵥ ξ) ⬝ᵥ ((multIn n ℝ a)ᵀ *ᵥ ξ) ≤ C * (ξ ⬝ᵥ ξ)) ∧
    ∀ {x : Coord n} {ρ}, x.Valid → x.Over ρ → ∃ τ, Acts x (multIn n ℝ a) (ρ.on ℝ a) C τ := by
  obtain ⟨C, o, l, W⟩ := ((Filter.eventually_ge_atTop 1).and <| (Filter.eventually_ge_atTop (∑ i, ∑ j, (multIn n ℝ a)ᵀ i j ^ 2)).and <|
    Filter.eventually_all.2 fun w : InfinitePlace (Fld n) => (Filter.eventually_ge_atTop (w a ^ 2)).and (Filter.eventually_ge_atTop |w (1 + a) ^ 2 - w a ^ 2 - 1|)).exists
  have hA (ξ) := (dot_mulVec_le (multIn n ℝ a)ᵀ ξ).trans (mul_le_mul_of_nonneg_right l (dot_nonneg _))
  refine ⟨C, o, hA, fun {x ρ} v ⟨g, w, h⟩ => ⟨_, g a, fun t => ?_, (W w).2, fun t => ?_⟩⟩
  · have := (h (1 + a)).1 t
    rw [map_add, map_one, add_mulVec, one_mulVec, ← one_smul ℝ (_ *ᵥ t), quad_add_smul v.q.1, (h a).1] at this; linarith
  obtain ⟨ξ, e, s⟩ := exists_quad_form x.g x.q v.q' (ρ.on ℝ a *ᵥ t)
  have k := le_quad_form x.g x.q v.q' (C • t) ((multIn n ℝ a)ᵀ *ᵥ ξ)
  have d : ((multIn n ℝ a)ᵀ *ᵥ ξ) ⬝ᵥ x.g *ᵥ t = ξ ⬝ᵥ ξ + quad x.q' ξ := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← g, ← mulVec_mulVec, e, dotProduct_add, quad]
  rw [quad_smul_vec, quad_smul_vec, mulVec_smul, dotProduct_smul, d, ← quad_conj, transpose_transpose, (h a).2, quad_smul, smul_eq_mul] at k
  rw [Coord.Q, s, (h a).1]
  grw [(W w).1]
  · refine le_of_mul_le_mul_left (a := C) ?_ (by positivity)
    linarith [hA ξ, mul_le_mul_of_nonneg_right (W w).1 (quad_nonneg v.q' ξ)]
  · exact quad_nonneg v.q t

theorem exists_quad_le (a : Fld n) : ∃ C ≥ 1, ∀ {b : Box n} {x y : Coord n} {ρ}, y ∈ b → y.Over ρ → x ∈ b → ∀ t, quad x.Q (ρ.on ℝ a *ᵥ t) ≤ C * quad x.Q t :=
  have ⟨C, o, _, h⟩ := exists_acts a
  ⟨2 * C, by linarith, fun hy v hx => (h hy.1 v).elim fun _ h => h.near hx hy⟩

theorem exists_rigid (a : Fld n) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {b : Box n} {x y : Coord n} {ρ ρ'}, x ∈ b → x.Over ρ → y ∈ b → y.Over ρ' →
    ∀ δ : Matrix (Fin n) (Fin n) ℤ, (∀ i j, ρ' a i j - ρ a i j = m * δ i j) → ρ' a = ρ a := by
  obtain ⟨C, o, hA, h⟩ := exists_acts a
  refine ⟨⌈6 * (n + 1) ^ 2 * C⌉₊, fun m hm b x y ρ ρ' hx u hy v δ e => ?_⟩
  obtain ⟨⟨_, u⟩, _, v⟩ := And.intro (h hx.1 u) (h hy.1 v)
  obtain rfl : δ = 0 := u.eq_zero v hx hy o hA (Nat.ceil_le.1 hm) (by ext i j; simpa [FieldAction.on_eq] using congrArg (Rat.cast : ℚ → ℝ) (e i j))
  ext i j; simpa [sub_eq_zero] using e i j

end OverField
end
end Grand.Tube
