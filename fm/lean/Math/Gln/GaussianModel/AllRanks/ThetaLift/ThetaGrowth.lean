import Gln.GaussianModel.AllRanks.ThetaLift.CuspDepth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Kronecker Classical
open Real (exp)
variable {m n : ℕ} {E κ : Type} [Field E] [NumberField E] [Fintype κ] {Φ : Mat m n E → ℂ} {C : Set (GA m E)} {D : Set (GA n E)} {s A : ℝ}

theorem prod_envelope_le {N j k : ℕ} (ne : N ≠ 0) (l : j * Fintype.card κ ≤ k) {v : κ → E} (z : v ≠ 0) {d : κ → ℝ} {a : ℝ} (h : ∀ i, -a ≤ d i) :
    ∏ i, envelope N k ((dilate E (d i)).1 * rat v i) ≤ exp (N + a) ^ k * ∏ i, envelope N j (rat v i) := by
  by_cases! all : ∃ i, N * rat v i ∉ integral E
  · obtain ⟨i, o⟩ := all
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by simpa [mem_integral] using o))]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => envelope_nonneg)
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  have : Nonempty κ := ⟨i⟩
  obtain ⟨o, top⟩ := Finite.exists_max fun i => ‖arch (rat v i)‖
  have big : 1 ≤ N * ‖arch (rat v o)‖ := not_lt.1 fun q => mul_ne_zero (Nat.cast_ne_zero.2 ne) z <| eq_zero_of_mem_cube (by
    rw [map_mul, map_natCast]; exact ⟨by rw [norm_arch_nat_mul]; gcongr; exact top i, all i⟩) q
  have e : ‖arch ((dilate E (d o)).1 * rat v o)‖ = exp (d o) * ‖arch (rat v o)‖ := by
    rw [map_mul, arch_dilate, ← Algebra.smul_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have pos := norm_nonneg (arch (rat v o))
  generalize ‖arch (rat v o)‖ = R at *
  calc _ ≤ envelope N k ((dilate E (d o)).1 * rat v o) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
        exact mul_le_of_le_one_right envelope_nonneg (Finset.prod_le_one₀ (fun _ _ => envelope_nonneg) fun _ _ => envelope_le_one)
    _ ≤ (exp (N + a) * (1 + R)⁻¹) ^ k := by
        grw [envelope_le, e, ← inv_pow, ← h o]
        gcongr
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), add_mul, mul_right_comm, ← Real.exp_add, neg_add_cancel_comm_assoc]
        nlinarith [Real.exp_pos (N + a), Real.add_one_le_exp N]
    _ ≤ exp (N + a) ^ k * ∏ _i : κ, ((1 + R) ^ j)⁻¹ := by
        rw [mul_pow, Finset.prod_const, ← inv_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) l) (by positivity)
    _ ≤ _ := by
        gcongr with i
        rw [envelope, ite_eq_left (all i)]; gcongr; exact top i

def kron (g : GA m E) (h : GA n E) : GL (Fin m × Fin n) (Adele E) :=
  ⟨g⁻¹.1ᵀ ⊗ₖ h.1, g.1ᵀ ⊗ₖ h⁻¹.1, by rw [← mul_kronecker_mul, ← transpose_mul, Units.mul_inv, Units.mul_inv, transpose_one, one_kronecker_one],
    by rw [← mul_kronecker_mul, ← transpose_mul, Units.inv_mul, Units.inv_mul, transpose_one, one_kronecker_one]⟩

theorem of_kron (g : GA m E) (h : GA n E) (y) : of (y ᵥ* (kron g h).1).curry = g⁻¹.1 * of y.curry * h.1 := Matrix.ext fun i j => by
  simp only [kron, of_apply, Function.curry, vecMul, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_kron : Continuous fun p : GA m E × GA n E => kron p.1 p.2 := Units.continuous_iff.2
  ⟨continuous_matrix fun i j => (Units.continuous_coe_inv.fst'.matrix_elem j.1 i.1).mul (Units.continuous_val.snd'.matrix_elem i.2 j.2),
    continuous_matrix fun i j => (Units.continuous_val.fst'.matrix_elem j.1 i.1).mul (Units.continuous_coe_inv.snd'.matrix_elem i.2 j.2)⟩

theorem continuous_term (X : Mat m n E) : Continuous fun p : GA m E × GA n E => p.1⁻¹.1 * X * p.2.1 :=
  (Units.continuous_coe_inv.fst'.matrix_mul continuous_const).matrix_mul Units.continuous_val.snd'

variable (m n E) in
def rate : ℝ := ((finrank ℚ E + 1) * (m * n) : ℕ) + 1

theorem one_le_rate : 1 ≤ rate m n E := le_add_of_nonneg_left (Nat.cast_nonneg _)

namespace IsRapid
variable (r : IsRapid Φ)
include r

theorem slide (g : GA m E) (h : GA n E) : IsRapid fun X : Mat m n E => Φ (g.1 * X * h.1) := by
  simpa only [of_kron, inv_inv, IsRapid] using Rapid.vecMul r (kron g⁻¹ h)

theorem left (g : GA m E) : IsRapid fun X : Mat m n E => Φ (g.1 * X) := by simpa using r.slide g 1

theorem right (h : GA n E) : IsRapid fun X : Mat m n E => Φ (X * h.1) := by simpa using r.slide 1 h

theorem le_envelope (c : IsCompact C) (d : IsCompact D) :
    ∃ N ≠ 0, ∀ k, ∃ K ≥ 0, ∀ g ∈ C, ∀ h ∈ D, ∀ X : Mat m n E, ‖Φ (g⁻¹.1 * X * h.1)‖ ≤ K * ∏ p : Fin m × Fin n, envelope N k (X p.1 p.2) := by
  obtain ⟨N, ne, b⟩ := Rapid.le_envelope r ((c.prod d).image continuous_kron)
  refine ⟨N, ne, fun k => (b k).imp fun K b => ⟨b.1, fun g p h q X => ?_⟩⟩
  have := b.2 (kron g h) ⟨(g, h), ⟨p, q⟩, rfl⟩ fun p => X p.1 p.2
  rwa [of_kron] at this

omit r in
theorem summable_prod {N k : ℕ} (ne : N ≠ 0) (l : finrank ℚ E < k) : Summable fun t => ∏ p : Fin m × Fin n, envelope N k (rationalMatrix (E := E) t p.1 p.2) :=
  (summable_envelope ne l).comp_injective (i := fun (t : Matrix (Fin m) (Fin n) E) (p : Fin m × Fin n) => t p.1 p.2) fun _ _ e => Matrix.ext fun i j => congrFun e (i, j)

theorem dominated (c : IsCompact C) (d : IsCompact D) :
    ∃ b, Summable b ∧ ∀ t : Matrix (Fin m) (Fin n) E, ∀ g ∈ C, ∀ h ∈ D, ‖Φ (g⁻¹.1 * rationalMatrix t * h.1)‖ ≤ b t := by
  obtain ⟨N, ne, b⟩ := r.le_envelope c d
  obtain ⟨K, -, b⟩ := b (finrank ℚ E + 1)
  exact ⟨_, (summable_prod ne (Nat.lt_succ_self _)).mul_left K, fun t g p h q => b g p h q _⟩

theorem summable : Summable fun t => Φ (rationalMatrix t) := by
  obtain ⟨b, s, l⟩ := r.dominated (isCompact_singleton (x := 1)) (isCompact_singleton (x := 1))
  exact s.of_norm_bounded (by simpa using l)

theorem continuous_theta : Continuous fun p : GA m E × GA n E => theta Φ p.1 p.2 := continuous_iff_continuousAt.2 fun p => by
  obtain ⟨C, c, u⟩ := exists_compact_mem_nhds p.1
  obtain ⟨D, d, v⟩ := exists_compact_mem_nhds p.2
  obtain ⟨b, s, l⟩ := r.dominated c d
  exact (continuousOn_tsum (s := C ×ˢ D) (fun t => (r.continuous.comp' (continuous_term (rationalMatrix t))).continuousOn) s fun t q h => l t _ h.1 _ h.2).continuousAt (prod_mem_nhds u v)

theorem mass_le_nat {k : ℕ} (l : (finrank ℚ E + 1) * (m * n) ≤ k) : ∃ K, ∀ g h, mass Φ g h ≤ .ofReal (exp (K + k * (depth g + depth h + size g - size h))) := by
  obtain ⟨C, A, c, u⟩ := reduce m E
  obtain ⟨D, B, d, v⟩ := reduce n E
  obtain ⟨N, ne, b⟩ := r.le_envelope c d
  obtain ⟨K, pos, b⟩ := b k
  obtain ⟨S, s⟩ := (summable_prod (m := m) (n := n) ne (Nat.lt_succ_self (finrank ℚ E))).mul_left (K * exp (N + A + B) ^ k)
  refine ⟨S, fun g h => ?_⟩
  obtain ⟨γ, x, p, g', i, e⟩ := u g
  obtain ⟨δ, y, q, h', j, f⟩ := v h
  replace s := s.mul_right (exp (k * (depth g + depth h + size g - size h)))
  refine .trans ?_ (ENNReal.ofReal_le_ofReal (le_exp_add s.tsum_eq.le))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => envelope_nonneg)) (Real.exp_nonneg _)) s.summable]
  conv_lhs => rw [e, f, mass_global]
  refine ENNReal.tsum_le_tsum fun t => ?_
  split_ifs with z
  · exact bot_le
  have e (i j) : (((torus E x)⁻¹).1 * rationalMatrix t * (torus E y).1) i j = dilate E (-x i + y j) * rationalMatrix t i j := by
    rw [← torus_neg, coe_torus, coe_torus, mul_diagonal, diagonal_mul, dilate_add, Units.val_mul, mul_right_comm, Pi.neg_apply]
  have a := b g' i h' j (((torus E x)⁻¹).1 * rationalMatrix t * (torus E y).1)
  simp only [e] at a
  rw [← ofReal_norm]
  simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] at a ⊢
  refine ENNReal.ofReal_le_ofReal (a.trans ((mul_le_mul_of_nonneg_left (prod_envelope_le (j := finrank ℚ E + 1) (v := fun p : Fin m × Fin n => t p.1 p.2)
    (a := A + B + (depth g + depth h + size g - size h)) ne (by simpa using l) (fun e => z (Matrix.ext fun i j => congrFun e (i, j)))
    fun o => by linarith [(abs_le.1 (p o.1)).2, (abs_le.1 (q o.2)).1]) pos).trans_eq ?_))
  rw [← add_assoc, ← add_assoc, Real.exp_add _ (_ - _), Real.exp_nat_mul]; simp only [rat_apply, rationalMatrix_apply]; ring

theorem mass_le (l : rate m n E ≤ A) : ∃ K, ∀ g h,
    mass Φ g h ≤ .ofReal (exp (K + (A + 1) * (depth g + depth h) + A * (size g - size h) - |size g - size h|)) := by
  obtain ⟨K, a⟩ := r.mass_le_nat le_rfl
  obtain ⟨k, big⟩ := exists_nat_ge (A + 1)
  rw [rate] at l
  obtain ⟨L, b⟩ := r.mass_le_nat (k := k) (Nat.cast_le (α := ℝ).1 (by linarith))
  refine ⟨max K L, fun g h => ?_⟩
  have := depth_nonneg g
  have := depth_nonneg h
  obtain p | p := le_total 0 (depth g + depth h + size g - size h)
  · grw [a]; gcongr 2; have := mul_le_mul_of_nonneg_right l p; cases abs_cases (size g - size h) <;> linarith [le_max_left K L]
  · grw [b]; gcongr 2; have := mul_le_mul_of_nonpos_right big p; cases abs_cases (size g - size h) <;> linarith [le_max_right K L]

theorem right_le [NeZero n] {φ : GA n E → ℂ} (b : Below (-(A + 1)) A φ) (l : rate m n E ≤ A) (c : IsCompact C) :
    ∃ B : GA n E → ℝ≥0∞, ∫⁻ h, B h ∂vol n E < ⊤ ∧ ∀ g ∈ C, ∀ h, ‖φ h‖ₑ * mass Φ g h ≤ B h := by
  obtain ⟨K, a⟩ := r.mass_le l
  obtain ⟨L, b⟩ := b
  obtain ⟨M, c⟩ := exists_compact_le c
  refine ⟨_, (integrable_size n E (K + L + (A + 1) * M)).lintegral_lt_top, fun g p h => ?_⟩
  grw [a, ← ofReal_norm, b, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  gcongr 2
  have := one_le_rate.trans l
  nlinarith [c g p, le_abs_self (size g), abs_sub_abs_le_abs_sub (size h) (size g), abs_sub_comm (size g) (size h)]

theorem right_lt_top [NeZero n] {φ : GA n E → ℂ} (b : Below (-(A + 1)) A φ) (l : rate m n E ≤ A) : ∫⁻ h, ‖φ h‖ₑ * mass Φ 1 h ∂vol n E < ⊤ :=
  have ⟨_, i, h⟩ := r.right_le b l (isCompact_singleton (x := 1)); (lintegral_mono (h 1 rfl)).trans_lt i

theorem left_lt_top [NeZero m] {φ : GA m E → ℂ} (b : Below (-(A + 1)) (-A) φ) (l : rate m n E ≤ A) : ∫⁻ g, ‖φ g‖ₑ * mass Φ g 1 ∂vol m E < ⊤ := by
  obtain ⟨K, a⟩ := r.mass_le l
  obtain ⟨L, b⟩ := b
  refine (lintegral_mono fun g => ?_).trans_lt (integrable_size m E (K + L + (A + 1) * depth (1 : GA n E))).lintegral_lt_top
  grw [a, ← ofReal_norm, b, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, show size (1 : GA n E) = 0 by simp [size], sub_zero]
  gcongr 2; linarith

end IsRapid
end Grand.Edge
