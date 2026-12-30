import Mathlib

open Complex
open scoped ComplexConjugate

namespace UnramifiedPlaces.PotentialAutomorphy.ParameterTwists

theorem unit {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, h, one_pow]

theorem second (r : Multiset ℂ) (h : ∀ z ∈ r, ‖z‖ = 1) : ‖r.prod‖ = 1 ∧ 0 ≤ r.card - r.sum.re ∧ 1 - r.prod.re ≤ 2 ^ r.card * (r.card - r.sum.re) ∧
    |r.prod.im - r.sum.im| ≤ 2 ^ r.card * (r.card - r.sum.re) := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons z r ih =>
    obtain ⟨a, b, c, d⟩ := ih fun x hx => h x (by simp [hx])
    have hz := h z (by simp)
    have uz := unit hz
    have up := unit a
    have z1 : z.re ≤ 1 := hz ▸ re_le_norm z
    have p1 : r.prod.re ≤ 1 := a ▸ re_le_norm _
    have z2 := abs_le.1 (hz ▸ abs_im_le_norm z)
    have p2 := abs_le.1 (a ▸ abs_im_le_norm r.prod)
    have t : (1 : ℝ) ≤ 2 ^ r.card := one_le_pow₀ one_le_two
    have d := abs_le.1 d
    simp only [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, norm_mul, a, hz, mul_re, mul_im, add_re, add_im, pow_succ, Nat.cast_succ]
    generalize (2 : ℝ) ^ r.card = T at *
    have e : T * 2 * (r.card + 1 - (z.re + r.sum.re)) = 2 * (T * (r.card - r.sum.re)) + 2 * (T * (1 - z.re)) := by ring
    have g : 1 - z.re ≤ T * (1 - z.re) := le_mul_of_one_le_left (by linarith) t
    rw [e]
    refine ⟨one_mul _, by linarith, ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [sq_nonneg (z.re + r.prod.re - 2), sq_nonneg (z.im - r.prod.im)]
    · nlinarith [mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 p2.2), mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 z2.2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 p2.1), mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 z2.1)]

theorem near (r : Multiset ℂ) (h : ∀ z ∈ r, ‖z‖ = 1) {M : ℕ} (hM : 0 < M) (e : r.prod ^ M = 1) :
    ‖r.sum - r.card‖ ≤ (2 ^ (M * r.card) + 1) * (r.card - r.sum.re) := by
  obtain ⟨-, -, -, d⟩ := second (M • r) fun z hz => h z (Multiset.mem_of_mem_nsmul hz)
  have b := (second r h).2.1
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Multiset.prod_nsmul, e, Multiset.sum_nsmul, Multiset.card_nsmul] at d
  have d' : M * |r.sum.im| ≤ M * (2 ^ (M * r.card) * (r.card - r.sum.re)) := by
    convert d using 1
    · simp [abs_mul]
    · simp; ring
  have := le_of_mul_le_mul_left d' M0
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonpos (by simpa using b)]
  simp only [sub_re, sub_im, natCast_re, natCast_im, sub_zero]
  linarith

theorem near_trace {n M : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (h : ∀ z ∈ U.charpoly.roots, ‖z‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) (hM : 0 < M)
    (e : (U.det * w ^ n) ^ M = 1) : ‖U.trace * w - n‖ ≤ (2 ^ (M * n) + 1) * (n - (U.trace * w).re) := by
  have c : U.charpoly.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have := near (U.charpoly.roots.map (· * w)) (Multiset.forall_mem_map_iff.2 fun z hz => by simp [h z hz, hw]) hM
    (by rw [← e, Matrix.det_eq_prod_roots_charpoly]; simp [Multiset.prod_map_mul, c])
  rwa [Multiset.card_map, c, Multiset.sum_map_mul_right, Multiset.map_id', ← Matrix.trace_eq_sum_roots_charpoly] at this

def Cone (n : ℕ) (c τ ξ : ℝ) (y : ℂ) : Prop := ‖y * exp (-(τ * ξ * I)) - n‖ ≤ c * (n - (y * exp (-(τ * ξ * I))).re)

theorem cone {n M : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (h : ∀ z ∈ U.charpoly.roots, ‖z‖ = 1) (hM : 0 < M) {t ξ : ℝ}
    (e : (U.det * exp (-(t * ξ * I))) ^ M = 1) : Cone n (2 ^ (M * n) + 1) (t / n) ξ U.trace := by
  refine near_trace U h (by simp [norm_exp, -ofReal_div]) hM ?_
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← e, ← exp_nat_mul]
  congr 3; push_cast; field_simp

theorem Cone.conj {n : ℕ} {c τ ξ : ℝ} {y : ℂ} (h : Cone n c τ ξ y) : Cone n c (-τ) ξ (conj y) := by
  have e : (starRingEnd ℂ) y * exp (-((-τ : ℝ) * ξ * I)) = (starRingEnd ℂ) (y * exp (-(τ * ξ * I))) := by
    rw [map_mul, ← exp_conj]; simp
  rw [Cone, e, conj_re, ← norm_conj, map_sub, conj_conj, map_natCast]
  exact h

theorem Cone.pos {n m : ℕ} {c τ ξ : ℝ} {y x : ℂ} (h : Cone n c τ ξ y) (hx : ‖x‖ ≤ m) (t : ℝ) :
    0 ≤ 1 * (y * x * exp (-(t * ξ * I))).re + -(n : ℝ) * (x * exp (-((t - τ : ℝ) * ξ * I))).re + -(c * m) * (y * exp (-(τ * ξ * I))).re +
      c * m * n * (1 * exp (-((0 : ℝ) * ξ * I))).re := by
  have e : y * x * exp (-(t * ξ * I)) = y * exp (-(τ * ξ * I)) * (x * exp (-((t - τ : ℝ) * ξ * I))) := by
    rw [mul_mul_mul_comm, ← exp_add]; congr 2; push_cast; ring
  have nx : ‖x * exp (-((t - τ : ℝ) * ξ * I))‖ ≤ m := by simpa [norm_exp] using hx
  have o : (1 * exp (-((0 : ℝ) * ξ * I))).re = 1 := by simp
  rw [Cone] at h
  rw [e, o]
  generalize x * exp (-((t - τ : ℝ) * ξ * I)) = X at *
  generalize y * exp (-(τ * ξ * I)) = Y at *
  have a := (abs_le.1 ((abs_re_le_norm ((Y - n) * X)).trans ((norm_mul _ _).trans_le (mul_le_mul h nx (norm_nonneg _) ((norm_nonneg _).trans h))))).1
  have b : ((Y - n) * X).re = (Y * X).re - n * X.re := by simp [sub_mul]
  linarith

theorem shift (μ : Multiset ℂ) (h : ∀ m ∈ μ, 0 ≤ m.re) (t τ : ℝ) :
    (μ.map fun m => ‖2 + (t - τ : ℝ) * I + m‖).prod ≤ (1 + |τ|) ^ μ.card * (μ.map fun m => ‖2 + t * I + m‖).prod := by
  have := Multiset.prod_map_le_prod_map₀ (s := μ) (fun m => ‖2 + (t - τ : ℝ) * I + m‖) (fun m => (1 + |τ|) * ‖2 + t * I + m‖) (fun _ _ => norm_nonneg _) fun m hm => by
    have two : 2 ≤ ‖2 + t * I + m‖ := le_trans (by simpa using h m hm) (re_le_norm _)
    have : ‖2 + (t - τ : ℝ) * I + m‖ ≤ ‖2 + t * I + m‖ + |τ| := by
      rw [show 2 + (t - τ : ℝ) * I + m = 2 + t * I + m - τ * I by push_cast; ring]
      simpa using norm_sub_le (2 + t * I + m) (τ * I)
    nlinarith [abs_nonneg τ]
  rwa [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] at this

theorem unlog {x x' y b k₁ k₂ k₃ : ℝ} {n : ℕ} (hy : 0 < y) (hx : 0 < x') (h : 1 * Real.log y + -(n : ℝ) * Real.log x' + k₁ + k₂ ≤ k₃) (l : x' ≤ b * x) :
    y ≤ Real.exp (k₃ - k₁ - k₂) * b ^ n * x ^ n := by
  have : y ≤ Real.exp (k₃ - k₁ - k₂) * x' ^ n := by
    rw [← Real.exp_log (pow_pos hx n), ← Real.exp_add, ← Real.log_le_iff_le_exp hy, Real.log_pow]; linarith
  rw [mul_assoc, ← mul_pow]
  exact this.trans (by gcongr)

theorem bound {c c' x y z : ℝ} {n k : ℕ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (h2 : y ≤ c * x ^ n) (h3 : x ^ k ≤ c' * z) : y ^ k ≤ c ^ k * c' ^ n * z ^ n := by
  calc y ^ k ≤ (c * x ^ n) ^ k := by gcongr
    _ = c ^ k * (x ^ k) ^ n := by ring
    _ ≤ c ^ k * (c' * z) ^ n := by gcongr
    _ = _ := by ring

theorem conj_twist (x : ℂ) (τ ξ : ℝ) : conj (x * exp (τ * ξ * I)) = conj x * exp ((-τ : ℝ) * ξ * I) := by
  rw [map_mul, ← exp_conj]; simp

theorem exp_log {p : ℕ} (hp : p ≠ 0) (t : ℝ) : exp (-(t * Real.log p * I)) = (((p : ℝ) : ℂ)) ^ (-(t * I)) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hp)]; congr 1; push_cast; ring

theorem circle {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (ρ : G →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (ξ : G → ℝ) (c : Continuous ξ)
    (m : ∀ g h, ξ (g * h) = ξ g + ξ h) (t : ℝ) : ∃ γ : G →ₜ* Circle, ∀ g, (γ g : ℂ) = (ρ g).val.det * exp (-(t * ξ g * I)) := by
  have u (g) : (ρ g).val.det * exp (-(t * ξ g * I)) ∈ Submonoid.unitSphere ℂ := by
    refine mem_sphere_zero_iff_norm.2 ?_
    have h : (ρ g).val ∈ Matrix.unitaryGroup (Fin n) ℂ := SetLike.coe_mem (ρ g)
    have d : ‖(ρ g).val.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary h)
    rw [norm_mul, d, norm_exp]; simp
  let f : G → Circle := fun g => ⟨_, u g⟩
  have e (g) : (f g : ℂ) = (ρ g).val.det * exp (-(t * ξ g * I)) := rfl
  refine ⟨⟨.mk' f fun g h => Circle.ext ?_, Continuous.subtype_mk ?_ u⟩, e⟩
  · rw [Circle.coe_mul, e, e, e, map_mul, Submonoid.coe_mul, Matrix.det_mul, mul_mul_mul_comm, ← exp_add, m]
    congr 2; push_cast; ring
  · exact (continuous_subtype_val.comp ρ.continuous).matrix_det.mul (by fun_prop)

theorem cond {Φ Z : Type} (P : ℕ → Φ → Prop) (f : Φ → Z → ℂ) (C : Φ → ℝ → ℝ) (ξ : Z → ℝ) {c₀ : ℝ}
    (H : ∀ (N : ℕ) (d : Fin N → ℕ) (φ : Fin N → Φ) (r t : Fin N → ℝ), (∀ i, P (d i) (φ i)) → ∑ i, r i * d i = 0 →
      (∀ u, 0 ≤ ∑ i, r i * (f (φ i) u * exp (-(t i * ξ u * I))).re) → ∑ i, r i * Real.log (C (φ i) (t i)) ≤ c₀ * ∑ i, |r i| * d i)
    (pos : ∀ d φ t, P d φ → 0 < C φ t) {o φ : Φ} {n : ℕ} (ho : P 1 o) (eo : ∀ u, f o u = 1) (hφ : P n φ) {c τ : ℝ} (cn : ∀ u, Cone n c τ (ξ u) (f φ u)) (m : ℕ) :
    ∃ K > (0 : ℝ), ∀ ψ χ t, P m ψ → P (n * m) χ → (∀ u, f χ u = f φ u * f ψ u) → (∀ u, ‖f ψ u‖ ≤ m) → C ψ (t - τ) ≤ (1 + |τ|) ^ m * C ψ t → C χ t ≤ K * C ψ t ^ n := by
  refine ⟨Real.exp (c₀ * ∑ i, |![1, -(n : ℝ), -(c * m), c * m * n] i| * (![n * m, m, n, 1] i : ℕ) - -(c * m) * Real.log (C φ τ) - c * m * n * Real.log (C o 0)) *
    ((1 + |τ|) ^ m) ^ n, by positivity, fun ψ χ t hψ hχ e nm l => unlog (pos _ _ t hχ) (pos _ _ _ hψ) ?_ l⟩
  have b := H 4 ![n * m, m, n, 1] ![χ, ψ, φ, o] ![1, -(n : ℝ), -(c * m), c * m * n] ![t, t - τ, τ, 0] (fun i => by fin_cases i; exacts [hχ, hψ, hφ, ho])
    (by simp [Fin.sum_univ_four]) fun u => by
      simp only [Fin.sum_univ_four, Matrix.cons_val, e, eo]
      exact (cn u).pos (nm u) t
  exact (Fin.sum_univ_four _).symm.trans_le b

theorem sum_pairs {r : ℕ} (a : Fin r → ℂ) : ∑ x : Fin r × Fin r, a x.1 * conj (a x.2) = (∑ i, a i) * conj (∑ i, a i) := by
  rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul_sum]

theorem card_one {r : ℕ} (m : Fin r → Fin r → ℕ) (d : ∀ i, (m i i : ℂ) = 1) (s : ∑ x : Fin r × Fin r, (m x.1 x.2 : ℂ) = 1) : r = 1 := by
  have s' : ∑ i, ∑ j, m i j = 1 := by rw [Fintype.sum_prod_type] at s; exact_mod_cast s
  have l : ∑ _i : Fin r, 1 ≤ ∑ i, ∑ j, m i j := Finset.sum_le_sum fun i _ =>
    (Nat.cast_eq_one.1 (d i)).ge.trans (Finset.single_le_sum (f := m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rcases r with _ | r
  · simp at s'
  · simp [s'] at l; omega

theorem conj_sum (a : ℕ → ℂ) (n j : ℕ) : ∑ i ∈ Finset.range n, conj (a i) ^ j = conj (∑ i ∈ Finset.range n, a i ^ j) := by
  simp only [map_sum, map_pow]

theorem closed_pow (M : ℕ) : IsClosed {x : Circle | (x : ℂ) ^ M = 1} := isClosed_eq (continuous_subtype_val.pow M) continuous_const

end UnramifiedPlaces.PotentialAutomorphy.ParameterTwists
