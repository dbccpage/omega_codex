import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.HigherDifference
import Gln.GaussianModel.AllRanks.EntryTimes.Divisors

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Real MeasureTheory Grand Grand.Entry Grand.Limit Grand.𝔸 Finset
open FormsAsCovers.Infinity.Patch (Stencil)
open Matrix hiding vec
open scoped SchwartzMap
variable {n k : ℕ} {δ w : ℝ} {f : 𝓢(Euc (Fin n), ℝ)}

def IsPower (S : Stencil k) : Prop := ∃ A > 0, ∀ θ, 1 - ∑ i, S.c i * cos (S.m i * θ) = A * (1 - cos θ) ^ k

theorem exists_isPower (k : ℕ) : ∃ S : Stencil k, IsPower S := by
  let a (i : ℕ) : ℝ := (-1) ^ (k - i) * k.choose i
  let A := ∑ i ∈ range (k + 1), a i * a i
  have pA : 0 < A := sum_pos' (fun _ _ => mul_self_nonneg _) ⟨k, by simp, by simp [a]⟩
  have key (θ : ℝ) : 1 - ∑ p : (range (k + 1)).offDiag, -(a p.1.1 * a p.1.2) / A *
      cos (((p.1.1 : ℤ) - p.1.2 : ℤ) * θ) = A⁻¹ * ‖Complex.exp (Complex.I * θ) - 1‖ ^ (2 * k) := by
    have e : (Complex.exp (Complex.I * θ) - 1) ^ k = ∑ i ∈ range (k + 1), (a i : ℂ) * Complex.exp ((i * θ : ℝ) * Complex.I) := by
      rw [sub_eq_add_neg, add_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.exp_nat_mul]; simp only [a]; push_cast; ring_nf
    have : ‖Complex.exp (Complex.I * θ) - 1‖ ^ (2 * k) = ∑ p ∈ range (k + 1) ×ˢ range (k + 1), a p.1 * a p.2 * cos ((p.1 - p.2) * θ) := by
      rw [pow_mul', ← norm_pow, e, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sum_mul_sum, ← sum_add_distrib, sum_product, sub_mul, cos_sub]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [this, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag,
      sum_coe_sort _ fun p : ℕ × ℕ => -(a p.1 * a p.2) / A * cos (((p.1 : ℤ) - p.2 : ℤ) * θ)]
    simp only [sub_self, zero_mul, cos_zero, mul_one]
    rw [mul_add, inv_mul_cancel₀ pA.ne', sub_eq_add_neg, ← sum_neg_distrib, mul_sum]
    congr! 2; push_cast; ring
  refine ⟨⟨(range (k + 1)).offDiag, fun p => -(a p.1.1 * a p.1.2) / A, fun p => (p.1.1 : ℤ) - p.1.2,
    fun p => ?_, fun θ => by rw [key]; positivity, A⁻¹, by positivity, fun θ => ?_⟩, A⁻¹ * 2 ^ k, by positivity, fun θ => (key θ).trans ?_⟩
  · have := (mem_offDiag.1 p.2).2.2; omega
  · rw [key]; gcongr; exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · rw [mul_assoc, ← mul_pow, pow_mul, Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I]
    congr 2; simp; linarith [sin_sq_add_cos_sq θ]

theorem exists_square (b : IsBump δ f) : ∃ g : 𝓢(Euc (Fin n), ℝ), IsBump (2 * δ) g ∧
    ∃ κ > 0, ∀ ξ, Test.mirror (bump g 1 0) ξ = κ * Test.mirror (bump f 1 0) ξ ^ 2 := by
  obtain ⟨g, e, s⟩ := exists_convolution (f := f) (g := f) (fun _ => b.support) fun _ => b.support
  have E (u : Euc (Fin n)) : g u = ∫ t, f t * f (t - u) := by simp [e, MeasureTheory.convolution, ← b.even (u - _)]
  have I (u : Euc (Fin n)) : Integrable fun t => f t * f (t - u) :=
    f.integrable.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => b.abs_le _)
  have I₀ : Integrable fun t => f t * f t := by simpa using I 0
  have E₀ : g 0 = ∫ t, f t * f t := by simp [E]
  have pos : 0 < g 0 := E₀ ▸ integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) I₀ (fun _ => mul_self_nonneg _) (by simp [b.zero])
  have C (ξ : Euc (Fin n) →L[ℝ] ℝ) : cosine ((g 0)⁻¹ • g : 𝓢(_, ℝ)) ξ = (g 0)⁻¹ * cosine f ξ ^ 2 := by
    rw [sq, ← cosine_convolution ξ f.integrable f.integrable b.even, ← e, ← cosine_mul]; rfl
  have B : IsBump (2 * δ) ((g 0)⁻¹ • g) := by
    refine ⟨fun u => mul_nonneg (by positivity) ((integral_nonneg fun _ => mul_nonneg (b.nonneg _) (b.nonneg _)).trans_eq (E u).symm),
      fun u => inv_mul_le_one_of_le₀ ?_ pos.le, inv_mul_cancel₀ pos.ne', fun u => ?_, fun l => by simp [s _ (two_mul δ ▸ l)],
      fun ξ => by rw [C]; positivity⟩
    · have := integral_mono ((I u).const_mul 2) (I₀.add (I₀.comp_sub_right u)) fun t => by dsimp; linarith [sq_nonneg (f t - f (t - u))]
      rw [integral_const_mul, integral_add' I₀ (I₀.comp_sub_right u), integral_sub_right_eq_self fun t => f t * f t] at this
      change g u ≤ _
      linarith [E u]
    · simp [e, convolution_neg_of_neg_eq _ (.of_forall b.even) (.of_forall b.even)]
  refine ⟨_, B, _, inv_pos.2 pos, fun ξ => ?_⟩
  rw [mirror_cell B.even, mirror_cell b.even, C]
  split_ifs <;> simp

theorem mirror_bump_nonneg (b : IsBump δ f) (ξ) : 0 ≤ Test.mirror (bump f 1 0) ξ := by
  rw [mirror_cell b.even]; split_ifs <;> simp [b.definite]

theorem mirror_gap (b : IsBump δ f) (u ξ) : Test.mirror (gap f 1 u) ξ = (1 - (psi (ξ ⬝ᵥ u) : ℂ).re) * Test.mirror (bump f 1 0) ξ := by
  have h := Chain.mirror_translate_add (bump f 1 0) u ξ
  rw [← bump_add, ← bump_add, add_zero, add_zero, Chain.mirror_of_neg (bump_neg b.even)] at h
  rw [gap_eq, map_sub, Test.sub_apply]; linarith

theorem exists_mirror_gap_le (f : 𝓢(Euc (Fin n), ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ u ∈ Chain.box ε 1, ∀ ξ, Test.mirror (gap f 1 u) ξ ≤ η := by
  obtain ⟨l, C, _, H⟩ := Test.gauge_mirror_le (Fin n) 0
  obtain ⟨ε, hε, K⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| ContinuousAt.eventually_lt (x₀ := (0 : Euc (Fin n)))
    (f := fun a => C * ((1 : ℕ) ^ l * ((1 + ‖a‖) ^ (l + 1) * (Test.cell f 0 (1 : ℕ)).seminorm (l + 1) * ‖a‖))) (g := fun _ => η)
    (by fun_prop) continuousAt_const (by simpa)
  refine ⟨ε, hε, fun u m ξ => (le_norm_self _).trans ((Test.norm_le_gauge _ 0 ξ).trans ?_)⟩
  rw [← vec_real_finite u, gap_congr (y' := 0) _ (by simpa using m.2)]
  grw [H, ← K (mem_closedBall_zero_iff.2 m.1), ← seminorm_translate_sub_le, ← neg_sub, Test.seminorm_neg]
  gcongr
  exact Test.gauge_le (gap_eq (f := f) ▸ Test.level_sub_dvd (level_bump_dvd (by simp) dvd_rfl) (level_bump_dvd (by simp) dvd_rfl)) one_ne_zero le_rfl

theorem IsPower.mirror {S : Stencil (k + 1)} (h : IsPower S) : ∃ A > 0, ∀ {δ} {f : 𝓢(Euc (Fin n), ℝ)} {u ξ θ}, IsBump δ f → Circle.exp θ = psi (ξ ⬝ᵥ u) →
    Test.mirror (probe S f u) ξ = A * (1 - cos θ) ^ (k + 1) * Test.mirror (bump f 1 0) ξ :=
  h.imp fun _ => .imp_right fun H _ _ _ _ _ b e => by rw [mirror_higherDifference S b e, H, S.sum_eq k.succ_ne_zero, sub_self, add_zero]

theorem exists_mirror_le {S : Stencil (k + 1)} {S' : Stencil (k + 1 + 1)} (h : IsPower S) (h' : IsPower S') (b : IsBump δ f) :
    ∃ g, IsBump (2 * δ) g ∧ ∃ K ≥ (0 : ℝ), ∃ ε > 0, ∀ u l, u - l ∈ Chain.box ε 1 →
      ∀ ξ, 0 ≤ Test.mirror (K • probe S f l - ((2 : ℝ) • probe S' g u - probe S f u)) ξ := by
  obtain ⟨g, B, κ, _, e⟩ := exists_square b
  obtain ⟨A, _, H⟩ := h.mirror (n := n)
  obtain ⟨A', _, H'⟩ := h'.mirror (n := n)
  obtain ⟨ε, hε, small⟩ := exists_mirror_gap_le f (η := A / (8 * A' * κ)) (by positivity)
  have := (Test.mirror (bump f 1 0)).seminorm_nonneg 0
  refine ⟨g, B, 4 * A' * 4 ^ (k + 1) * κ * (Test.mirror (bump f 1 0)).seminorm 0 / A, by positivity, ε, hε, fun u l m ξ => ?_⟩
  obtain ⟨x, hx⟩ := Circle.exp_surjective (psi (ξ ⬝ᵥ l))
  obtain ⟨y, hy⟩ := Circle.exp_surjective (psi (ξ ⬝ᵥ (u - l)))
  have hu : Circle.exp (x + y) = psi (ξ ⬝ᵥ u) := by rw [Circle.exp_add, hx, hy, ← AddChar.map_add_eq_mul, ← dotProduct_add, add_sub_cancel]
  have s := small _ m ξ
  rw [mirror_gap b, ← hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, le_div_iff₀ (by positivity)] at s
  have o := mirror_bump_nonneg b ξ
  have le := (le_abs_self _).trans ((Test.mirror (bump f 1 0)).norm_le_seminorm 0 ξ)
  simp only [map_sub, map_smul, Test.sub_apply, Test.smul_apply, smul_eq_mul, H b hx, H b hu, H' B hu, e, sub_nonneg, sub_le_iff_le_add]
  have tri : 1 - cos (x + y) ≤ 2 * (1 - cos x) + 2 * (1 - cos y) := by
    linarith [cos_add x y, sin_sq_add_cos_sq x, sin_sq_add_cos_sq y, sq_nonneg (sin x - sin y), sq_nonneg (cos x + cos y - 2)]
  have two : 1 - cos (x + y) ≤ 2 := by linarith [neg_one_le_cos (x + y)]
  have := sub_nonneg.2 (cos_le_one (x + y))
  have := sub_nonneg.2 (cos_le_one x)
  generalize 1 - cos (x + y) = a, 1 - cos x = d, Test.mirror (bump f 1 0) ξ = β at *
  obtain l | l : a ≤ 4 * d ∨ a ≤ 4 * (1 - cos y) := by contrapose! tri; linarith
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc _ = 2 * A' * a * a ^ (k + 1) * κ * β * β := by ring
      _ ≤ 2 * A' * 2 * (4 * d) ^ (k + 1) * κ * (Test.mirror (bump f 1 0)).seminorm 0 * β := by gcongr
      _ = _ := by rw [mul_pow]; field_simp; ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc _ = 2 * A' * a * (a ^ (k + 1) * κ * β * β) := by ring
      _ ≤ 2 * A' * (4 * (1 - cos y)) * (a ^ (k + 1) * κ * β * β) := by gcongr
      _ ≤ _ := by grw [← s]; exact le_of_eq (by ring)

variable (D : ℕ) [NeZero D]

theorem exists_abs_upto_radius_sub_le (S : Stencil (k + 1)) (b : IsBump δ f) (l : δ ≤ w) (R : ℝ) : ∃ C, ∀ {c : Chain n} {τ u}, IsLargeOrder c → τ < stopTime c w →
    u ∈ Chain.box R (D : ℚ)⁻¹ → (∀ i, Vacant D c τ δ 1 (S.m i • u)) → |c.upto (c.radius 1 τ) (probe S f u) - τ| ≤ C * c.z := by
  have hw := b.pos.trans_le l
  obtain ⟨C, _, H⟩ := exists_before_sub_uniform hw n (.of D 1)
  have := (Test.cell f 0 (1 : ℕ)).seminorm_nonneg (n + n + 2)
  refine ⟨C * ∑ i, ‖S.c i‖ * ((1 + (1 + ‖(S.m i : ℝ)‖ * R) ^ (n + n + 2)) * (Test.cell f 0 (1 : ℕ)).seminorm (n + n + 2)), fun {c τ u} g lt m V => ?_⟩
  have h := H (window_fits_test_function S b m.2) g (lt.trans_eq (stop_atomsOf c D).symm)
  rw [sum_atomsOf_test_function_eq S k.succ_ne_zero b l lt.le V, c.before_eq_upto 1 (mem_times hw lt)] at h
  have := c.z_nonneg
  grw [h, probe, Test.seminorm_sum_le]
  gcongr with i
  grw [Test.seminorm_smul, gap, Test.seminorm_sub_le, Test.seminorm_translate_le, map_zsmul, norm_zsmul ℝ, m.1, one_add_mul]

theorem exists_flat {S : Stencil (n + n + 2 + 1)} {S' : Stencil (n + n + 2 + 1 + 1)} (h : IsPower S) (h' : IsPower S') (hδ : 0 < δ) (l : 2 * δ ≤ w) :
    ∃ g, ∃ ε > 0, ∀ R, ∀ K ≥ 0, ∃ C, ∀ {c : Chain n} {τ u} {a : atomsOf c D}, Alone D c S w τ δ (site a) → a ≠ 0 →
    (atomsOf c D).time a = τ + K * fibre c D → (atomsOf c D).time a < stopTime c w → Alone D c S w τ δ u → Alone D c S' w τ δ u →
    ‖real u‖ ≤ R → u - site a ∈ Chain.box ε 1 →
    2 * c.G (probe S' g u) - S.time c δ u ≤ τ + C * fibre c D ∧ (u = site a → τ - C * fibre c D ≤ 2 * c.G (probe S' g u) - S.time c δ u) := by
  have b := isBump_round (E := Euc (Fin n)) hδ
  obtain ⟨g, B, A, hA, ε, hε, H⟩ := exists_mirror_le h h' b
  refine ⟨g, ε, hε, fun R K hK => ?_⟩
  obtain ⟨C, hC, up⟩ := exists_time_le (D := D) S hK
  obtain ⟨C₁, H₁⟩ := exists_abs_upto_radius_sub_le (w := w) D S b (by linarith) (R + ε)
  obtain ⟨C₂, H₂⟩ := exists_abs_upto_radius_sub_le D S' B l R
  refine ⟨(A + 1) * (C + |C₁|) + 2 * |C₂|, fun {c τ u a} al z e lt au au' r m => ?_⟩
  have o := fibre_nonneg c D
  have lt' : τ < stopTime c w := by nlinarith
  have T := up al z e lt
  have h₁ := H₁ al.gauged lt' ⟨by linarith, au.mem⟩ fun i => (au.vacant i).mono le_rfl (by linarith)
  have h₂ := H₂ al.gauged lt' ⟨r, au.mem⟩ au'.vacant
  have h₃ := H₁ al.gauged lt' ⟨by grw [← r, ← m.1, map_sub]; exact norm_le_norm_add_norm_sub .., al.mem⟩ fun i => (al.vacant i).mono le_rfl (by linarith)
  have Z (C : ℝ) : C * c.z ≤ |C| * fibre c D := mul_le_mul (le_abs_self _) (z_le_fibre ..) c.z_nonneg (abs_nonneg _)
  grw [Z, abs_le] at h₁ h₂ h₃
  have := mul_nonneg hC o
  have := mul_nonneg (abs_nonneg C₁) o
  constructor
  · have := upto_le_G (c := c) (H _ _ m) (by
      rw [← Test.mass_apply]; simp only [map_sub, map_smul]; simp only [Test.mass_apply, integral_testFunction]; simp) (c.radius 1 τ)
    simp only [map_sub, map_smul, highDifference_eq_time, smul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left T hA, mul_le_mul_of_nonneg_left h₃.1 hA]
  · rintro rfl
    have := upto_le_G (c := c) (φ := probe S' g (site a)) (fun ξ => by
      obtain ⟨θ, e⟩ := Circle.exp_surjective (psi (ξ ⬝ᵥ site a))
      rw [mirror_higherDifference S' B e, S'.sum_eq (by simp), sub_self, add_zero]
      exact mul_nonneg (S'.nonneg θ) (mirror_bump_nonneg B ξ)) (integral_testFunction S') (c.radius 1 τ)
    have : 0 ≤ A * (C + |C₁|) * fibre c D := by positivity
    linarith

end FormsAsCovers.Boundary.Half
