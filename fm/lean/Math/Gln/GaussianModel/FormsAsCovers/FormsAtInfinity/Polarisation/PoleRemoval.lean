import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.BallCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.SignedBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit Topology

variable {n : ℕ} {ψ φ β : Vec n → ℝ} {l τ R R' c ρ T : ℝ} {t : Vec n} {y : Par n} {U : Set (Par n)} {a : Atom n → ℝ}

structure Good (U : Set (Par n)) (l ρ R : ℝ) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  one : 1 ≤ l
  two : 2 ≤ R
  dir : ∀ y ∈ U, ‖y.2.2.1‖ ≤ 2
  side : ∀ y ∈ U, ∀ v η, ‖side y v η‖ ≤ ρ → ‖η‖ ≤ R * (1 + ‖v‖) ∧ ‖v‖ ≤ 4⁻¹ + R * ‖outer l y v η‖

theorem Good.mono (h : Good U l ρ R) (le : R ≤ R') : Good U l ρ R' :=
  ⟨h.1, h.2, h.3, h.4.trans le, h.5, fun y m v η b => (h.6 y m v η b).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩

structure Offset (U : Set (Par n)) (R : ℝ) (t : Vec n) : Prop where
  le : ‖t‖ ≤ 2⁻¹
  ne : ∀ y ∈ U, 1 ≤ R * ‖y.2.2.2 ⬝ᵥ t‖

theorem Offset.mono (h : Offset U R t) (le : R ≤ R') : Offset U R' t := ⟨h.1, fun y m => (h.2 y m).trans (by gcongr)⟩

@[simp] theorem atomVec_zero' : atomVec (0 : Atom n) = 0 := map_zero atomHom

variable (n) in
theorem exists_ball : ∃ k : ℕ, ∀ {ψ : Vec n → ℝ} {c U l ρ R τ t} {a : Atom n → ℝ}, Small 3 ρ c ψ → Good U l ρ R → exp τ ≤ R → ‖t‖ ≤ 2⁻¹ →
    (∀ s, |a s| ≤ 1) → (a 0 = 0 ∨ 0 ≤ τ ∨ Offset U R t) →
    Reg U 3 (ball a ψ l t τ) (c * R ^ k / l ^ 2 * exp τ) ∧ ∀ y ∈ U, Summable fun s => a s * term ψ l τ (t + atomVec s) y := by
  obtain ⟨k, C, C0, h⟩ := exists_ball_le n
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * 12 ^ k) (one_lt_two (α := ℝ))
  refine ⟨j + 2 * k, fun {ψ c U l ρ R τ t a} s g eτ t1 a1 off => ?_⟩
  have R2 := g.two; have l1 := g.one; have c0 := s.nonneg
  refine (h (R := 12 * R ^ 2) (τ := τ) s g.1 (by linarith) (by nlinarith) (by linarith) a1 fun v z y m η b => ?_).imp_left (·.mono ?_)
  · obtain ⟨b₁, b₂⟩ := g.side y m _ η b
    refine ⟨b₁.trans (by gcongr; nlinarith), ?_⟩
    have u0 := exp_pos (-τ); have ν0 := norm_nonneg (outer l y (t + atomVec v) η)
    have main (k : 1 + ‖t + atomVec v‖ ≤ 6 * (R * ‖outer l y (t + atomVec v) η‖)) :
        (1 + ‖t + atomVec v‖) * (1 + exp (-τ)) ≤ 12 * R ^ 2 * (1 + exp (-τ) * ‖outer l y (t + atomVec v) η‖) := by
      have : 1 ≤ R * exp (-τ) := by rwa [exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul]
      grw [k, show 1 + exp (-τ) ≤ 2 * (R * exp (-τ)) by nlinarith]; linarith [sq_nonneg R]
    obtain rfl | ne := eq_or_ne v 0
    · obtain pos | off := off.resolve_left z
      · have k : 1 + ‖t + atomVec 0‖ ≤ 2 + R * ‖outer l y (t + atomVec 0) η‖ := by linarith
        have : 1 ≤ R * exp (-τ) := by rwa [exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul]
        grw [k, show 1 + exp (-τ) ≤ 2 by linarith [exp_le_one_iff.2 (neg_nonpos.2 pos)]]
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith : 0 ≤ R) ν0), mul_nonneg (by linarith : 0 ≤ R) ν0]
      refine main ?_
      simp only [atomVec_zero', add_zero]
      linarith [(off.ne y m).trans (mul_le_mul_of_nonneg_left (norm_fst_le (outer l y t η)) (by linarith))]
    exact main (by linarith [one_le_atom ne, norm_le_add_norm_add' t (atomVec v)])
  calc _ = c * (C * 12 ^ k * R ^ (2 * k)) / l ^ 2 * exp τ := by rw [pow_mul, mul_pow]; ring
    _ ≤ _ := by grw [pow_add, hj]; gcongr

def early (a : Atom n → ℝ) (ψ : Vec n → ℝ) (l : ℝ) (t : Vec n) (T : ℝ) (y : Par n) : ℝ := ∫ τ in Iic T, ball a ψ l t τ y

theorem reg_before {f : ℝ → Par n → ℝ} (o : IsOpen U) (h : ∀ τ ≤ T, Reg U 3 (f τ) (c * exp τ)) (m : ∀ y, Measurable (f · y)) :
    Reg U 3 (fun y => ∫ τ in Iic T, f τ y) (c * exp T) ∧ ∀ y ∈ U, IntegrableOn (f · y) (Iic T) := by
  have i := (integrableOn_exp_Iic T).const_mul c
  have e (F : ℝ → ℝ) : ∫ τ in Iic T, F (min τ T) = ∫ τ in Iic T, F τ := setIntegral_congr_fun measurableSet_Iic fun τ b => by rw [min_eq_left b]
  have := Reg.integral (μ := volume.restrict (Iic T)) o (fun τ => h _ (min_le_right τ T))
    (IntegrableOn.congr_fun i (fun τ b => by simp only [min_eq_left (mem_Iic.1 b)]) measurableSet_Iic)
    fun y _ => ((m y).comp (measurable_id.min measurable_const)).aestronglyMeasurable
  rw [e fun τ => c * exp τ, integral_const_mul, integral_exp_Iic] at this
  exact ⟨this.congr fun y => (e (f · y)).symm, fun y u => i.mono' (m y).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun τ b => (h τ b).le y u)⟩

open Classical in
theorem ball_eq (s : Summable fun s => a s * term ψ l τ (t + atomVec s) y) :
    ball a ψ l t τ y = a 0 * term ψ l τ t y + ball (fun s => if s = 0 then 0 else a s) ψ l t τ y := by
  rw [ball, s.tsum_eq_add_tsum_ite 0]; simp [ball]

open Classical in
theorem ball_eq' (s : Summable fun s => (if s = 0 then 0 else a s) * term ψ l τ (t + atomVec s) y) :
    ball a ψ l t τ y = a 0 * term ψ l τ t y + ball (fun s => if s = 0 then 0 else a s) ψ l t τ y :=
  ball_eq (s.congr_cofinite ((eventually_cofinite_ne 0).mono fun _ z => by simp [z]))

def centred (a : Atom n → ℝ) (ψ : Vec n → ℝ) (l τ : ℝ) (y : Par n) : ℝ := ball a ψ l 0 τ y - if τ ≤ 0 then ψ 0 else 0

variable (n) in
theorem exists_centred : ∃ k : ℕ, ∀ {ψ : Vec n → ℝ} {c U l ρ R τ} {a : Atom n → ℝ}, Small 3 ρ c ψ → Good U l ρ R → exp τ ≤ R → l ≤ R →
    (∀ s, |a s| ≤ 1) → a 0 = 1 → Reg U 3 (centred a ψ l τ) (c * R ^ k * exp τ) := by
  classical
  obtain ⟨k, h⟩ := exists_ball n
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * moment 3 + 1) (one_lt_two (α := ℝ))
  refine ⟨j + (k + 3), fun {ψ c U l ρ R τ a} s g eτ lR a1 a0 => ?_⟩
  have R2 := g.two; have l1 := g.one; have c0 := s.nonneg; have m0 := moment_nonneg 3
  have b : c * R ^ k / l ^ 2 * exp τ ≤ c * R ^ (k + 3) * exp τ := by
    grw [div_le_self (by positivity) (one_le_pow₀ l1)]; gcongr <;> linarith
  obtain neg | pos := le_or_gt τ 0
  · obtain ⟨r, sum⟩ := h (t := 0) (a := fun s => if s = 0 then 0 else a s) s g eτ (by simp) (fun s => by split_ifs <;> simp [a1]) (by simp)
    refine (((reg_zero s g.1 l1 g.dir neg).add r).mono ?_).congr_on g.1 fun y m => ?_
    · grw [b, lR, pow_le_pow_right₀ (by linarith : 1 ≤ R) (Nat.le_add_left 3 k), pow_add R j, ← pow_le_pow_left₀ two_pos.le R2 j, ← hj]
      linarith
    · simp only [centred, neg, if_true]; rw [ball_eq' (by convert sum y m), a0]; ring_nf
  refine ((h (t := 0) s g eτ (by simp) a1 (.inr (.inl pos.le))).1.mono (b.trans ?_)).congr fun y => by simp [centred, pos.not_ge]
  gcongr _ * R ^ ?_ * _ <;> linarith

theorem ball_mul (c : ℝ) : ball a (fun v => c * ψ v) l t τ y = c * ball a ψ l t τ y := by
  simp only [ball, term, blur, mul_left_comm _ c, integral_const_mul, tsum_mul_left]

theorem exists_ball_bound_natural_coordinates (n N : ℕ) : ∃ C ≥ 0, ∀ {k : Atom n →+ ℤ} {φ ψ β : Vec n → ℝ} {F} {A B : FrequencySpace n → ℝ} {e t y} {l τ c d Z : ℝ},
    HasSpectrum φ F → HasSpectrum ψ (A ·) → HasSpectrum β (B ·) → (∀ ξ, 0 ≤ B ξ) → Odd (k e) → 0 < Z → Z * ‖outer l y (atomVec e) 0‖ ≤ exp τ →
    (Summable fun s => signOf k s * term φ l τ (t + atomVec s) y) → (Summable fun s => signOf k s * term ψ l τ (0 + atomVec s) y) →
    (Summable fun s => signOf k s * term β l (τ - log 2) (0 + atomVec s) y) →
    (∀ ξ, |c| * ‖F ξ‖ - d * A ξ ≤ (2 + 2 * cos (angle ξ (side y (atomVec e) 0))) ^ (N + 1) * B ξ) →
    c * ball (signOf k) φ l t τ y - d * ball (signOf k) ψ l 0 τ y ≤ C * (Z⁻¹ ^ 2) ^ (N + 1) * ball (signOf k) β l 0 (τ - log 2) y := by
  obtain ⟨C, C0, h⟩ := exists_mass_sub_le_pow_mul (n := n) N
  refine ⟨C, C0, fun {k φ ψ β F A B e t y l τ c d Z} hφ hψ hβ B0 odd Z0 le s₁ s₂ s₃ key => ?_⟩
  let G : Vec n →+ Vec n := .mk' (fun t => side y t (l * y.1 ⬝ᵥ t)) fun _ _ => by ext; simp [side]; ring
  let α : Vec n →+ ℂ := .mk' (fun t => exp (-τ) • (y.2.2.2 ⬝ᵥ t)) (by simp [mul_add])
  have sum {φ t} (c : ℝ) (s : Summable fun s => signOf k s * term φ l τ (t + atomVec s) y) : HasSum
      (signed k (G.comp atomHom) (α.comp atomHom) 1 (fun v => c * φ v) (G t) (α t) ((exp τ * l) • y.2.2.1)) (c * ball (signOf k) φ l t τ y) :=
    (s.hasSum.mul_left c).congr_fun fun s => by
      simp only [signed, AddMonoidHom.comp_apply, ← map_add, one_smul, blur, mul_left_comm _ c, integral_const_mul]; rfl
  have small {x : ℂ} (b : ‖x‖ ≤ ‖outer l y (atomVec e) 0‖) : ‖exp (-τ) • x‖ ≤ Z⁻¹ := by
    grw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, b, exp_neg, inv_mul_le_iff₀ (exp_pos _), le_mul_inv_iff₀' Z0, le]
  refine h (A := fun ξ => d * A ξ) (c := exp (-τ) • (y.1 ⬝ᵥ atomVec e)) (hφ.const_mul c) (by simpa using hψ.const_mul d) hβ B0 (by simpa using key) odd ?_
    (small (by simp [outer])) (small (norm_fst_le (outer l y _ 0))) (sum c s₁) (by simpa using sum d s₂) (s₃.hasSum.congr_fun fun s => ?_)
  · ext; simp [G, side, exp_neg]; field_simp; ring
  simp only [signed, term, zero_add, AddMonoidHom.comp_apply, G, α, AddMonoidHom.mk'_apply, smul_smul, exp_neg, exp_sub, exp_log two_pos, signOf, atomHom_apply]
  congr 4 <;> field_simp

theorem capped_after {f : ℝ → Par n → ℝ} {x} (o : U ∈ 𝓝 x) (m : ∀ y, Measurable (f · y))
    (h : ∀ τ ≥ T, DifferentiableAt ℝ (f τ) x ∧ ‖fderiv ℝ (f τ) x‖ ≤ c * exp (-τ) ∧ -(c * exp (-τ)) ≤ f τ x ∧
      ∀ y ∈ U, f τ y ≤ c * exp (-τ) ∧ f τ y ≤ f τ x + fderiv ℝ (f τ) x (y - x) + c * exp (-τ) * ‖y - x‖ ^ 2) :
    Capped {y ∈ U | IntegrableOn (f · y) (Ioi T)} x (fun y => ∫ τ in Ioi T, f τ y) (c * exp (-T)) := by
  have i := (integrableOn_exp_neg_Ioi T).const_mul c
  have ae : ∀ᵐ τ ∂volume.restrict (Ioi T), T ≤ τ := ae_restrict_of_forall_mem measurableSet_Ioi fun _ b => (mem_Ioi.1 b).le
  have d : IntegrableOn (fun τ => fderiv ℝ (f τ) x) (Ioi T) := i.mono' ((measurable_deriv (f := fun τ => f (max τ T)) o
    (fun y _ => ((m y).comp (measurable_id.max measurable_const)).aestronglyMeasurable) fun τ => (h _ (le_max_right τ T)).1.hasFDerivAt).congr
      (ae.mono fun τ b => by simp only [max_eq_left b])) (ae.mono fun τ b => (h τ b).2.1)
  have ix : IntegrableOn (f · x) (Ioi T) := i.mono' (m x).aestronglyMeasurable
    (ae.mono fun τ b => abs_le.2 ⟨(h τ b).2.2.1, ((h τ b).2.2.2 x (mem_of_mem_nhds o)).1⟩)
  rw [← integral_exp_neg_Ioi, ← integral_const_mul]
  refine ⟨?_, fun y u => integral_mono_ae u.2 i (ae.mono fun τ b => ((h τ b).2.2.2 y u.1).1), ∫ τ in Ioi T, fderiv ℝ (f τ) x,
    norm_integral_le_of_norm_le i (ae.mono fun τ b => (h τ b).2.1), fun y u => ?_⟩
  · rw [← integral_neg]; exact integral_mono_ae i.neg ix (ae.mono fun τ b => (h τ b).2.2.1)
  have j := d.apply_continuousLinearMap (y - x)
  rw [ContinuousLinearMap.integral_apply d, ← integral_mul_const, ← integral_add ix j, ← integral_add (ix.fun_add j) (i.mul_const _)]
  exact integral_mono_ae u.2 ((ix.fun_add j).fun_add (i.mul_const _)) (ae.mono fun τ b => ((h τ b).2.2.2 y u.1).2)

theorem exists_major (h : Bump ψ) (J : ℕ) : ∃ (β : Vec n → ℝ) (F : FrequencySpace n → ℂ) (B : FrequencySpace n → ℝ), Bump β ∧ 0 < β 0 ∧ HasSpectrum ψ F ∧ HasSpectrum β (B ·) ∧
    ∀ ξ, ‖F ξ‖ ≤ B ξ ∧ ‖angle ξ‖ ^ J * ‖F ξ‖ ≤ B ξ := by
  obtain ⟨F, rapid, s⟩ := Regular.exists_spectrum (p := 0) (K := 0) h
  let A := (1 + ‖angle (n := n)‖) ^ J
  have A1 : 1 ≤ A := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (angle (n := n))))
  have : Rapid fun ξ : FrequencySpace n => A * (1 + ‖ξ‖) ^ J * ‖F ξ‖ + exp (-(1 + ‖ξ‖)) := fun N => by
    obtain ⟨C, c⟩ := rapid (N + J)
    refine ⟨A * C + N.factorial, fun ξ => ?_⟩
    rw [mul_add]; refine add_le_add (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (c ξ) (by positivity))) ?_
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _), ← div_le_iff₀' (by positivity)]; exact pow_div_factorial_le_exp _ (by positivity) _
  obtain ⟨B, cB, lB, all⟩ := this.exists_majorant (fun _ => by positivity) 0
  have B0 (ξ) : 0 < B ξ := lt_of_lt_of_le (by positivity) (lB ξ)
  have lB (ξ) := (le_add_of_nonneg_right (exp_pos _).le).trans (lB ξ)
  obtain ⟨β, r, t⟩ := all 0
  simp only [pow_zero, one_mul] at t
  refine ⟨β, F, B, r, ?_, by simpa using s, t, fun ξ => ⟨le_trans ?_ (lB ξ), le_trans ?_ (lB ξ)⟩⟩
  · have e := t.2 0
    simp only [map_zero, expMulI_zero, one_mul, integral_complex_ofReal, Complex.ofReal_inj] at e
    exact e ▸ integral_pos_of_integrable_nonneg_nonzero cB t.1.re (fun ξ => (B0 ξ).le) (B0 0).ne'
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (by simp)))
  rw [← mul_pow]; gcongr; exact (angle.le_opNorm ξ).trans (by gcongr <;> simp)

structure Along (U : Set (Par n)) (k : Atom n →+ ℤ) (e : Atom n) (l X T : ℝ) : Prop where
  odd : Odd (k e)
  one : 1 ≤ T
  side : ∀ y ∈ U, ‖side y (atomVec e) 0‖ ≤ X⁻¹
  outer : ∀ y ∈ U, X * ‖outer l y (atomVec e) 0‖ ≤ exp T

set_option maxHeartbeats 800000 in
theorem exists_touch (h : Bump ψ) (L K : ℕ) : ∃ (J N : ℕ) (β : Vec n → ℝ) (ρ : ℝ), Bump β ∧ 1 ≤ ρ ∧ ∀ᶠ X : ℝ in atTop, ∃ κ, |κ| ≤ (X ^ K)⁻¹ ∧
    ∀ {U l T t k e x}, Good U l ρ (X ^ L) → Offset U (X ^ L) t → Along U k e l X T → l ≤ X ^ L → exp T ≤ X ^ L → Metric.closedBall x (X ^ L)⁻¹ ⊆ U →
    ∃ d, |d| ≤ 1 ∧ d * pass J N (side x (atomVec e) 0) β 0 = κ ∧ ∀ c, |c| ≤ 1 →
      let f y τ := c * ball (signOf k) (pass J N (side x (atomVec e) 0) ψ) l t τ y - d * centred (signOf k) (pass J N (side x (atomVec e) 0) β) l τ y
      Integrable (f x) → Capped {y ∈ U | Integrable (f y)} x (fun y => (∫ τ, f y τ) - c * early (signOf k) ψ l t T y) (X ^ K)⁻¹ := by
  obtain ⟨k₁, hb⟩ := exists_ball n
  obtain ⟨k₂, hc⟩ := exists_centred n
  obtain ⟨J, hJ⟩ : ∃ J, J = L * (k₁ + k₂ + 1) + 1 + (K + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (L + 1) * (k₁ + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (A + (K + 1)) := ⟨_, rfl⟩
  obtain ⟨C, C0, late⟩ := exists_ball_bound_natural_coordinates n N
  obtain ⟨β, F, B, bβ, β0, sψ, sβ, major⟩ := exists_major h J
  have B0 (ξ) := (norm_nonneg _).trans (major ξ).1
  obtain ⟨ρ, ρ0, c₀, sm₁, sm₂⟩ : ∃ ρ > 0, ∃ c, Small (3 + J) ρ c ψ ∧ Small (3 + J) ρ c β := by
    obtain ⟨r, p, a⟩ := h.exists_radius
    obtain ⟨r', -, b⟩ := bβ.exists_radius
    obtain ⟨c, -, a⟩ := exists_small h a (3 + J)
    obtain ⟨c', -, b⟩ := exists_small bβ b (3 + J)
    exact ⟨max r r', by positivity, max c c', a.mono le_rfl (by simp) (by simp), b.mono le_rfl (by simp) (by simp)⟩
  have c0 := sm₁.nonneg
  have J1 : (1 : ℝ) ≤ J ^ (N + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
  refine ⟨J, N + 1, β, ρ + 1, bβ, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 15, eventually_ge_atTop (2 * C), eventually_ge_atTop (((N + 1 : ℕ) : ℝ) * J), eventually_ge_atTop (2 ^ (N + 1) * c₀),
    eventually_ge_atTop (|2 * (J : ℝ) ^ (N + 1)| * c₀), eventually_ge_atTop (2 * β 0), eventually_ge_atTop (2 / β 0)] with X X10 XC XN Xc XJ Xβ Xβ'
  have X1 : 1 ≤ X := by linarith
  have X0 : 0 < X := by linarith
  have XK : X ^ K * X ≤ X ^ J := by rw [← pow_succ]; gcongr; omega
  have X2 : X * X ≤ X ^ J := by rw [← sq]; gcongr; omega
  refine ⟨2 * β 0 / X ^ J, by rw [abs_of_pos (by positivity)]; grw [Xβ, ← XK]; exact le_of_eq (by field_simp), ?_⟩
  intro U l T t k e x g off al lX TX sub
  have xU := sub (Metric.mem_closedBall_self (by positivity))
  have l1 := g.one
  have hε := al.side x xU
  generalize eε : side x (atomVec e) 0 = ε at hε
  have rad : ρ + (N + 1 : ℕ) * (J * ‖ε‖) ≤ ρ + 1 := by grw [hε, ← mul_assoc, XN, mul_inv_cancel₀ X0.ne']
  have big {φ} (s : Small (3 + J) ρ c₀ φ) : Small 3 (ρ + 1) X (pass J (N + 1) ε φ) := (s.pass ε J _).mono (by omega) rad Xc
  have tiny {φ} (s : Small (3 + J) ρ c₀ φ) : Small 3 (ρ + 1) (X / X ^ J) fun v => pass J (N + 1) ε φ v - φ v :=
    (s.pass_sub ε _).mono le_rfl rad (by grw [Xc, hε, inv_pow]; rfl)
  have near := abs_le.1 (((tiny sm₂).abs_le 0).trans (show _ ≤ β 0 / 2 by
    grw [← X2]; rw [div_le_iff₀ β0] at Xβ'; rw [div_le_iff₀ (by positivity)]; nlinarith))
  have p0 : 0 < pass J (N + 1) ε β 0 := by linarith [near.1]
  obtain ⟨d, d₁, d₂, de⟩ : ∃ d, 1 / X ^ J ≤ d ∧ d ≤ 4 / X ^ J ∧ d * pass J (N + 1) ε β 0 = 2 * β 0 / X ^ J :=
    ⟨2 * β 0 / pass J (N + 1) ε β 0 / X ^ J, by gcongr; rw [le_div_iff₀ p0]; linarith [near.2], by gcongr; rw [div_le_iff₀ p0]; linarith [near.1], by field_simp⟩
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) d₁
  have d1 : d ≤ 1 := d₂.trans ((div_le_one (by positivity)).2 (by nlinarith only [X2, X10]))
  refine ⟨d, by rwa [abs_of_pos d0], de, fun c c1 => ?_⟩
  intro f ix
  have drop {x : ℝ} (p : 0 ≤ x) : x / l ^ 2 ≤ x := div_le_self p (one_le_pow₀ l1)
  have eτ {τ} (b : τ ≤ T) := (exp_le_exp.2 b).trans TX
  have first {φ c} (s : Small 3 (ρ + 1) c φ) {τ} (b : τ ≤ T) := hb s g (eτ b) off.le (abs_signOf k) (.inr (.inr off))
  have smψ : Small 3 (ρ + 1) c₀ ψ := sm₁.mono (by omega) (by simp) le_rfl
  obtain ⟨r₁, i₁⟩ := reg_before g.1 (fun τ b => (first (tiny sm₁) b).1) fun _ => measurable_ball (tiny sm₁).bump _
  obtain ⟨-, i₀⟩ := reg_before g.1 (fun τ b => (first smψ b).1) fun _ => measurable_ball h _
  obtain ⟨r₂, i₂⟩ := reg_before (T := T) g.1 (fun τ b => hc (big sm₂) g (eτ b) lX (abs_signOf k) (signOf_zero k))
    fun _ => (measurable_ball (big sm₂).bump _).sub (.ite measurableSet_Iic measurable_const measurable_const)
  have pw {j} (b : j ≤ k₁ + k₂) : X * (X ^ L) ^ j * exp T / X ^ J ≤ 1 / X ^ (K + 1) := by
    grw [TX, pow_le_pow_right₀ (one_le_pow₀ X1) b]; rw [hJ, pow_add X (_ + 1), pow_succ X (L * _), pow_mul, pow_succ (X ^ L)]; exact le_of_eq (by field_simp)
  have cap₁ := (((r₁.smul c).sub (r₂.smul d)).mono (D := 5 / X ^ (K + 1)) (by
    grw [c1, abs_of_pos d0, d₂, drop (by positivity)]
    refine le_of_eq_of_le (by ring) ((add_le_add (pw (j := k₁) (by simp)) (mul_le_mul_of_nonneg_left (pw (j := k₂) (by simp)) four_pos.le)).trans_eq (by ring)))).capped g.2 xU
  have cap₂ := capped_after (T := T) (c := 10 / X ^ (K + 1) * exp T) (g.1.mem_nhds xU)
    (f := fun τ y => c * ball (signOf k) (pass J (N + 1) ε ψ) l t τ y - d * ball (signOf k) (pass J (N + 1) ε β) l 0 τ y)
    (fun _ => ((measurable_ball (big sm₁).bump _).const_mul c).sub ((measurable_ball (big sm₂).bump _).const_mul d)) fun τ b => by
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = X * exp (τ - T) := ⟨_, rfl⟩
      have XZ : X ≤ Z := hZ ▸ le_mul_of_one_le_right X0.le (one_le_exp (by linarith))
      have Z1 : 1 ≤ Z := by linarith
      have Z0 : 0 < Z := by linarith
      have T1 := al.one
      have LZ : X ^ L ≤ Z ^ (L + 1) := by grw [XZ]; gcongr; simp
      have eZ : exp τ ≤ Z ^ (L + 1) := calc
        _ = exp T * (1 * exp (τ - T)) := by simp [← exp_add]
        _ ≤ Z ^ L * (X * exp (τ - T)) := by grw [TX]; gcongr
        _ = _ := by rw [← hZ, pow_succ]
      have reg {φ t σ} (s : Small 3 (ρ + 1) X φ) (a : ‖t‖ ≤ 2⁻¹) (p : 0 ≤ σ) (q : σ ≤ τ) :
          Reg U 3 (ball (signOf k) φ l t σ) (Z ^ A) ∧ ∀ y ∈ U, Summable fun s => signOf k s * term φ l σ (t + atomVec s) y :=
        have q := (exp_le_exp.2 q).trans eZ
        (hb s (g.mono LZ) q a (abs_signOf k) (.inr (.inl p))).imp_left (·.mono (by grw [drop (by positivity), q, XZ, hA]; exact le_of_eq (by ring)))
      obtain ⟨r₁, s₁⟩ := reg (big sm₁) off.le (by linarith) le_rfl
      obtain ⟨r₂, s₂⟩ := reg (t := 0) (big sm₂) (by simp) (by linarith) le_rfl
      obtain ⟨r₃, s₃⟩ := reg (t := 0) (σ := τ - log 2) ((sm₂.mul (2 * J ^ (N + 1))).mono (by omega) (by simp) XJ) (by simp)
        (by linarith [log_le_sub_one_of_pos two_pos]) (by linarith [log_pos one_lt_two])
      let η := (Z ^ (A + (K + 1)))⁻¹
      have η0 : 0 < η := by positivity
      have η1 : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ Z1)
      have bound {y} (u : y ∈ U) (c d : ℝ) (key : ∀ ξ, passAt J (N + 1) (angle ξ ε) * (|c| * ‖F ξ‖ - d * B ξ) ≤
          (2 + 2 * cos (angle ξ (side y (atomVec e) 0))) ^ (N + 1) * (2 * J ^ (N + 1) * B ξ)) :
          c * ball (signOf k) (pass J (N + 1) ε ψ) l t τ y - d * ball (signOf k) (pass J (N + 1) ε β) l 0 τ y ≤ Z ^ A * η ^ 4 := by
        refine (late (A := fun ξ => passAt J (N + 1) (angle ξ ε) * B ξ) (B := fun ξ => 2 * J ^ (N + 1) * B ξ) (spectrum_pass sψ J (N + 1) ε)
          (by simpa using spectrum_pass sβ J (N + 1) ε) (by simpa only [← Complex.ofReal_mul] using sβ.const_mul (2 * J ^ (N + 1)))
          (fun ξ => mul_nonneg (by positivity) (B0 ξ)) al.odd Z0 ?_ (s₁ y u) (s₂ y u) (s₃ y u) fun ξ => le_of_eq_of_le ?_ (key ξ)).trans ?_
        · grw [hZ, mul_right_comm, al.outer y u, ← exp_add]; simp
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (passAt_mem ..).1]; ring
        calc _ ≤ Z ^ 2 * (Z⁻¹ ^ 2) ^ (N + 1) * Z ^ A := by grw [(abs_le.1 (r₃.le y u)).2, show C ≤ Z ^ 2 by nlinarith only [XC, XZ, Z1, C0]]
          _ = _ := by simp only [η, hN, inv_pow]; field_simp; ring
      have up {y} (u : y ∈ U) := bound u c d fun ξ => by
        obtain ⟨p₀, p₁, -⟩ := passAt_mem J (N + 1) (angle ξ ε)
        have cF := mul_le_of_le_one_left (norm_nonneg (F ξ)) c1
        have := B0 ξ
        obtain b | b := le_total ‖angle ξ‖ X
        · have s : |angle ξ (side y (atomVec e) 0)| ≤ 1 := ((angle ξ).le_of_opNorm_le_of_le b (al.side y u)).trans_eq (mul_inv_cancel₀ X0.ne')
          calc _ ≤ 1 * (1 * B ξ) := by grw [show |c| * ‖F ξ‖ - d * B ξ ≤ 1 * B ξ by linarith [(major ξ).1, mul_nonneg d0.le this], p₁]
            _ ≤ _ := by gcongr ?_ * (?_ * _); exacts [pow_nonneg (by linarith [cos_pos_of_le_one s]) _, one_le_pow₀ (by linarith [cos_pos_of_le_one s]), by linarith]
        refine (mul_nonpos_of_nonneg_of_nonpos p₀ (sub_nonpos.2 (cF.trans ?_))).trans
          (mul_nonneg (pow_nonneg (by linarith [neg_one_le_cos (angle ξ (side y (atomVec e) 0))]) _) (by positivity))
        grw [← d₁, ← (major ξ).2, ← pow_le_pow_left₀ X0.le b J]; exact le_of_eq (by field_simp)
      have low := bound xU (-c) (-d) fun ξ => by
        obtain ⟨p₀, -, p₂⟩ := passAt_mem J (N + 1) (angle ξ ε)
        have := B0 ξ
        grw [eε, abs_neg, show |c| * ‖F ξ‖ - -d * B ξ ≤ 2 * B ξ by
          linarith [mul_le_of_le_one_left (norm_nonneg (F ξ)) c1, mul_le_of_le_one_left this d1, (major ξ).1], p₂]
        linarith
      have r := ((r₁.smul c).sub (r₂.smul d)).mono (D := 2 * Z ^ A) (by grw [c1, abs_of_pos d0, d1]; linarith)
      simp only [smul_eq_mul] at r
      obtain ⟨m₁, m₂⟩ := r.near_max (x := x) (η := η) g.2 η0 η1 ((Metric.closedBall_subset_closedBall (inv_anti₀ (by positivity)
        (LZ.trans (pow_le_pow_right₀ Z1 (by rw [hA]; linarith [Nat.zero_le (L * k₁)]))))).trans sub) fun y u => by linarith [up u]
      have fin : 10 * (Z ^ A * η) ≤ 10 / X ^ (K + 1) * exp T * exp (-τ) := calc
        _ = 10 / (Z ^ K * Z) := by simp only [η]; field_simp; ring
        _ ≤ 10 / (X ^ K * Z) := by gcongr
        _ = _ := by rw [hZ, exp_sub, exp_neg]; field_simp; ring
      have four : Z ^ A * η ^ 4 ≤ Z ^ A * η := by gcongr; exact pow_le_of_le_one η0.le η1 (by simp)
      have pos : 0 < Z ^ A * η := by positivity
      exact ⟨(r.hasFDerivAt xU).differentiableAt, by linarith, by linarith, fun y u => ⟨by linarith [up u], (m₂ y u).trans (by gcongr _ + ?_ * _; linarith)⟩⟩
  have cap := (cap₁.mono le_rfl (sep_subset U fun y => Integrable (f y))).add (cap₂.mono (V := {y ∈ U | Integrable (f y)}) le_rfl fun y u => ⟨u.1, (integrableOn_congr_fun (f := f y)
    (fun τ (b : T < τ) => by simp [f, centred, show ¬τ ≤ 0 by linarith [al.one]]) measurableSet_Ioi).1 u.2.integrableOn⟩)
  refine (cap.mono ?_ le_rfl).congr ⟨xU, ix⟩ fun y ⟨u, i⟩ => ?_
  · calc _ = 15 / X ^ (K + 1) := by rw [Real.exp_neg]; field_simp; norm_num
      _ ≤ X / X ^ (K + 1) := by gcongr
      _ = _ := by field_simp; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := T) i.integrableOn i.integrableOn, add_sub_right_comm]
  congr 1
  · simp only [early, smul_eq_mul, ← integral_const_mul]
    rw [← integral_sub i.integrableOn ((i₀ y u).const_mul c), ← integral_sub ((i₁ y u).const_mul c) ((i₂ y u).const_mul d)]
    refine setIntegral_congr_fun measurableSet_Iic fun τ b => ?_
    have : ball (signOf k) (pass J (N + 1) ε ψ) l t τ y = _ := (tsum_congr fun s => by
      simp only [term, ← mul_add, ← blur_add (tiny sm₁).bump h, sub_add_cancel]).trans (((first (tiny sm₁) b).2 y u).tsum_add ((first smψ b).2 y u))
    simp only [f, this]; simp only [ball]; ring
  exact setIntegral_congr_fun measurableSet_Ioi fun τ (b : T < τ) => by simp [f, centred, show ¬τ ≤ 0 by linarith [al.one]]

end FormsAsCovers.Infinity.Polar
