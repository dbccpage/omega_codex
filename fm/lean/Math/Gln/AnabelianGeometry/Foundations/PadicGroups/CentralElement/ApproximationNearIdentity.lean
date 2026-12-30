import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.TangentSpace
noncomputable section
open Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
variable {r : ℕ} [Fact r.Prime] {B : Type} [NormedRing B] [NormedAlgebra ℚ_[r] B]
  [FiniteDimensional ℚ_[r] B]

theorem tendsto_inverse_one_add_pow_smul {Y : ℕ → B} {X : B} (ht : Tendsto Y atTop (𝓝 X)) :
    Tendsto (fun m => Ring.inverse (1 + (r : ℚ_[r]) ^ m • Y m)) atTop (𝓝 1) := by
  have : CompleteSpace B := FiniteDimensional.complete ℚ_[r] B
  have h1 : Tendsto (fun m => 1 + (r : ℚ_[r]) ^ m • Y m) atTop (𝓝 ((1 : Bˣ) : B)) := by
    simpa using ((tendsto_padic_prime_pow_zero (r := r)).smul ht).const_add (1 : B)
  simpa [Function.comp_def] using (NormedRing.inverse_continuousAt (1 : Bˣ)).tendsto.comp h1

theorem conj_sub_mem_tangentSubmodule (P P₀ : Submonoid B) (hu : ∀ g ∈ P, IsUnit g)
    (hc : ∀ a ∈ P, ∀ g ∈ P, a * g * Ring.inverse a * Ring.inverse g ∈ P₀) (a : B) (ha : a ∈ P)
    (X : B) (hX : X ∈ TangentSubmodule r P) : a * X * Ring.inverse a - X ∈ TangentSubmodule r P₀ := by
  obtain ⟨Y, hY, ht⟩ := hX
  refine ⟨fun m => (a * Y m * Ring.inverse a - Y m) * Ring.inverse (1 + (r : ℚ_[r]) ^ m • Y m),
    fun m => ?_, ?_⟩
  · convert hc a ha _ (hY m) using 1
    beta_reduce
    have h1 := Ring.mul_inverse_cancel _ (hu _ (hY m))
    have h2 := Ring.mul_inverse_cancel _ (hu _ ha)
    generalize Ring.inverse (1 + (r : ℚ_[r]) ^ m • Y m) = w at h1
    nth_rewrite 1 [← h1]
    rw [← smul_mul_assoc, ← add_mul, mul_add, mul_one, add_mul a, h2, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    congr 1
    abel
  · simpa using (((ht.const_mul a).mul_const (Ring.inverse a)).sub ht).mul (tendsto_inverse_one_add_pow_smul ht)

theorem lie_mem_tangentSubmodule (P P₀ : Submonoid B) (hu : ∀ g ∈ P, IsUnit g)
    (hc : ∀ a ∈ P, ∀ g ∈ P, a * g * Ring.inverse a * Ring.inverse g ∈ P₀)
    (X : B) (hX : X ∈ TangentSubmodule r P) (Z : B) (hZ : Z ∈ TangentSubmodule r P) :
    X * Z - Z * X ∈ TangentSubmodule r P₀ := by
  obtain ⟨Y, hY, ht⟩ := hX
  have h := ((ht.mul_const Z).sub (ht.const_mul Z)).mul (tendsto_inverse_one_add_pow_smul (r := r) ht)
  rw [mul_one] at h
  refine (isClosed_tangentVectorSet P₀).mem_of_tendsto h (Eventually.of_forall fun m => ?_)
  rw [← mem_tangentSubmodule_iff, ← Submodule.smul_mem_iff _ (padic_prime_pow_ne_zero₃ (r := r) m)]
  convert conj_sub_mem_tangentSubmodule P P₀ hu hc _ (hY m) Z hZ using 1
  have h1 := Ring.mul_inverse_cancel _ (hu _ (hY m))
  generalize Ring.inverse (1 + (r : ℚ_[r]) ^ m • Y m) = w at h1
  have h2 : Z = Z * (1 + (r : ℚ_[r]) ^ m • Y m) * w := by rw [mul_assoc, h1, mul_one]
  nth_rewrite 4 [h2]
  rw [← sub_mul, ← smul_mul_assoc]
  congr 1
  simp [mul_add, add_mul, smul_sub]

theorem exists_norm_mul_sub_one_le_half (P P₀ : Submonoid B) (h : TangentSubmodule r P ≤ TangentSubmodule r P₀) :
    ∃ δ > 0, ∀ g ∈ P, ‖g - 1‖ < δ → ∃ x ∈ P₀, ‖g * x - 1‖ ≤ ‖g - 1‖ / 2 := by
  have : ProperSpace B := FiniteDimensional.proper ℚ_[r] B
  by_contra hn
  push Not at hn
  have q0 : 0 < ‖(r : ℚ_[r])‖ := by simpa using norm_pos_iff.2 (padic_prime_pow_ne_zero₃ (r := r) 1)
  have q1 : ‖(r : ℚ_[r])‖ < 1 := Padic.norm_p_lt_one
  have h1 : ∀ M : ℕ, ∃ m, M ≤ m ∧ ∃ Y ∈ Metric.closedBall (0 : B) 1, 1 + (r : ℚ_[r]) ^ m • Y ∈ P ∧
      ∀ Z, 1 + (r : ℚ_[r]) ^ m • Z ∈ P₀ →
        ‖(r : ℚ_[r])‖ / 2 ≤ ‖Y + Z + (r : ℚ_[r]) ^ m • (Y * Z)‖ := by
    intro M
    obtain ⟨g, hg, hd, hx⟩ := hn (‖(r : ℚ_[r])‖ ^ M) (by positivity)
    have g0 : 0 < ‖g - 1‖ := by
      have := hx 1 P₀.one_mem
      rw [mul_one] at this
      linarith
    obtain ⟨m, a1, a2⟩ := exists_nat_pow_near_of_lt_one g0
      (hd.le.trans (pow_le_one₀ q0.le q1.le)) q0 q1
    have e : 1 + (r : ℚ_[r]) ^ m • (((r : ℚ_[r]) ^ m)⁻¹ • (g - 1)) = g := by
      rw [smul_inv_smul₀ (padic_prime_pow_ne_zero₃ _), add_sub_cancel]
    generalize ((r : ℚ_[r]) ^ m)⁻¹ • (g - 1) = Y at e
    subst e
    have qm := pow_pos q0 m
    refine ⟨m, Nat.le_of_lt_succ ((pow_lt_pow_iff_right_of_lt_one₀ q0 q1).1 (a1.trans hd)),
      Y, ?_, hg, fun Z hZ => ?_⟩
    · rw [add_sub_cancel_left, norm_smul, norm_pow] at a2
      rw [mem_closedBall_zero_iff]
      exact (mul_le_iff_le_one_right qm).1 a2
    · have := hx _ hZ
      rw [one_add_smul_mul_one_add_smul, add_sub_cancel_left (1 : B) (_ • (_ + _)), norm_smul, norm_pow] at this
      rw [pow_succ] at a1
      refine le_of_mul_le_mul_left ?_ qm
      linarith
  choose m hm Y hb hY hZ using h1
  obtain ⟨X, -, φ, hφ, ht⟩ := (isCompact_closedBall (0 : B) 1).tendsto_subseq hb
  have tm : Tendsto (fun k => m (φ k)) atTop atTop :=
    (tendsto_atTop_mono hm tendsto_id).comp hφ.tendsto_atTop
  have hX : X ∈ TangentSubmodule r P := mem_tangentVectorSet_of_frequently P X fun ε hε => tm.frequently
    ((ht.eventually (Metric.ball_mem_nhds X hε)).mono fun k hk =>
      ⟨Y (φ k), hY _, mem_ball_iff_norm.1 hk⟩).frequently
  obtain ⟨Z, z1, z2⟩ := (TangentSubmodule r P₀).neg_mem (h hX)
  have z3 := z2.comp tm
  have := ge_of_tendsto' ((ht.add z3).add (((tendsto_padic_prime_pow_zero (r := r)).comp tm).smul (ht.mul z3))).norm
    fun k => hZ (φ k) _ (z1 _)
  simp only [add_neg_cancel, zero_smul, add_zero, norm_zero] at this
  linarith

theorem exists_norm_mul_sub_one_le_half_pow (P P₀ : Submonoid B) (hle : P₀ ≤ P) (h : TangentSubmodule r P ≤ TangentSubmodule r P₀) :
    ∃ δ > 0, ∀ g ∈ P, ‖g - 1‖ < δ → ∀ n : ℕ, ∃ x ∈ P₀, ‖g * x - 1‖ ≤ ‖g - 1‖ * (1 / 2) ^ n := by
  obtain ⟨δ, hδ, H⟩ := exists_norm_mul_sub_one_le_half P P₀ h
  refine ⟨δ, hδ, fun g hg hd n => ?_⟩
  induction n with
  | zero => exact ⟨1, P₀.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, h1⟩ := ih
    obtain ⟨y, hy, h2⟩ := H _ (P.mul_mem hg (hle hx)) ((h1.trans (mul_le_of_le_one_right
      (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hd)
    refine ⟨x * y, P₀.mul_mem hx hy, ?_⟩
    rw [← mul_assoc, pow_succ]
    linarith
end PadicSections.G.FunctionFieldLanglands
