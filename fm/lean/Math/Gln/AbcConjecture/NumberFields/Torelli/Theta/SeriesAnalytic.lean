import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

private lemma norm_dotProduct_le {g : ℕ} (v w : Fin g → ℂ) : ‖v ⬝ᵥ w‖ ≤ g * (‖v‖ * ‖w‖) := by
  calc ‖v ⬝ᵥ w‖ = ‖∑ i, v i * w i‖ := rfl
    _ ≤ ∑ i, ‖v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin g, ‖v‖ * ‖w‖ := by
        gcongr with i
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = g * (‖v‖ * ‖w‖) := by simp

private lemma norm_mulVec_le {g : ℕ} (Ω : Fin g → Fin g → ℂ) (v : Fin g → ℂ) :
    ‖of Ω *ᵥ v‖ ≤ g * (‖Ω‖ * ‖v‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(of Ω *ᵥ v) i‖ = ‖Ω i ⬝ᵥ v‖ := rfl
    _ ≤ g * (‖Ω i‖ * ‖v‖) := norm_dotProduct_le _ _
    _ ≤ g * (‖Ω‖ * ‖v‖) := by gcongr; exact norm_le_pi_norm Ω i

private lemma norm_dotProduct_mulVec_le {g : ℕ} (Ω : Fin g → Fin g → ℂ) (v w : Fin g → ℂ) :
    ‖v ⬝ᵥ of Ω *ᵥ w‖ ≤ g ^ 2 * ‖Ω‖ * (‖v‖ * ‖w‖) := by
  calc _ ≤ g * (‖v‖ * ‖of Ω *ᵥ w‖) := norm_dotProduct_le _ _
    _ ≤ g * (‖v‖ * (g * (‖Ω‖ * ‖w‖))) := by gcongr; exact norm_mulVec_le Ω w
    _ = _ := by ring

private lemma exists_mul_norm_sq_le_dotProduct {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c > 0, ∀ v : Fin g → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
  have hq : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hq.continuousOn
  have hw0 : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
  refine ⟨w ⬝ᵥ Y *ᵥ w, by simpa using hY.dotProduct_mulVec_pos hw0, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs : ‖v‖⁻¹ • v ∈ sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hnv.ne']
  have h := isMinOn_iff.1 hmin _ hs
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  calc _ = ‖v‖ ^ 2 * (w ⬝ᵥ Y *ᵥ w) := by ring
    _ ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * (v ⬝ᵥ Y *ᵥ v))) := by gcongr
    _ = v ⬝ᵥ Y *ᵥ v := by field_simp

private lemma summable_prod_apply {f : ℤ → ℝ} (hf0 : 0 ≤ f) (hf : Summable f) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ j, f (n j)
  | 0 => Summable.of_finite
  | g + 1 => by
    have h := hf.mul_of_nonneg (summable_prod_apply hf0 hf g) hf0
      (fun n => Finset.prod_nonneg fun j _ => hf0 _)
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).1 ?_
    convert h using 1
    ext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ => Real.exp (-(c * |(k : ℝ)|)) := by
  have h : Summable fun k : ℕ => Real.exp (-(c * k)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.2 (by linarith))).congr
      fun k => ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h

private lemma summable_exp_neg_norm (g : ℕ) :
    Summable fun n : Fin g → ℤ => Real.exp (-‖fun j => (n j : ℂ)‖) := by
  have hc : (0 : ℝ) < 1 / (g + 1) := by positivity
  refine (summable_prod_apply (fun k => (Real.exp_pos _).le) (summable_exp_neg_mul_abs hc) g).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_sum]
  gcongr
  have hs : ∑ j, |(n j : ℝ)| ≤ g * ‖fun j => (n j : ℂ)‖ := by
    calc _ ≤ ∑ _j : Fin g, ‖fun j => (n j : ℂ)‖ := Finset.sum_le_sum fun j _ => by
          simpa [Complex.norm_intCast] using norm_le_pi_norm (fun j => (n j : ℂ)) j
      _ = _ := by simp
  have h0 : 0 ≤ ‖fun j => (n j : ℂ)‖ := norm_nonneg _
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_intCast_real_eq {g : ℕ} (n : Fin g → ℤ) :
    ‖fun j => (n j : ℝ)‖ = ‖fun j => (n j : ℂ)‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · simpa [Complex.norm_intCast] using norm_le_pi_norm (fun j => (n j : ℂ)) j
  · simpa [Complex.norm_intCast] using norm_le_pi_norm (fun j => (n j : ℝ)) j

private noncomputable def thetaTerm {g : ℕ} (a b : Fin g → ℂ) (n : Fin g → ℤ)
    (y : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) : ℂ :=
  exp (π * I * ((fun j => n j + a j) ⬝ᵥ of y.1 *ᵥ fun j => n j + a j) +
    2 * π * I * ((fun j => n j + a j) ⬝ᵥ fun j => y.2 j + b j))

private lemma differentiable_thetaTerm {g : ℕ} (a b : Fin g → ℂ) (n : Fin g → ℤ) :
    Differentiable ℂ (thetaTerm a b n) := by
  unfold thetaTerm
  simp only [dotProduct, mulVec, of_apply]
  fun_prop

private lemma neg_mul_sub_le_sub {p c δ G M A Z t P Q : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hGδ : G ^ 2 * δ ≤ c / 2)
    (hP : c * t ^ 2 - G ^ 2 * δ * t ^ 2 - G ^ 2 * M * (2 * A * t + A ^ 2) ≤ P)
    (hQ : -(G * ((t + A) * Z)) ≤ Q) :
    -(p * P) - 2 * (p * Q) ≤ p * G ^ 2 * M * A ^ 2 + 2 * p * G * A * Z +
      (2 * p * G ^ 2 * M * A + 2 * p * G * Z + 1) ^ 2 / (p * c) + -t := by
  set β := 2 * p * G ^ 2 * M * A + 2 * p * G * Z
  obtain ⟨K, hK⟩ : ∃ K, K = (β + 1) ^ 2 / (p * c) := ⟨_, rfl⟩
  rw [← hK]
  have hpc : 0 < p * c := by positivity
  have hKe : p * c * K = (β + 1) ^ 2 := by rw [hK]; field_simp
  have key : -(p * c / 2) * t ^ 2 + β * t ≤ K - t := by
    have : p * c * (-(p * c / 2) * t ^ 2 + β * t) ≤ p * c * (K - t) := by
      nlinarith [sq_nonneg (p * c * t - (β + 1)), sq_nonneg (β + 1)]
    exact le_of_mul_le_mul_left this hpc
  have e1 := mul_le_mul_of_nonneg_left hP hp.le
  have e2 := mul_le_mul_of_nonneg_left hQ hp.le
  have e3 : p * (G ^ 2 * δ * t ^ 2) ≤ p * (c / 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGδ (sq_nonneg t)) hp.le
  simp only [β] at key
  nlinarith

private lemma exists_norm_thetaTerm_le {g : ℕ} (a b : Fin g → ℂ) {Ω₀ : Fin g → Fin g → ℂ}
    (z₀ : Fin g → ℂ) (hΩ : Upper (of Ω₀)) :
    ∃ δ > 0, ∃ C, ∀ y ∈ ball (Ω₀, z₀) δ, ∀ n : Fin g → ℤ,
      ‖thetaTerm a b n y‖ ≤ C * Real.exp (-‖fun j => (n j : ℂ)‖) := by
  obtain ⟨c, hc, hq⟩ := exists_mul_norm_sq_le_dotProduct hΩ.2
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = g := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ‖Ω₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = ‖z₀‖ + 1 + ‖b‖ := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = ‖a‖ := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = min 1 (c / (2 * (G ^ 2 + 1))) := ⟨_, rfl⟩
  have hG : 0 ≤ G := hGd ▸ Nat.cast_nonneg g
  have hA : 0 ≤ A := hAd ▸ norm_nonneg _
  have hM : 0 ≤ M := by rw [hMd]; positivity
  have hZ : 0 ≤ Z := by rw [hZd]; positivity
  have hδ : 0 < δ := hδd ▸ lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := hδd ▸ min_le_left _ _
  have hGδ : G ^ 2 * δ ≤ c / 2 := by
    have h := min_le_right 1 (c / (2 * (G ^ 2 + 1)))
    rw [← hδd] at h
    calc G ^ 2 * δ ≤ (G ^ 2 + 1) * δ := by nlinarith
      _ ≤ (G ^ 2 + 1) * (c / (2 * (G ^ 2 + 1))) := by gcongr
      _ = c / 2 := by field_simp
  refine ⟨δ, hδ, Real.exp (π * G ^ 2 * M * A ^ 2 + 2 * π * G * A * Z +
    (2 * π * G ^ 2 * M * A + 2 * π * G * Z + 1) ^ 2 / (π * c)), fun y hy n => ?_⟩
  obtain ⟨Ω, z⟩ := y
  have hy' : ‖(Ω, z) - (Ω₀, z₀)‖ < δ := by rw [← dist_eq_norm]; exact hy
  have hΩd : ‖Ω - Ω₀‖ < δ := lt_of_le_of_lt (norm_fst_le ((Ω, z) - (Ω₀, z₀))) hy'
  have hzd : ‖z - z₀‖ < δ := lt_of_le_of_lt (norm_snd_le ((Ω, z) - (Ω₀, z₀))) hy'
  have hΩM : ‖Ω‖ ≤ M := by have := norm_sub_norm_le Ω Ω₀; rw [hMd]; linarith
  obtain ⟨w, hw⟩ : ∃ w : Fin g → ℂ, w = fun j => z j + b j := ⟨_, rfl⟩
  have hwZ : ‖w‖ ≤ Z := by
    have h1 : ‖w‖ ≤ ‖z‖ + ‖b‖ := hw ▸ norm_add_le z b
    have h2 := norm_sub_norm_le z z₀
    rw [hZd]; linarith
  obtain ⟨nc, hnc⟩ : ∃ nc : Fin g → ℂ, nc = fun j => (n j : ℂ) := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = ‖nc‖ := ⟨_, rfl⟩
  have ht : 0 ≤ t := htd ▸ norm_nonneg _
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℂ, u = nc + a := ⟨_, rfl⟩
  have hut : ‖u‖ ≤ t + A := by rw [hu, htd, hAd]; exact norm_add_le _ _
  have hsplit : u ⬝ᵥ of Ω *ᵥ u = nc ⬝ᵥ of Ω₀ *ᵥ nc + nc ⬝ᵥ of (Ω - Ω₀) *ᵥ nc +
      (nc ⬝ᵥ of Ω *ᵥ a + a ⬝ᵥ of Ω *ᵥ nc + a ⬝ᵥ of Ω *ᵥ a) := by
    have e1 : nc ⬝ᵥ of Ω *ᵥ nc = nc ⬝ᵥ of Ω₀ *ᵥ nc + nc ⬝ᵥ of (Ω - Ω₀) *ᵥ nc := by
      rw [← dotProduct_add, ← add_mulVec, of_add_of, add_sub_cancel]
    rw [← e1, hu, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have him : (nc ⬝ᵥ of Ω₀ *ᵥ nc).im =
      (fun j => (n j : ℝ)) ⬝ᵥ (of Ω₀).map im *ᵥ fun j => (n j : ℝ) := by
    simp [hnc, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have h1 : c * t ^ 2 ≤ (nc ⬝ᵥ of Ω₀ *ᵥ nc).im := by
    rw [him, htd, hnc]
    have := hq fun j => (n j : ℝ)
    rwa [norm_intCast_real_eq] at this
  have h2 : ‖nc ⬝ᵥ of (Ω - Ω₀) *ᵥ nc‖ ≤ G ^ 2 * δ * t ^ 2 := by
    calc _ ≤ (g : ℝ) ^ 2 * ‖Ω - Ω₀‖ * (‖nc‖ * ‖nc‖) := norm_dotProduct_mulVec_le _ _ _
      _ = G ^ 2 * ‖Ω - Ω₀‖ * (t * t) := by rw [hGd, htd]
      _ ≤ G ^ 2 * δ * (t * t) := by gcongr
      _ = _ := by ring
  have hbil : ∀ v v' : Fin g → ℂ, ‖v ⬝ᵥ of Ω *ᵥ v'‖ ≤ G ^ 2 * M * (‖v‖ * ‖v'‖) := fun v v' =>
    (norm_dotProduct_mulVec_le _ _ _).trans (by rw [← hGd]; gcongr)
  have h3 : ‖nc ⬝ᵥ of Ω *ᵥ a + a ⬝ᵥ of Ω *ᵥ nc + a ⬝ᵥ of Ω *ᵥ a‖ ≤
      G ^ 2 * M * (2 * A * t + A ^ 2) := by
    have k1 := hbil nc a
    have k2 := hbil a nc
    have k3 := hbil a a
    rw [← htd, ← hAd] at k1 k2
    rw [← hAd] at k3
    have := norm_add₃_le (a := nc ⬝ᵥ of Ω *ᵥ a) (b := a ⬝ᵥ of Ω *ᵥ nc) (c := a ⬝ᵥ of Ω *ᵥ a)
    nlinarith
  have h4 : ‖u ⬝ᵥ w‖ ≤ G * ((t + A) * Z) :=
    (norm_dotProduct_le _ _).trans (by rw [← hGd]; gcongr)
  have hP : c * t ^ 2 - G ^ 2 * δ * t ^ 2 - G ^ 2 * M * (2 * A * t + A ^ 2) ≤
      (u ⬝ᵥ of Ω *ᵥ u).im := by
    rw [hsplit, add_im, add_im]
    have := neg_abs_le (nc ⬝ᵥ of (Ω - Ω₀) *ᵥ nc).im
    have := neg_abs_le (nc ⬝ᵥ of Ω *ᵥ a + a ⬝ᵥ of Ω *ᵥ nc + a ⬝ᵥ of Ω *ᵥ a).im
    have := abs_im_le_norm (nc ⬝ᵥ of (Ω - Ω₀) *ᵥ nc)
    have := abs_im_le_norm (nc ⬝ᵥ of Ω *ᵥ a + a ⬝ᵥ of Ω *ᵥ nc + a ⬝ᵥ of Ω *ᵥ a)
    linarith
  have hQ : -(G * ((t + A) * Z)) ≤ (u ⬝ᵥ w).im := by
    have := neg_abs_le (u ⬝ᵥ w).im
    have := abs_im_le_norm (u ⬝ᵥ w)
    linarith
  have hre : (π * I * (u ⬝ᵥ of Ω *ᵥ u) + 2 * π * I * (u ⬝ᵥ w)).re =
      -(π * (u ⬝ᵥ of Ω *ᵥ u).im) - 2 * (π * (u ⬝ᵥ w).im) := by
    simp [add_re, mul_re, mul_im]
    ring
  have hterm : thetaTerm a b n (Ω, z) = exp (π * I * (u ⬝ᵥ of Ω *ᵥ u) + 2 * π * I * (u ⬝ᵥ w)) := by
    rw [hu, hnc, hw]; rfl
  rw [hterm, norm_exp, hre, ← Real.exp_add, ← hnc, ← htd]
  exact Real.exp_le_exp.2 (neg_mul_sub_le_sub Real.pi_pos hc hGδ hP hQ)

theorem Theta.seriesAnalytic_proof [UptoEnergy] : ThetaSeriesAnalytic := by
  intro g a b Ω z hΩ
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_thetaTerm_le a b z hΩ
  have hs := (summable_exp_neg_norm g).mul_left C
  have han : AnalyticOnNhd ℂ (fun y : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => ∑' n, thetaTerm a b n y)
      (ball (Ω, z) δ) := by
    refine osgood_lines isOpen_ball ?_ fun x hx v => ?_
    · exact continuousOn_tsum (fun n => (differentiable_thetaTerm a b n).continuous.continuousOn) hs
        fun n y hy => hC y hy n
    · have hl : Continuous fun t : ℂ => x + t • v := by fun_prop
      have hV : IsOpen {t : ℂ | x + t • v ∈ ball (Ω, z) δ} := isOpen_ball.preimage hl
      have h0 : (0 : ℂ) ∈ {t : ℂ | x + t • v ∈ ball (Ω, z) δ} := by simpa using hx
      have hd := differentiableOn_tsum_of_summable_norm hs
        (fun n => ((differentiable_thetaTerm a b n).comp
          (by fun_prop : Differentiable ℂ fun t : ℂ => x + t • v)).differentiableOn) hV
        (fun n t ht => hC _ ht n)
      exact hd.differentiableAt (hV.mem_nhds h0)
  exact han _ (mem_ball_self hδ)

end AbcNumberFields.Torelli
