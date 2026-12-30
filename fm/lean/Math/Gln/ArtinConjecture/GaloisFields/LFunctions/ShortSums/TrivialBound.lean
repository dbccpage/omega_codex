import Gln.ArtinConjecture.GaloisFields.LFunctions.ShortSums.TrivialBoundAtMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Short
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.CutoffMomentBound ArtinGalois.HankelTransformContinuation

theorem cut_facts {A l : ℝ} (ha : 2 ≤ A) (hl : 3 ≤ l) :
    0 ≤ (2 * A + 3) * l + 1 + (l / 20 + 1) ∧ 0 ≤ l / 20 + 1 ∧
    (2 * A + 3) * l + 1 + (l / 20 + 1) ≤ (3 * A + 5) * l ∧ |(2 * A + 3) * l + 1| ≤ (3 * A + 5) * l ∧
    l / 20 + 1 ≤ A * l + 2 ∧ 0 ≤ -(l / 20) + (A * l + 2) ∧ 0 ≤ A * l + 2 ∧
    -(l / 20) + (A * l + 2) ≤ (3 * A + 5) * l ∧ |-(l / 20)| ≤ (3 * A + 5) * l := by
  have h : 2 * l ≤ A * l := mul_le_mul_of_nonneg_right ha (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith, by linarith, ?_⟩
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

theorem trivialSumBound_of_bias (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (h71 : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂) : ArtinGalois.A9.TrivialSumBound := by
  intro B c Y p _ hY _
  refine ⟨0, fun e₂ he₂ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, 0, fun W _ hW => ?_⟩⟩⟩⟩
  obtain ⟨C7, hC7⟩ := h71 c e₂ he₂
  obtain ⟨Cc, hCc0, hCc⟩ := coeff_bound hT c e₂ he₂ B (A₁ B) (2 * A₁ B)
  obtain ⟨⟨hM, -, hP, -, -, -, -⟩, h31, hcut, -, -, h61, -⟩ := hT
  obtain ⟨Cu, hCu⟩ := exists_twiceDiffBoundedCut_twoPointCutoff
  obtain ⟨Kk, hKk0, hKk⟩ := integral_norm_kk_line_le hcut
  obtain ⟨ha, -, -, -, -, -, hA⟩ := consts B
  set n₀ := p.natDegree with hn₀
  obtain ⟨h, hh'⟩ : ∃ h, h = hh B n₀ := ⟨_, rfl⟩
  have hcast : (h : ℝ) = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1) := by rw [hh']; unfold hh; push_cast; ring
  obtain ⟨Kd, hKd1, hKd⟩ := data_bound hW
  obtain ⟨⟨K₁, hK₁⟩, -, -⟩ := h61 B c W hW 1
  obtain ⟨⟨Kb, hKb⟩, hnsq, hDls⟩ := h61 B c W hW (2 + h * 2)
  obtain ⟨K₂, T₁, -, hT₁⟩ := hnsq 1 one_pos
  obtain ⟨K₃, T₂, hK₃0, hT₂⟩ := hDls 1 one_pos
  obtain ⟨K₄, T₃, -, hT₃⟩ := hC7 B W hW (2 + h * 2)
  obtain ⟨K₆, T₆, hK₆0, hT₆⟩ := hCc W hW (max Kd (2 * (2 * ((h : ℝ) + 1) * max K₁ 0)))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (h.factorial : ℝ) * (4 * h * Real.exp ((W.N : ℝ) / 10 + 4 * h) * max 1 K₃) ^ h :=
    ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max Cu 0 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = C₀ * (3 * aa B + 5) * 2 * Q * (Real.exp e₄ * Kk) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hC₀0 : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  refine ⟨Cc + A₁ B + (3 * aa B + 7) + h, max K₆ (J * K₆ + C₀ * Q),
    max (max (max T₁ T₂) (max T₃ T₆)) (Real.exp (max 3 (2 + 4 * (h : ℝ) ^ 2))),
    lt_of_lt_of_le hK₆0 (le_max_left _ _), fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨⟨t1, t2⟩, t3, t6⟩, t5⟩ := hTi
  have hTp : 0 < W.T i := by linarith [hW.T1 i]
  have hl := (Real.le_log_iff_exp_le hTp).2 t5
  simp only [max_le_iff] at hl
  have L := lg hW i ((Real.le_log_iff_exp_le hTp).1 hl.1)
  have hX : 0 < W.X i := zero_lt_one.trans L.X1
  have hTX : W.T i ≤ W.X i := le_self_pow₀ (by linarith [hW.T1 i]) (by unfold TowerWithFamilies.N; omega)
  have hlX : W.𝓛 i ≤ ArtinGalois.A9.lX W i := Real.log_le_log hTp hTX
  have h𝓛 : 1 ≤ W.𝓛 i := le_trans (by norm_num) hl.1
  have hι0 : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hι1 : W.ι i ≤ 1 := by unfold TowerWithFamilies.ι; rw [div_le_one (by linarith)]; exact h𝓛
  have hlog : ArtinGalois.A9.lX W i ≤ W.X i := Real.log_le_self hX.le
  have hYZ : W.X i ^ (A₁ B : ℝ) < (W.X i ^ (1 / 2 : ℝ)) ^ (2 * A₁ B + 1) := by
    rw [← Real.rpow_natCast (W.X i ^ (1 / 2 : ℝ)), ← Real.rpow_mul hX.le]
    exact Real.rpow_lt_rpow_of_exponent_lt L.X1 (by push_cast; linarith)
  have hXle : ∀ e : ℝ, e ≤ Cc + A₁ B + (3 * aa B + 7) + h →
      W.X i ^ e ≤ W.X i ^ (Cc + A₁ B + (3 * aa B + 7) + h : ℝ) := fun e he =>
    Real.rpow_le_rpow_of_exponent_le L.X1.le he
  have hA0 : (0 : ℝ) ≤ A₁ B := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  intro z
  refine ⟨fun x hx Φ hΦ => act_part hM hW L hx Φ z ?_, fun vdm ψ η j hadm ζ hζ => ?_⟩
  · refine (hT₆ i t6 z Φ hΦ W.φ ?_ hYZ _ fun μ hμ => (upTo_mem hM hW).1 hμ).trans ?_
    · exact fun q => (phi_le hM hW (zero_le_one.trans hKd1) (fun q => (hKd q).1) q).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · exact mul_le_mul (le_max_left _ _) (hXle _ (by linarith)) (by positivity)
        (hK₆0.le.trans (le_max_left _ _))
  subst hh'
  obtain ⟨-, hj1, hj2, h3⟩ := hadm
  have hj1' : ArtinGalois.A9.lX W i / 40 ≤ ((n₀ : ℝ) + 1) * j := hj1
  have hj2' : ((n₀ : ℝ) + 1) * j ≤ ArtinGalois.A9.lX W i / 20 := hj2
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hj0 : 0 ≤ (j : ℝ) := nonneg_of_mul_nonneg_right (le_trans (by linarith [L.lX]) hj1') (by linarith)
  have hη : ∀ a, TwiceDiffBoundedCut 1 (-(hh B n₀ : ℝ)) (hh B n₀) (η a) := fun a => twiceDiffBoundedCut_of_test (h3 a).2.2
  have hd : ∀ a, T1 W c i (off W.S (dt B (ψ a))) := fun a => Y_T1 hW hY (h3 a).1 (h3 a).2.1
  have hR1 : 1 ≤ max 1 K₃ * W.T i := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith [hW.T1 i])
  have E : Env W c i e₂ (2 + hh B n₀ * 2) (max 1 K₃ * W.T i) := {
    hM := hM
    h31 := h31
    hW := hW
    hι := hι0.le
    one_le := hR1
    bd := ⟨fun q => Kb * (nm q : ℝ) ^ (-c.ϑ), hKb i⟩
    hD := fun a a' h1 h2 z hz => (hT₂ i t2 a a' h1 h2 z hz).trans (by
      rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hTp.le)
    sym := fun z q => by
      have h1 := ((hP B c W hW.pl hW.a3).2 i).2.2.1 q z.2
      have h2 := ((hT₃ i t3).1 q).2
      simp only [ArtinGaloisProofs.CutoffMomentBound.lz, map_sub]
      rw [h1.1, h2]
      rfl }
  have hS := fun a ha => ((hT₁ i t1) a ha).1
  obtain ⟨a, b, rfl, hab, hb0, hwid, hlo, hhi⟩ : ∃ a b : ℝ, ζ = twoPointCutoff a b ∧ 0 ≤ a + b ∧ 0 ≤ b ∧
      a + b ≤ (3 * aa B + 5) * ArtinGalois.A9.lX W i ∧ |a| ≤ (3 * aa B + 5) * ArtinGalois.A9.lX W i ∧
      b ≤ (aa B : ℝ) * ArtinGalois.A9.lX W i + 2 := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := cut_facts ha L.lX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hζ
    rcases hζ with rfl | rfl
    · exact ⟨_, _, ηlo_eq, e1, e2, e3, e4, e5⟩
    · exact ⟨_, _, ηhi_eq, e6, e7, e8, e9, le_rfl⟩
  have hζ' := hCu a b hab
  have completionFactA : 0 ≤ Cu := hζ'.nonneg
  obtain rfl : C₀ = Cu := hC₀.trans (max_eq_left completionFactA)
  have hσ := sigma_le W
  have hTe : (W.T i ^ e₄) ^ W.ι i ≤ Real.exp e₄ := by
    rw [← Real.rpow_mul hTp.le, Real.rpow_def_of_pos hTp]
    refine le_of_eq (congrArg Real.exp ?_)
    show W.𝓛 i * (e₄ * W.ι i) = e₄
    unfold TowerWithFamilies.ι
    field_simp
  have hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧
      ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk * W.X i := by
    refine ⟨(hKk _ hι0 hι1).1, (hKk _ hι0 hι1).2.trans ?_⟩
    rw [show Kk / W.ι i = Kk * W.𝓛 i by unfold TowerWithFamilies.ι; field_simp]
    exact mul_le_mul_of_nonneg_left (hlX.trans hlog) hKk0
  have hlen : b + 2 * (hh B n₀ : ℝ) * (j + 2 * hh B n₀) ≤ (A₁ B : ℝ) * ArtinGalois.A9.lX W i := by
    have h1 : 2 * (hh B n₀ : ℝ) * j ≤ 4 * ((aa B : ℝ) + 1) * ArtinGalois.A9.lX W i := by
      rw [hcast]
      calc 2 * (40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1)) * j = 80 * ((aa B : ℝ) + 1) * (((n₀ : ℝ) + 1) * j) := by ring
        _ ≤ 80 * ((aa B : ℝ) + 1) * (ArtinGalois.A9.lX W i / 20) := mul_le_mul_of_nonneg_left hj2' (by positivity)
        _ = _ := by ring
    have h2 : 2 + 4 * (hh B n₀ : ℝ) ^ 2 ≤ ArtinGalois.A9.lX W i := hl.2.trans hlX
    rw [hA]
    linarith
  have hQd : ∀ u : ℂ, u.re = ArtinGalois.A9.σ W → _ := fun u hu =>
    integral_QG_mul_mono_properties (u := u) E le_rfl hS vdm ψ η j hη hd hj0 e₄ hTp hTe hk hζ' hb0 hu
  have hL : ∀ u : ℂ, u.re = ArtinGalois.A9.σ W → ∀ μ : B.P →₀ ℕ, W.X i ^ (A₁ B : ℝ) < len μ →
      ∫ t, ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (twoPointCutoff a b) u t *
        mono (ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) μ = 0 := fun u hu μ hμ => by
    refine (hQd u hu).2.1 μ (lt_of_le_of_lt ?_ hμ)
    rw [Real.rpow_def_of_pos hX, mul_comm (Real.log _)]
    exact Real.exp_le_exp.2 hlen
  obtain ⟨hGi, -, hGb⟩ := hQd (ArtinGalois.A9.σ W : ℂ) (Complex.ofReal_re _)
  have hZ : ZPartSizeBound W i (max 1 K₃ * W.T i) (hh B n₀) j ≤ Q * W.X i ^ (hh B n₀ : ℝ) := by
    rw [hQ, Real.rpow_natCast, mul_assoc, ← mul_pow]
    have he : W.ι i * ArtinGalois.A9.lX W i = W.N := by
      rw [show ArtinGalois.A9.lX W i = W.N * W.𝓛 i by simp [ArtinGalois.A9.lX, TowerWithFamilies.X, TowerWithFamilies.𝓛, Real.log_pow], TowerWithFamilies.ι]
      field_simp
    have hje : 2 * W.ι i * (j + 2 * hh B n₀) ≤ (W.N : ℝ) / 10 + 4 * hh B n₀ := by
      have hj3 : (j : ℝ) ≤ ArtinGalois.A9.lX W i / 20 := le_trans (le_mul_of_one_le_left hj0 (by linarith)) hj2'
      linarith [mul_le_mul_of_nonneg_left hj3 hι0.le, mul_le_mul_of_nonneg_right hι1 hh0]
    have h4 : (0 : ℝ) ≤ 4 * hh B n₀ := by linarith
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (mul_nonneg h4 (Real.exp_nonneg _))
      (zero_le_one.trans hR1)) ?_ _) (Nat.cast_nonneg _)
    rw [mul_assoc _ (max 1 K₃)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hje) h4)
      (mul_le_mul_of_nonneg_left hTX (zero_le_one.trans (le_max_left _ _))) (zero_le_one.trans hR1)
      (mul_nonneg h4 (Real.exp_nonneg _))
  have hex : ∀ x : ℝ, |x| ≤ (3 * aa B + 5) * ArtinGalois.A9.lX W i →
      Real.exp ((W.ι i - ArtinGalois.A9.σ W) * x) ≤ W.X i ^ ((3 * aa B + 5 : ℝ)) := fun x hx => by
    rw [Real.rpow_def_of_pos hX, mul_comm (Real.log _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hx
    rw [abs_le]; constructor <;> linarith
  have hZ0 : 0 ≤ ZPartSizeBound W i (max 1 K₃ * W.T i) (hh B n₀) j :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _))
      (zero_le_one.trans hR1)) _)
  have hI : (∫ t, ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ (twoPointCutoff a b) (ArtinGalois.A9.σ W : ℂ) t‖) ≤
      J * W.X i ^ ((3 * aa B + 7 : ℝ) + hh B n₀) := by
    refine hGb.trans ?_
    have e : W.X i ^ ((3 * aa B + 7 : ℝ) + hh B n₀) =
        W.X i * W.X i ^ (3 * aa B + 5 : ℝ) * W.X i ^ (hh B n₀ : ℝ) * W.X i := by
      conv_rhs => arg 2; rw [← Real.rpow_one (W.X i)]
      conv_rhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (W.X i)]
      rw [← Real.rpow_add hX, ← Real.rpow_add hX, ← Real.rpow_add hX]
      congr 1; ring
    rw [e, hJ]
    have hw : b - -a ≤ (3 * aa B + 5) * W.X i := by
      linarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 3 * aa B + 5)]
    have hb' : |b| ≤ (3 * aa B + 5) * ArtinGalois.A9.lX W i := by
      rw [abs_of_nonneg hb0]
      linarith [L.lX, mul_le_mul_of_nonneg_right ha (by linarith [L.lX] : (0 : ℝ) ≤ ArtinGalois.A9.lX W i)]
    have p1 : (0 : ℝ) ≤ W.X i ^ (3 * aa B + 5 : ℝ) := Real.rpow_nonneg hX.le _
    calc _ ≤ C₀ * ((3 * aa B + 5) * W.X i) * (W.X i ^ (3 * aa B + 5 : ℝ) + W.X i ^ (3 * aa B + 5 : ℝ)) *
          (Q * W.X i ^ (hh B n₀ : ℝ)) * (Real.exp e₄ * (Kk * W.X i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ?_ hZ hZ0 (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw completionFactA)
            (add_le_add (hex _ (by rwa [abs_neg])) (hex _ hb')) (by positivity) (by positivity)
      _ = _ := by ring
  have hth := fun t q => theta_le E (le_max_right K₁ 0)
    (fun d hd' q => (hK₁ i d hd' q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ψ hd (ArtinGalois.A9.σ W) t q
  have hser := hT₆ i t6 z _ (List.mem_cons_self ..)
    (fun q : B.P => ((2 * (2 * ((hh B n₀ : ℝ) + 1) * max K₁ 0) * nm q : ℝ) : ℂ)) (fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by linarith) (le_max_right _ _)))
        (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hYZ _
    fun μ hμ => (upTo_mem hM hW).1 hμ
  have hs0 : ‖twoPointCutoff a b 0 * ss W.S vdm (hh B n₀) ψ η j‖ ≤ C₀ * Q * W.X i ^ (hh B n₀ : ℝ) := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hζ'.bd 0).1 ((norm_ss_le_Zs E (by omega) hS vdm ψ η j hη hd).trans hZ) (norm_nonneg _) completionFactA
  obtain ⟨s, f, f1, f2, f3⟩ := q_part E L vdm ψ η j e₄ (twoPointCutoff a b) (fun t q => (hth t q).1) (fun t q => (hth t q).2)
    hGi hI (by positivity) hL z hser hs0
  refine ⟨s, f, f1, f2.trans ?_, f3⟩
  calc _ = (J * K₆) * W.X i ^ ((A₁ B : ℝ) + ((3 * aa B + 7 : ℝ) + hh B n₀) + Cc) +
        C₀ * Q * W.X i ^ (hh B n₀ : ℝ) := by
          rw [Real.rpow_add hX ((A₁ B : ℝ) + ((3 * aa B + 7 : ℝ) + hh B n₀)) Cc,
            Real.rpow_add hX (A₁ B : ℝ) ((3 * aa B + 7 : ℝ) + hh B n₀)]
          ring
    _ ≤ (J * K₆ + C₀ * Q) * W.X i ^ (Cc + A₁ B + (3 * aa B + 7) + hh B n₀ : ℝ) := by
      rw [add_mul (J * K₆)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hXle _ (le_of_eq (by ring))) (by positivity))
        (mul_le_mul_of_nonneg_left (hXle _ (by linarith)) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ArtinGaloisProofs.A6Short
