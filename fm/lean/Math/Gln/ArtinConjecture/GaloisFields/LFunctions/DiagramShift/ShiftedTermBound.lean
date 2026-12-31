import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.IntegrandBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma finsum_bd {κ' : Type*} {m : ℕ} {P : (Fin m → κ') → Prop} (f : (Fin m → κ') → ℂ) (q : κ' → Prop) (g : κ' → ℝ) {b S : ℝ}
    (hb : 0 ≤ b) (hS : 0 ≤ S) (hg : ∀ k, q k → 0 ≤ g k) (hP : ∀ k, P k → ∀ a, q (k a))
    (hsum : ∀ U : Finset κ', (∀ k ∈ U, q k) → ∑ k ∈ U, g k ≤ S) (hf : ∀ k, P k → ‖f k‖ ≤ b * ∏ a, g (k a)) :
    ‖∑ᶠ (k : Fin m → κ') (_ : P k), f k‖ ≤ b * S ^ m := by
  simp only [finsum_eq_if]
  by_cases hfin : (Function.support fun k => if P k then f k else 0).Finite
  · rw [finsum_eq_sum _ hfin]
    refine (norm_sum_le _ _).trans ?_
    have hmem : ∀ k ∈ hfin.toFinset, P k := fun k hk => by
      by_contra h; simp [h] at hk
    set U := hfin.toFinset.biUnion fun k => Finset.univ.image k
    have hU : ∀ k ∈ U, q k := by
      intro k hk
      simp only [U, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨k', hk', a, rfl⟩ := hk
      exact hP k' (hmem k' hk') a
    calc ∑ k ∈ hfin.toFinset, ‖if P k then f k else 0‖ ≤ ∑ k ∈ hfin.toFinset, b * ∏ a, g (k a) :=
          Finset.sum_le_sum fun k hk => by rw [if_pos (hmem k hk)]; exact hf k (hmem k hk)
      _ ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin m => U), b * ∏ a, g (k a) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.2 fun a =>
            Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩⟩) fun k hk _ => ?_
          exact mul_nonneg hb (Finset.prod_nonneg fun a _ => hg _ (hU _ (Fintype.mem_piFinset.1 hk a)))
      _ = b * (∑ k ∈ U, g k) ^ m := by
          rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun _ : Fin m => U) (fun _ k => g k)]; simp
      _ ≤ _ := by
          gcongr
          · exact Finset.sum_nonneg fun k hk => hg k (hU k hk)
          · exact hsum U hU
  · rw [finsum_of_infinite_support hfin, norm_zero]; positivity

lemma rng_fin (κ : Kind B) : volume (rng W c i κ) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (t := Set.Icc (-(3 * W.H c i)) (3 * W.H c i)) ?_) measure_Icc_lt_top
  rcases κ with π | ⟨π, π', z⟩
  · intro t ht; exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht; exact abs_le.1 ht.1

lemma sum_le_im {M : Set B.Form} {S : ℝ} (hS : 0 ≤ S) (hρ : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ)
    (him : A6.im W c i M 1 ≤ ENNReal.ofReal S) (U : Finset (Kind B)) (hU : ∀ k ∈ U, IsAdmissibleKind W c i M k) :
    ∑ k ∈ U, volume.real (rng W c i k) * (rho W k)⁻¹ ≤ S := by
  rw [← ENNReal.ofReal_le_ofReal_iff hS]
  refine le_trans ?_ him
  rw [ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg measureReal_nonneg (inv_nonneg.2 (hρ k (hU k hk)).le)]
  rw [← Finset.sum_subtype_of_mem (p := IsAdmissibleKind W c i M) _ hU]
  refine le_trans ?_ (ENNReal.sum_le_tsum (U.subtype (IsAdmissibleKind W c i M)))
  refine Finset.sum_le_sum fun k _ => le_of_eq ?_
  simp only [Pi.one_apply, one_div]
  rw [setLIntegral_const, ENNReal.ofReal_mul measureReal_nonneg, mul_comm, measureReal_def, ENNReal.ofReal_toReal (rng_fin _).ne]

lemma tail_int : Integrable fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ)) := by
  simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)

lemma theta_int {S : Type} [Fintype S] (F : S → ℝ → ℂ) (G : (S → ℝ) → ℂ) {a b : ℝ} (ha : 0 ≤ a)
    (hF : ∀ l t, ‖F l t‖ ≤ a * (1 + |t|) ^ (-(2 : ℝ))) (hG : ∀ θ, ‖G θ‖ ≤ b) :
    ‖∫ θ : S → ℝ, (∏ l, F l (θ l)) * G θ‖ ≤ (a * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))) ^ Fintype.card S * b := by
  have hint : Integrable (fun θ : S → ℝ => (∏ l, a * (1 + |θ l|) ^ (-(2 : ℝ))) * b) :=
    (Integrable.fintype_prod fun _ : S => tail_int.const_mul a).mul_const b
  refine (norm_integral_le_of_norm_le hint (ae_of_all _ fun θ => ?_)).trans_eq ?_
  · rw [norm_mul, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => hF l _) (hG θ) (norm_nonneg _)
      (Finset.prod_nonneg fun l _ => by positivity)
  · rw [integral_mul_const, integral_fintype_prod_volume_eq_pow (fun t : ℝ => a * (1 + |t|) ^ (-(2 : ℝ))), integral_const_mul]

lemma exists_norm_kc_le₂ (hk : MeanValueIntermediateSteps.KernelTransformProperties) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ t : ℝ,
    ‖MeanValueIntermediateSteps.kc ((x : ℂ) + t * I)‖ ≤ K / x * (1 + |t|) ^ (-(2 : ℝ)) := by
  obtain ⟨-, -, -, hd⟩ := hk
  obtain ⟨K, hK⟩ := hd 2 1
  refine ⟨max K 0, le_max_right _ _, fun x hx hx1 t => ?_⟩
  set al : ℂ := (x : ℂ) + t * I with hal
  have hre : al.re = x := by simp [hal]
  have hn : x ≤ ‖al‖ := by
    have := Complex.abs_re_le_norm al; rwa [hre, abs_of_pos hx] at this
  have ht : |t| ≤ ‖al‖ := by
    have := Complex.abs_im_le_norm al; rwa [show al.im = t by simp [hal]] at this
  unfold MeanValueIntermediateSteps.kc
  rw [norm_div, norm_neg, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hx hn
  refine (hK al (by rw [hre, abs_of_pos hx]; exact hx1)).trans ?_
  push_cast
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
    (by positivity) (le_max_right _ _)

end ArtinGaloisProofs.IdlePieceBound

namespace ArtinGalois.MeanValueTheory
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

theorem shiftedTermBound_holds : ArtinGalois.MeanValueTheory.InactivePieceThirdReduction := by
  intro hT7 hkc hL61 hL63 c
  obtain ⟨C', e₀, htint⟩ := norm_tint_shifted_le₂ hT7 hL61 hL63 c
  obtain ⟨C₂, h2⟩ := hL61 c
  refine ⟨max e₀ 0, fun e₁ he₁ => ⟨0, fun e₂ _ => ?_⟩⟩
  obtain ⟨N₁, hN₁⟩ := htint e₁ (le_of_max_le_left he₁) (le_of_max_le_right he₁)
  set Ctot := ShiftIntegrandExponent c |e₁ * C'| + c.R * |C₂| + c.R * (3 * c.y * |e₂|)
  refine ⟨max N₁ ⌈2 * Ctot / c.y⌉₊, fun B W hWN h nB => ?_⟩
  obtain ⟨Kt, T₁, hKt, htb⟩ := hN₁ B W (le_of_max_le_left hWN) h nB
  obtain ⟨⟨Ki, T₂, hKi, hline⟩, -⟩ := h2 B W h
  obtain ⟨Kk, hKk, hker⟩ := exists_norm_kc_le₂ hkc
  set J := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  have hJ : 0 ≤ J := integral_nonneg fun t => by positivity
  have hy := y_pos (c := c); have hty := y_eq (c := c); have hth := theta_le (c := c)
  have hNy : Ctot ≤ (W.N : ℝ) * (c.y / 2) := by
    have : 2 * Ctot / c.y ≤ W.N := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hWN)
    rw [div_le_iff₀ hy] at this; linarith
  refine ⟨(max 1 (Kk / (3 * c.y) * J)) ^ c.R * (Kt * (max 1 Ki) ^ c.R) + 1, max T₁ T₂, by positivity,
    fun i hT M hM a₀ n r med lg hlegs m hm d a hv hinactive => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨hρ', him⟩ := hline i hT.2 M hM
  have hT1 : 1 ≤ W.T i := by linarith [h.T1 i]
  have hT0 : 0 < W.T i := by linarith
  have hρ : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hk =>
    pos_of_mul_pos_right (lt_of_lt_of_le (Real.rpow_pos_of_pos hT0 _) (hρ' κ hk)) hKi.le
  set S := max 1 Ki * W.T i ^ |C₂|
  have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hT1 (abs_nonneg _))
  have him' : A6.im W c i M 1 ≤ ENNReal.ofReal S := him.trans (ENNReal.ofReal_le_ofReal
    (up hT1 hKi.le (le_max_right _ _) (le_abs_self _) le_rfl))
  set Bt := Kt * W.T i ^ ShiftIntegrandExponent c |e₁ * C'| * W.X i ^ (-c.y / 2)
  have hX := X_one (i := i) h
  have hBt : 0 ≤ Bt := by positivity
  unfold MeanValueIntermediateSteps.termAt
  rw [norm_mul]
  have hpre : ‖((2 * (Real.pi : ℂ)) ^ (m + d.s.card))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]
  refine (mul_le_of_le_one_left (norm_nonneg _) hpre).trans ?_
  refine (theta_int (S := d.s) (fun _ t => ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((3 * c.y : ℝ) : ℂ) + t * I) * MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + t * I))
    _ (a := W.T i ^ (3 * c.y * |e₂|) * (Kk / (3 * c.y))) (b := Bt * S ^ c.R) (by positivity) (fun _ t => ?_) fun θ => ?_).trans ?_
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul ?_ (hker (3 * c.y) (by linarith) (by linarith) t) (norm_nonneg _) (by positivity)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    simp
    nlinarith [le_abs_self e₂]
  · refine (finsum_bd _ (IsAdmissibleKind W c i M) (fun k => volume.real (rng W c i k) * (rho W k)⁻¹) hBt (by linarith)
      (fun k hk => mul_nonneg measureReal_nonneg (inv_nonneg.2 (hρ k hk).le)) (fun k hk => hk.1)
      (sum_le_im (by linarith) hρ him') fun κ hκ => ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 hm) hBt)
    have hfin : volume (Set.univ.pi fun b => rng W c i (κ b)) < ⊤ := by
      rw [volume_pi_pi]; exact ENNReal.prod_lt_top fun b _ => rng_fin _
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := Bt * ∏ b, (rho W (κ b))⁻¹) fun t ht => ?_).trans_eq ?_
    · refine htb i hT.1 M hM a₀ n r med lg hlegs m hm d a hv hinactive κ t _ hκ.1 (fun b => hρ _ (hκ.1 b))
        (fun b => ht b (Set.mem_univ b)) (fun b hb => ?_) (fun b l hb => ?_)
      · simp [hb]
      · simp [hb, hv.1 b l hb]
    · rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod, Finset.prod_mul_distrib]
      simp only [measureReal_def]; ring
  · have hcard : Fintype.card d.s ≤ c.R := by
      rw [Fintype.card_coe]
      have := (Finset.card_le_univ d.s); simp at this
      have := hlegs.1; simp [Consts.R]; omega
    set Q := max 1 (Kk / (3 * c.y) * J)
    set P := W.T i ^ (3 * c.y * |e₂|)
    have hP : 1 ≤ P := Real.one_le_rpow hT1 (by positivity)
    have h1 : (P * (Kk / (3 * c.y)) * J) ^ Fintype.card d.s ≤ (P * Q) ^ c.R := by
      rw [mul_assoc P]
      refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by linarith)) _) ?_
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hP (le_max_left _ _)) hcard
    calc _ ≤ (P * Q) ^ c.R * (Bt * S ^ c.R) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Q ^ c.R * (Kt * (max 1 Ki) ^ c.R) * W.T i ^ (Ctot + (W.N : ℝ) * (-c.y / 2)) := by
        have e : ∀ u : ℝ, W.T i ^ ((c.R : ℝ) * u) = (W.T i ^ u) ^ c.R := fun u => by
          rw [mul_comm, Real.rpow_mul hT0.le, Real.rpow_natCast]
        simp only [Bt, S, P, Ctot, X_rpow h, mul_pow, Real.rpow_add hT0, e]
        ring
      _ ≤ _ := by
        refine (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith))).trans ?_
        linarith

end ArtinGalois.MeanValueTheory
