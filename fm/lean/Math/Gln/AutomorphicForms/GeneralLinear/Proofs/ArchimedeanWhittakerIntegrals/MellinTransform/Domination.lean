import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.Fubini

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformDomination
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.CharacterPolarCoordinates GeneralLinearForms.Proofs₂.MellinTransformFubini

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma integrable_of_norm_le_modulus_bounds (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
    (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν) (f : 𝕜ˣ → ℂ) (hc : Continuous f) (C1 C2 : ℝ)
    (h1 : ∀ t : 𝕜ˣ, md t.val ≤ 1 → ‖f t‖ ≤ C1 * md t.val) (h2 : ∀ t : 𝕜ˣ, 1 ≤ md t.val → ‖f t‖ ≤ C2 * md t.val ^ (-1 : ℝ)) : Integrable f ν := by
  have hI : Integrable (fun t : 𝕜ˣ => (fun r : ℝ => ((Hh r * r : ℝ) : ℂ)) (md t.val)) ν := by
    rw [← (hk _).1]; unfold IUc
    rw [integrand (fun r : ℝ => ((Hh r * r : ℝ) : ℂ))]
    refine integrable_comp_modulus_of_integrableOn_Ioi μ (fun r : ℝ => ((Hh r * r : ℝ) : ℂ) / r) ?_
    refine IntegrableOn.congr_fun (f := fun r => ((Hh r : ℝ) : ℂ)) (integrableOn_Hh_Ioi.ofReal (𝕜 := ℂ)) (fun r hr => ?_) measurableSet_Ioi
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    push_cast
    field_simp
  refine (hI.const_mul ((|C1| + |C2| : ℝ) : ℂ)).mono hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hp : 0 < md t.val := md_pos t
  have hH : 0 ≤ Hh (md t.val) := by
    unfold Hh; split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg hp.le _
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), abs_of_nonneg (mul_nonneg hH hp.le)]
  by_cases hm : md t.val ≤ 1
  · have : Hh (md t.val) = 1 := by simp [Hh, hm]
    rw [this, one_mul]
    calc ‖f t‖ ≤ C1 * md t.val := h1 t hm
      _ ≤ (|C1| + |C2|) * md t.val := by
        refine mul_le_mul_of_nonneg_right ?_ hp.le
        linarith [le_abs_self C1, abs_nonneg C2]
  · have : Hh (md t.val) * md t.val = md t.val ^ (-1 : ℝ) := by
      simp only [Hh, hm, if_false]
      rw [← Real.rpow_add_one hp.ne']; norm_num
    rw [this]
    calc ‖f t‖ ≤ C2 * md t.val ^ (-1 : ℝ) := h2 t (not_le.1 hm).le
      _ ≤ (|C1| + |C2|) * md t.val ^ (-1 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
        linarith [le_abs_self C2, abs_nonneg C1]

lemma r1 (y : ℝ) (hy : 0 < y) (h1 : y ≤ 1) (M : ℕ) (σ : ℝ) (hσ : (M : ℝ) + 1 ≤ σ) : (y + y⁻¹) ^ M * y ^ σ ≤ 2 ^ M * y := by
  have a : y + y⁻¹ ≤ 2 * y⁻¹ := by have := (one_le_inv₀ hy).2 h1; linarith
  have b : y ^ σ ≤ y ^ M * y := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_one hy.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hy h1 hσ
  calc (y + y⁻¹) ^ M * y ^ σ ≤ (2 * y⁻¹) ^ M * (y ^ M * y) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) a M) b (Real.rpow_nonneg hy.le _) (by positivity)
    _ = 2 ^ M * y := by rw [mul_pow, inv_pow]; field_simp

lemma aI (μ : Measure 𝕜) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ)
    (hk : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν) (A : 𝕜ˣ → ℂ) (hA : IsRapidDecayAtInfinity A) :
    ∃ M : ℕ, ∀ σ : ℝ, (M : ℝ) + 1 ≤ σ → Integrable (fun t : 𝕜ˣ => A t * ((md t.val ^ σ : ℝ) : ℂ)) ν := by
  obtain ⟨hc, ⟨M, C, hM⟩, hd⟩ := hA
  refine ⟨M, fun σ hσ => ?_⟩
  obtain ⟨C', hC'⟩ := hd (σ + 1)
  have nn : ∀ t : 𝕜ˣ, ‖A t * ((md t.val ^ σ : ℝ) : ℂ)‖ = ‖A t‖ * md t.val ^ σ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (md_pos _) σ)]
  refine integrable_of_norm_le_modulus_bounds μ ν hk _ (hc.mul (continuous_ofReal.comp (continuous_modulus_units_rpow σ))) (|C| * 2 ^ M) C' (fun t ht => ?_) (fun t ht => ?_)
  · rw [nn]
    have p := md_pos t
    calc ‖A t‖ * md t.val ^ σ ≤ (|C| * (md t.val + (md t.val)⁻¹) ^ M) * md t.val ^ σ :=
          mul_le_mul_of_nonneg_right ((hM t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (Real.rpow_nonneg p.le _)
      _ = |C| * ((md t.val + (md t.val)⁻¹) ^ M * md t.val ^ σ) := by ring
      _ ≤ |C| * (2 ^ M * md t.val) := mul_le_mul_of_nonneg_left (r1 _ p ht M σ hσ) (abs_nonneg C)
      _ = _ := by ring
  · rw [nn]
    have p := md_pos t
    calc ‖A t‖ * md t.val ^ σ ≤ (C' * md t.val ^ (-(σ + 1))) * md t.val ^ σ :=
          mul_le_mul_of_nonneg_right (hC' t ht) (Real.rpow_nonneg p.le _)
      _ = C' * md t.val ^ (-1 : ℝ) := by rw [mul_assoc, ← Real.rpow_add p]; congr 2; ring

lemma modulus_inv_rpow₂ [BorelSpace 𝕜ˣ] (a : 𝕜ˣ) (s : ℝ) : md a⁻¹.val ^ s = md a.val ^ (-s) := by
  have : md a⁻¹.val = (md a.val)⁻¹ := by simp [md]
  rw [this, Real.inv_rpow (md_pos a).le, Real.rpow_neg (md_pos a).le]

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → ConvolutionMellinTransform := by
  intro hch hhu 𝕜 _ _ _ μ hμ A k hA hk
  have := hμ
  obtain ⟨hB, ν, hν, H⟩ := hhu 𝕜 μ hμ
  have := hB
  have := hν
  obtain ⟨-, -, -, hx, -⟩ := hch 𝕜
  obtain ⟨M, hI⟩ := aI μ ν H A hA
  have Mc := fun (σ : ℝ) (hσ : (M : ℝ) + 1 ≤ σ) => MellinTransformFubini.main hch hhu 𝕜 μ hμ 𝕜ˣ ν (fun t => t) A k measurable_id hk σ (hI σ hσ)
  have ec : ∀ a : 𝕜ˣ, UnitsIntegral μ (fun t => A t * k (a * t)) = ∫ t, A t * k (a * t) ∂ν := fun a => (H _).2
  refine ⟨fun a => ?_, ⟨?_, ?_, ?_⟩, (M : ℝ) + 1, fun x hx' => ⟨?_, ?_, ?_⟩⟩
  · rw [(H _).1]
    obtain ⟨C, hC⟩ := hk.2 ((M : ℝ) + 1)
    exact ((hI _ le_rfl).norm.const_mul (C * md a.val ^ ((M : ℝ) + 1))).mono'
      (f_meas (l := fun t => t) measurable_id hk.1 hA.1.aestronglyMeasurable a) (ae_of_all _ (bd (u := A) (l := fun t => t) hC a))
  · simp only [ec]
    exact (Mc _ le_rfl).1.comp continuous_inv
  · obtain ⟨C, hC⟩ := (Mc _ le_rfl).2.1
    refine ⟨M + 1, |C|, fun a => ?_⟩
    beta_reduce
    rw [ec]
    have p := md_pos a
    have e : md a⁻¹.val ^ ((M : ℝ) + 1) = ((md a.val)⁻¹) ^ (M + 1) := by
      rw [modulus_inv_rpow₂, Real.rpow_neg p.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl
    calc _ ≤ C * md a⁻¹.val ^ ((M : ℝ) + 1) := hC a⁻¹
      _ ≤ |C| * ((md a.val)⁻¹) ^ (M + 1) := by rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (abs_nonneg C)
  · intro σ
    obtain ⟨C, hC⟩ := (Mc (max σ ((M : ℝ) + 1)) (le_max_right _ _)).2.1
    refine ⟨|C|, fun a ha => ?_⟩
    beta_reduce
    rw [ec]
    have p := md_pos a
    calc _ ≤ C * md a⁻¹.val ^ (max σ ((M : ℝ) + 1)) := hC a⁻¹
      _ ≤ |C| * md a.val ^ (-(max σ ((M : ℝ) + 1))) := by rw [modulus_inv_rpow₂]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg p.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg (le_max_left _ _))) (abs_nonneg C)
  · rw [(H _).1]
    refine (hI x.2.re hx'.le).mono (hA.1.mul (hx x).1).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul, norm_mul, ((hx x).2.2 t t).2.2.2.2.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (md_pos _) _)]
  · simp only [ec]
    exact ((Mc x.2.re hx'.le).2.2 x rfl).1
  · simp only [ec]
    rw [(H (fun t => A t * ch x t)).2]
    exact ((Mc x.2.re hx'.le).2.2 x rfl).2

end GeneralLinearForms.Proofs₂.MellinTransformDomination
