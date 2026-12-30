import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.NoPole

open Complex Filter Topology MeasureTheory

namespace GeneralLinearForms.Proofs₂.VanishingOrderDerivativeBound
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker

theorem gi (c : ℂ) : Differentiable ℂ (fun s : ℂ => (Gamma (s + c))⁻¹) :=
  differentiable_one_div_Gamma.comp (differentiable_id.add_const c)

theorem differentiable_prod_inv_Gamma₂ (p : Multiset ℂ) (c : ℂ) : Differentiable ℂ (fun s : ℂ => (p.map fun z => (Gamma (s + c + z))⁻¹).prod) := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    have e : (fun s : ℂ => ((a ::ₘ p).map fun z => (Gamma (s + c + z))⁻¹).prod) =
        fun s : ℂ => (Gamma (s + (c + a)))⁻¹ * (p.map fun z => (Gamma (s + c + z))⁻¹).prod := by
      funext s; simp [add_assoc]
    rw [e]; exact (gi (c + a)).mul ih

theorem differentiable_gammaFactor₂ (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) : Differentiable ℂ (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (i, s)) := by
  have e : (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (i, s)) = fun s : ℂ => (p.map fun z => (Gamma (s + (((dd 𝕜 : ℂ) - 1) * i / 2 + (l : ℂ) / 2) + z))⁻¹).prod *
      if dd 𝕜 = 1 then 1 else (p'.map fun z => (Gamma (s + (-(((dd 𝕜 : ℂ) - 1) * i / 2) + (l : ℂ) / 2) + z))⁻¹).prod := by
    funext s
    simp only [ReciprocalGammaProduct, rA, rB]
    congr 1
    · congr 1; refine Multiset.map_congr rfl fun z _ => ?_; congr 2; ring
    · split_ifs
      · rfl
      · congr 1; refine Multiset.map_congr rfl fun z _ => ?_; congr 2; ring
  rw [e]
  refine (differentiable_prod_inv_Gamma₂ p _).mul ?_
  by_cases h : dd 𝕜 = 1
  · simp [h]
  · simp only [h, if_false]; exact differentiable_prod_inv_Gamma₂ p' _

theorem iteratedDeriv_eq_zero_of_norm_le_pow_succ {F : ℂ → ℂ} {s : ℂ} (hF : AnalyticAt ℂ F s) (m : ℕ) (C : ℝ) (hb : ∀ᶠ z in 𝓝 s, ‖F z‖ ≤ C * ‖z - s‖ ^ (m + 1)) : iteratedDeriv m F s = 0 := by
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt F s := by
    by_contra hlt
    push_neg at hlt
    have hnt : analyticOrderAt F s ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨h₁, ha, h0, he⟩ := hF.analyticOrderAt_ne_top.1 hnt
    set j := analyticOrderNatAt F s with hj
    have hjm : j < m + 1 := by
      have : (j : ℕ∞) = analyticOrderAt F s := Nat.cast_analyticOrderNatAt hnt
      rw [← this] at hlt
      exact_mod_cast hlt
    have hev : ∀ᶠ z in 𝓝[≠] s, ‖h₁ z‖ ≤ C * ‖z - s‖ ^ (m + 1 - j) := by
      filter_upwards [(he.and hb).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨h1, h2⟩ hz
      have hz' : 0 < ‖z - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      rw [h1, norm_smul, norm_pow] at h2
      have h3 : ‖z - s‖ ^ (m + 1) = ‖z - s‖ ^ j * ‖z - s‖ ^ (m + 1 - j) := by rw [← pow_add]; congr 1; omega
      rw [h3] at h2
      have h4 : ‖z - s‖ ^ j * ‖h₁ z‖ ≤ ‖z - s‖ ^ j * (C * ‖z - s‖ ^ (m + 1 - j)) := by linarith [h2]
      exact le_of_mul_le_mul_left h4 (by positivity)
    have t1 : Tendsto (fun z => ‖h₁ z‖) (𝓝[≠] s) (𝓝 ‖h₁ s‖) := (ha.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun z : ℂ => C * ‖z - s‖ ^ (m + 1 - j)) (𝓝[≠] s) (𝓝 (C * ‖s - s‖ ^ (m + 1 - j))) := by
      have : Continuous fun z : ℂ => C * ‖z - s‖ ^ (m + 1 - j) := by fun_prop
      exact (this.tendsto s).mono_left nhdsWithin_le_nhds
    have h5 := le_of_tendsto_of_tendsto t1 t2 hev
    rw [sub_self, norm_zero, zero_pow (by omega), mul_zero] at h5
    exact h0 (norm_le_zero_iff.1 h5)
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).1 hle m (by omega)

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → NoPoleOnRightHalfPlane := by
  intro chh 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' σ₀ H hH i s hs ⟨v, m, hV, hne⟩
  obtain ⟨_, hpos, _, h4, _⟩ := chh 𝕜
  have hn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re := fun x t => ((h4 x).2.2 t 1).2.2.2.2.1
  apply hne
  set a : ℝ := (σ₀ + s.re) / 2 with ha
  set b : ℝ := s.re + 1 with hb
  have ha1 : σ₀ < a := by rw [ha]; linarith
  have ha2 : a < s.re := by rw [ha]; linarith
  have hb2 : s.re < b := by rw [hb]; linarith
  set W : 𝕜ˣ → ℂ := fun t => TwistedWhittakerCoefficient R ℓ z v.val (a1 t) with hW
  let J : ℂ → 𝕜 → ℂ := fun w t => (if h : t = 0 then 0 else W (Units.mk0 t h) * ch (i, w) (Units.mk0 t h)) / md t
  have hJa : Integrable (J a) μ := (hH.eq i v a (by simpa using ha1)).1
  have hJb : Integrable (J b) μ := (hH.eq i v b (by simp; linarith)).1
  set C₀ : ℝ := ∫ t, (‖J a t‖ + ‖J b t‖) ∂μ with hC₀
  have hC₀0 : 0 ≤ C₀ := integral_nonneg fun t => by positivity
  have hMe : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖DiagonalMellinTransform μ R ℓ z v.val (i, w)‖ ≤ C₀ := by
    intro w h1 h2
    show ‖∫ t, J w t ∂μ‖ ≤ C₀
    refine norm_integral_le_of_norm_le (hJa.norm.add hJb.norm) (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t = 0
    · simp only [J, ht, dif_pos, zero_div, norm_zero]; simp
    · simp only [J, ht, dif_neg, not_false_eq_true, norm_div, norm_mul, hn]
      have hm : 0 < md t := hpos t ht
      have hval : (Units.mk0 t ht).val = t := rfl
      rw [hval]
      have hx : md t ^ w.re ≤ md t ^ a + md t ^ b := by
        rcases le_total 1 (md t) with h | h
        · have := Real.rpow_le_rpow_of_exponent_le h h2
          have h0 : 0 ≤ md t ^ a := (Real.rpow_pos_of_pos hm a).le
          linarith
        · have := Real.rpow_le_rpow_of_exponent_ge hm h h1
          have h0 : 0 ≤ md t ^ b := (Real.rpow_pos_of_pos hm b).le
          linarith
      have e1 : ((i, (a : ℂ)) : CharacterEntry).2.re = a := by simp
      have e2 : ((i, (b : ℂ)) : CharacterEntry).2.re = b := by simp
      have e3 : ((i, w) : CharacterEntry).2.re = w.re := rfl
      rw [e1, e2, e3, ← add_div, ← mul_add]
      gcongr
  have hG : AnalyticAt ℂ (fun s : ℂ => ReciprocalGammaProduct 𝕜 l p p' (i, s)) s := (differentiable_gammaFactor₂ 𝕜 l p p' i).analyticAt s
  obtain ⟨g₁, hg₁, hGe⟩ := (natCast_le_analyticOrderAt hG).1 ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).2 hV)
  refine iteratedDeriv_eq_zero_of_norm_le_pow_succ ((hH.en i v).analyticAt s) m (C₀ * (‖g₁ s‖ + 1)) ?_
  have hop : IsOpen {w : ℂ | a < w.re ∧ w.re < b} := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hgb : ∀ᶠ w in 𝓝 s, ‖g₁ w‖ < ‖g₁ s‖ + 1 := hg₁.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  filter_upwards [hop.mem_nhds ⟨ha2, hb2⟩, hGe, hgb] with w h1 h2 h3
  rw [(hH.eq i v w (by linarith [h1.1])).2, norm_mul, h2, norm_smul, norm_pow]
  calc ‖DiagonalMellinTransform μ R ℓ z v.val (i, w)‖ * (‖w - s‖ ^ (m + 1) * ‖g₁ w‖) ≤ C₀ * (‖w - s‖ ^ (m + 1) * (‖g₁ s‖ + 1)) := by
        gcongr
        exact hMe w h1.1.le h1.2.le
    _ = C₀ * (‖g₁ s‖ + 1) * ‖w - s‖ ^ (m + 1) := by ring

end GeneralLinearForms.Proofs₂.VanishingOrderDerivativeBound
