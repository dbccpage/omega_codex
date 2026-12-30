import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.Finiteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_sim → St_ht → AllBlockMatrixIdentities → St_rel → ZetaIntegralModerateGrowth → ConstantTermModerateGrowth → ConstantTermTransitivity → St_pol → St_eig → St_up := by
  intro hB hS hH hbl _ hzmg hct hctc polarization_condition heig
  intro k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hLc hGl i l S' a s₀ m h 𝒜 hi hF hQ hne hlow
  obtain ⟨Φ₀, hΦ₀, hct0⟩ := hne
  obtain ⟨u, hu, ϖ, hϖ, hw⟩ := place hB hS S' i hi
  have hD : (blockScalarDiagonal i (zu u ϖ) : G k (i + l)) = finitePlaceEmbedding u (blockScalarDiagonal i ϖ) := dia_zu_eq_jFin_dia u ϖ i (i + l)
  have hmg : ∀ Φ ∈ 𝒜, ∃ r, HasModerateGrowthOfOrder r Φ := hF.mg
  have hb := hbl (Ad k) i l
  obtain ⟨P, hP0, hPann⟩ := polarization_condition k u i l ϖ (a u) hϖ
  let A : Set (G k (i + l) → ℂ) := {x | ∃ Φ ∈ 𝒜, x = ct i Φ}
  have hAann : ∀ x ∈ A, Polynomial.aeval (lT (blockScalarDiagonal i (zu u ϖ) : G k (i + l))) P x = 0 := by
    rintro x ⟨Φ, hΦ, rfl⟩
    obtain ⟨r, hr⟩ := hmg Φ hΦ
    have hc := hct k i l r Φ hr (hQ Φ hΦ)
    funext g
    rw [aeval_apply, Pi.zero_apply, ← Polynomial.sum_over_range P (f := fun j c => c * ct i Φ (_ ^ j * g))
      (fun _ => zero_mul _), hD]
    exact hPann (ct i Φ) hc.2.1.1 (hc.2.2.1 u (a u) (hF.sat Φ hΦ u hu)) g
  obtain ⟨Q, c, ⟨x0, hx0A, hx0⟩, hQc⟩ := heig (G k (i + l) → ℂ) (lT (blockScalarDiagonal i (zu u ϖ) : G k (i + l))) A P hP0
    ⟨ct i Φ₀, ⟨Φ₀, hΦ₀, rfl⟩, hct0⟩ hAann
  let D : G k (i + l) := blockScalarDiagonal i (zu u ϖ)
  let L := PolynomialConstantTermMap hct 𝒜 hmg hQ (lT D) Q
  have hcard : ∀ v ∉ S', (a v).card = i + l := fun v hv => (hF.sat Φ₀ hΦ₀ v hv).1
  have hZ : ∀ r, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ Ψ ∈ Ts (i + l), ∀ Φ, HasModerateGrowthOfOrder r Φ → HasModerateGrowthOfOrder r (LocalGodementJacquetZeta μ (emb ι) Ψ Φ s) ∧
      ct i (LocalGodementJacquetZeta μ (emb ι) Ψ Φ s) = LocalGodementJacquetZeta μ (emb ι) Ψ (ct i Φ) s ∧
      ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder r Φ' → LocalGodementJacquetZeta μ (emb ι) Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ (emb ι) Ψ Φ s + LocalGodementJacquetZeta μ (emb ι) Ψ Φ' s := fun r => by
    obtain ⟨-, σ, hσ⟩ := hzmg k K μ Kp Ts ι π S hLc hGl (i + l) (i + l) r (emb ι) (hGl.hm (i + l))
    exact ⟨σ, fun s hs Ψ hΨ Φ hΦ => ⟨(hσ s hs Ψ hΨ Φ hΦ).1, (hσ s hs Ψ hΨ Φ hΦ).2.1 i, (hσ s hs Ψ hΨ Φ hΦ).2.2⟩⟩
  refine ⟨LinearMap.range L, zu u ϖ, c, -lnd (blockScalarDiagonal i (zu u ϖ) : G k i), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hw, (neg_neg _).symm, ?_⟩
  · intro hbot
    obtain ⟨Φ1, hΦ1, rfl⟩ := hx0A
    apply hx0
    have : L ⟨Φ1, hΦ1⟩ ∈ LinearMap.range L := ⟨_, rfl⟩
    rw [hbot] at this; exact (Submodule.mem_bot ℂ).1 this
  · rintro _ ⟨Φ, rfl⟩
    obtain ⟨r, hr⟩ := hmg Φ.1 Φ.2
    exact ⟨r, aeval_mem (lT D) (mgS r) (fun x hx => MG_left_translate (hH k _) D hx) Q (hct k i l r Φ.1 hr (hQ _ Φ.2)).1⟩
  · rintro _ ⟨Φ, rfl⟩
    obtain ⟨r, hr⟩ := hmg Φ.1 Φ.2
    exact aeval_mem (lT D) (satakeParameterSubmodule hB.cos S' a hcard) (fun x hx v hv => sat_lT_of_sat D (hx v hv)) Q
      (fun v hv => (hct k i l r Φ.1 hr (hQ _ Φ.2)).2.2.1 v (a v) (hF.sat Φ.1 Φ.2 v hv))
  · rintro _ ⟨Φ, rfl⟩ κ hκ
    refine ⟨⟨_, hF.kk Φ.1 Φ.2 κ hκ⟩, ?_⟩
    funext g; exact (aeval_lT_ct_mul_right D Q Φ.1 κ g).symm
  · rintro _ ⟨Φ, rfl⟩
    exact fin_L hct 𝒜 hmg hQ D Q (Kp (i + l)) (⇑(emb ι))
      (fun κ hκ Φ hΦ => hF.kk Φ hΦ _ ((hGl.kk (i + l)).1 κ hκ)) Φ (hF.fin Φ.1 Φ.2)
  · rintro _ ⟨Φ, rfl⟩
    exact rel_L μ Ts (hH k _) hct (emb ι) 𝒜 hmg hQ D Q (LinearMap.range L) (fun Φ => ⟨Φ, rfl⟩) hZ Φ (hF.rel Φ.1 Φ.2)
  · rintro _ ⟨Φ, rfl⟩
    obtain ⟨r, hr⟩ := hmg Φ.1 Φ.2
    have hpp := aeval_mem (lT D) ppS (fun x hx => lT_dia_mem_ppS hb (zu u ϖ) hx) Q (ct_mem_ppS hct hr (hQ _ Φ.2))
    have hcu := aeval_mem (lT D) (cuS hB.avg) (fun x hx => lT_dia_mem_cuS hB.avg hb (zu u ϖ) hx) Q
      (ct_mem_cuS_of_lower_eq_zero hB.avg hct hctc hb hr (hQ _ Φ.2) fun i' h1 h2 => hlow i' h1 h2 Φ.1 Φ.2)
    have he := hQc (ct i Φ.1) ⟨Φ.1, Φ.2, rfl⟩
    exact ⟨⟨hpp.1, hpp.2, fun g => congrFun he g⟩, hcu.2⟩

end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
