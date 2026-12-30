import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Lemmas

open Filter Complex Matrix MeasureTheory
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseCase
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : ArchimedeanParameters.St_fam → CutoffKernelAtOnePlace → St_bI → ArchimedeanParameters.St_nz → AuxiliaryWhittakerModerateGrowth → LocalMeanNonvanishing → ArchimedeanParameters.FarLeftKernelIntegralIdentity → KernelIntegralInStrip → ArchimedeanWhittaker.St_wf → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules →
    St_bas := by
  intro hfam hker hbI hnz hbV hbN hbF hbE hwf heb hch 𝕜 _ _ _ μ hμ hAr n r hr ν hν β X W s₁ p hβ hX hW hGG hg hER hp
  obtain ⟨g₀, hg₀⟩ := hg
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hrN : r ≤ N := by omega
  obtain ⟨f, hf, hf1⟩ := hnz 𝕜 μ hμ r (-1) X (by simp) hX
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := (hwf 𝕜 μ r (-1) hμ (by simp) X).1 f hf
  obtain ⟨σ, E, hF⟩ := hfam 𝕜 μ hμ (N + 1) r hr ν hν β X W hβ hX hW hGG f hf
  obtain ⟨W', hWd⟩ : ∃ W', W' = Wf μ (-1) X f := ⟨_, rfl⟩
  rw [← hWd] at hf1 hW' hF
  refine ⟨f, hf, ?_⟩
  rw [← hWd]
  by_contra hno
  have hz : ∀ y, E y 1 s₁ = 0 := by
    intro y
    by_contra hy
    apply hno
    have ho : analyticOrderAt (E y 1) s₁ = 0 :=
      ((hF.bs y 1).1.analyticAt s₁).analyticOrderAt_eq_zero.2 hy
    refine ⟨y, σ, GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X), E y 1, (heb 𝕜 _).1, (hF.bs y 1).1, fun s hs => ?_, ?_, ?_⟩
    · have := hF.eqR y 1 s hs
      simpa only [mul_one] using this
    · rw [ho]; simp
    · rw [ho, zero_add]; exact hp
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = (wl (N + 1) * pw 𝕜 N r)⁻¹ * g₀ := ⟨_, rfl⟩
  have hV1 : TransposeInverseTranslate r W y₀ 1 ≠ 0 := by
    have : wl (N + 1) * transposeInverse₃ 1 * pw 𝕜 N r * y₀ = g₀ := by rw [transpose_inv_one_eq_one, hy₀]; group
    unfold TransposeInverseTranslate; rw [this]; exact hg₀
  obtain ⟨vC, vT, ⟨Cv, qv, hVg⟩, -, -, -⟩ := hbV 𝕜 N r hrN W y₀ hW
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = min (-σ) s₁.re - 4 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = max (-σ) s₁.re + 2 := ⟨_, rfl⟩
  have m1 := min_le_left (-σ) s₁.re
  have m2 := min_le_right (-σ) s₁.re
  have m3 := le_max_left (-σ) s₁.re
  have m4 := le_max_right (-σ) s₁.re
  obtain ⟨Cg, Mg, hgrow⟩ := hF.grow a' b' 1
  have hm : ∀ s : ℂ, ∃ M : ℕ, s.re < -σ →
      ∃ G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜) → ℝ,
      Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1))) ∧
      ∀ y z (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy 1 z → ∀ p, IsUnitaryGL p.1.1 →
        ‖inI (dualZetaInnerIntegrand (fun g => W (g * y)) (fun g => W' (g * z)) s p.2) p.1.1 p.1.2‖ ≤ B ^ M * G p := by
    intro s
    by_cases hs : s.re < -σ
    · obtain ⟨G, M, h1, h2⟩ := hF.majorantLeft 1 s hs
      exact ⟨M, fun _ => ⟨G, h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Mf hMf using hm
  obtain ⟨q₁, z₀, hz1, hz2, hfreq⟩ := exists_frequently_le_in_strip Mf (-σ - 2)
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q : ℕ, Mg ≤ q ∧ q₁ ≤ q ∧ qv ≤ q :=
    ⟨max (max Mg q₁) qv, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  obtain ⟨ε₁, hε₁, hI⟩ := hbI 𝕜 μ hμ.1 N r hrN ν hν W' (s₁ - (((N + 1 : ℕ) : ℂ) - r) / 2) (((-1 : ℤ) : 𝕜)) hW'.1 hf1
  obtain ⟨ε₂, hε₂, hN⟩ := hbN 𝕜 μ hμ.1 (N + 1) (TransposeInverseTranslate r W y₀) vC hV1
  obtain ⟨β', κ, a, mβ, β0, βs, βi, β1, mκ, κi, ac, a1, aT, aS, hK⟩ :=
    hker 𝕜 μ hμ.1 hAr N (-1) q (min ε₁ ε₂) (by norm_num) (lt_min hε₁ hε₂)
  obtain ⟨cV, hcV⟩ : ∃ cV, cV = GeneralLinearIntegral μ (fun x => TransposeInverseTranslate r W y₀ x * β' x) := ⟨_, rfl⟩
  have hcV0 : cV ≠ 0 := by
    rw [hcV]
    exact hN β' mβ β0 (fun x hx i j => (βs x hx i j).trans (min_le_right _ _)) βi β1
  have hKV : ∀ h, GeneralLinearIntegral μ (fun x => TransposeInverseTranslate r W y₀ (up N.le_succ h * x) * κ x) = a h * cV := by
    rw [hcV]
    exact hK (TransposeInverseTranslate r W y₀) |Cv| vC (fun x => (hVg x).trans (pow_mono' (one_le_size₂ x) hq3)) vT
  obtain ⟨-, I2, I3⟩ := hI a ac a1 aT (fun h hh => by
    obtain ⟨u, σ', t, h1, h2, h3, h4, h5⟩ := aS h hh
    exact ⟨u, σ', t, h1, fun i j => (h2 i j).trans (min_le_left _ _), h3, h4, h5⟩)
  obtain ⟨Cut, hCut⟩ : ∃ Cut : ℂ → ℂ, Cut = fun s => ∫ p : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (N + 1 - r - 1) → 𝕜),
      inI (fun x => a (lw x p.2) * W' x * mp x.val.det s) p.1.1 p.1.2
      ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (N + 1 - r - 1))) := ⟨_, rfl⟩
  rw [← hCut] at I2
  have I3' : Cut (s₁ - (((N + 1 : ℕ) : ℂ) - r) / 2) ≠ 0 := by rw [hCut]; exact I3
  have hA1 : AnalyticOnNhd ℂ (fun s => GeneralLinearIntegral μ fun g => κ g * E (yg r y₀ g) 1 s) {s | a' + 1 < s.re ∧ s.re < b' - 1} :=
    fun s hs => hbE 𝕜 μ hμ N r hr ν hν _ _ W W' σ E hF hW y₀ κ q a' b' |Cg| mκ κi
      (fun y s B hB hy h1 h2 => (hgrow y 1 s B hB hy bound_one_one h1 h2).trans (pow_mono' hB hq1)) s hs.1.le hs.2.le
  have hA2 : AnalyticOnNhd ℂ (fun s => ArchimedeanRankinSelberg.characterSignPow 𝕜 (N + 1) X * GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s * cV * Cut (s - (((N + 1 : ℕ) : ℂ) - r) / 2))
      {s | a' + 1 < s.re ∧ s.re < b' - 1} := by
    have hd : Differentiable ℂ fun s => ArchimedeanRankinSelberg.characterSignPow 𝕜 (N + 1) X * GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s * cV * Cut (s - (((N + 1 : ℕ) : ℂ) - r) / 2) :=
      (((heb 𝕜 (ArchimedeanWhittaker.entrySums β X)).2.1.const_mul _).mul_const _).mul (I2.comp (differentiable_id.sub_const _))
    exact fun s _ => hd.analyticAt s
  have hU : IsPreconnected {s : ℂ | a' + 1 < s.re ∧ s.re < b' - 1} :=
    ((convex_halfSpace_re_gt (a' + 1)).inter (convex_halfSpace_re_lt (b' - 1))).isPreconnected
  have hfr : ∃ᶠ z in 𝓝[≠] z₀, (fun s => GeneralLinearIntegral μ fun g => κ g * E (yg r y₀ g) 1 s) z =
      (fun s => ArchimedeanRankinSelberg.characterSignPow 𝕜 (N + 1) X * GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s * cV * Cut (s - (((N + 1 : ℕ) : ℂ) - r) / 2)) z := by
    refine hfreq.mono fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hz
    have hzσ : z.re < -σ := by linarith
    obtain ⟨G, hG, hGb⟩ := hMf z hzσ
    have := hbF 𝕜 μ hμ N r hr ν hν _ _ W W' σ E hF hW hW'.1 y₀ κ a cV q z G mκ κi ac hKV hzσ hG
      (fun y B hB hy p hp => by
        have hG0 : 0 ≤ G p := by
          have := (norm_nonneg _).trans (hGb 1 1 1 le_rfl bound_one_one bound_one_one p hp)
          simpa using this
        exact (hGb y 1 B hB hy bound_one_one p hp).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (h3.trans hq2)) hG0))
    simp only [hCut]
    exact this
  have hEq := hA1.eqOn_of_preconnected_of_frequently_eq hA2 hU (z₀ := z₀)
    (by constructor <;> linarith) hfr (x := s₁) (by constructor <;> linarith)
  simp only [hz, mul_zero, IG_zero_eq] at hEq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (characterSignPow_ne_zero hch X) hER) hcV0) I3' hEq.symm

end GeneralLinearForms.Proofs₂.RankinSelbergBaseCase
