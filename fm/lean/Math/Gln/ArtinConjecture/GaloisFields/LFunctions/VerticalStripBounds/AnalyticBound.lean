import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.LeftLineBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.PhragmenLindelof
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a13
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood

theorem analyticHalf_holds : AnalyticHalf := by
  intro _hSt k _ _ Tw Sig φd Gs J₀ ϑ A₁ κ qmax C₀ d hGs hϑ
  set Bm : ℝ := ∑ μ ∈ Gs, (μ.map fun m => ‖m‖).sum with hBmdef
  have hsum0 : ∀ μ : Multiset ℂ, 0 ≤ (μ.map fun m => ‖m‖).sum := fun μ =>
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
  have hBm0 : 0 ≤ Bm := Finset.sum_nonneg fun μ _ => hsum0 μ
  have hBmle : ∀ μ ∈ Gs, ∀ m ∈ μ, ‖m‖ ≤ Bm := by
    intro μ hμ m hm
    have h1 : ‖m‖ ≤ (μ.map fun m => ‖m‖).sum :=
      Multiset.single_le_sum (fun x hx => by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _) _ (Multiset.mem_map_of_mem _ hm)
    exact h1.trans (Finset.single_le_sum (f := fun μ : Multiset ℂ => (μ.map fun m => ‖m‖).sum)
      (fun μ _ => hsum0 μ) hμ)
  have hK := fun M : ℕ => half_poly (-(M : ℝ)) 1
    (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith) (Tw.N * C₀ * M)
  choose K _hKpos hKspec using hK
  have hr := two_rpow_lt ϑ hϑ
  have hr0 : 0 < (2 : ℝ) ^ (-ϑ) := by positivity
  set B1 : ℝ := (1 - (2 : ℝ) ^ (-ϑ))⁻¹ with hyp89
  have hB1 : 1 ≤ B1 := by rw [hyp89]; exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
  set A1' : ℝ := max A₁ 0 with hA1'
  let AM : ℕ → ℝ := fun M => max A1' (κ ^ M * (1 + Bm + 2 * M) ^ (Tw.N * C₀ * M) * (B1 ^ J₀ * A1') *
    (1 + (qmax : ℝ) ^ M) ^ J₀)
  refine ⟨fun M => K M * AM M, ?_⟩
  intro e t ⟨G, Q, μ, J, α, qq, ω, hGd, hGL, hA1, hgr, hμG, hQ1, hX1, hQX, hJ, hqq, hqm, hα, hω, hFE⟩
  have hμ := (hGs μ hμG).1
  have hcard := (hGs μ hμG).2
  have hQ : 0 < Q := by linarith
  have hq : ∀ i, 2 ≤ qq i := by
    intro i
    obtain ⟨p, j, hp, hj, he, -⟩ := hqq i
    rw [he]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hA0 : 0 ≤ A₁ := le_trans (norm_nonneg _) (hA1 1 (by simp))
  have hXC : 0 < Tw.X e ^ C₀ := by positivity
  have hκ : 0 ≤ κ := by
    by_contra h
    have : κ * Tw.X e ^ C₀ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) hXC
    nlinarith
  refine ⟨G, hGd, hGL, ?_, Q, μ, J, α, qq, hμG, hQ, hJ, hqq, hϑ, hα,
    im_eq_zero_on_axis_of_functionalEquation Q hQ μ hμ α qq hq ϑ hϑ hα G ω hω hFE⟩
  intro M hM u hu
  set A : ℝ := AM M * Tw.X e ^ (C₀ * M) with hAdef
  have hXp : 1 ≤ Tw.X e ^ (C₀ * M) := one_le_pow₀ hX1
  have hAM1 : A1' ≤ AM M := le_max_left _ _
  have hAM0 : 0 ≤ AM M := le_trans (le_max_right _ _) hAM1
  have hright : ∀ z : ℂ, 1 ≤ z.re → ‖G z‖ ≤ A := by
    intro z hz
    calc ‖G z‖ ≤ A₁ := hA1 z hz
      _ ≤ AM M := le_trans (le_max_left _ _) hAM1
      _ = AM M * 1 := (mul_one _).symm
      _ ≤ A := mul_le_mul_of_nonneg_left hXp hAM0
  have hline : ∀ z : ℂ, z.re = -(M : ℝ) → ‖G z‖ ≤ A * (1 + ‖z‖) ^ (Tw.N * C₀ * M) := by
    intro z hz
    have lb := line_bound Q hQ μ hμ α qq hq ϑ hϑ hα qmax hqm G ω hω hFE A₁ hA1 Bm hBm0 (hBmle μ hμG) M hM z hz
    set Cm : ℝ := 1 + Bm + 2 * M with hCm
    have hCm1 : 1 ≤ Cm := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith
    have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hexp : 2 * M * μ.card ≤ Tw.N * C₀ * M := by nlinarith
    have hQQ : Q ^ M * Q ^ M ≤ κ ^ M * Tw.X e ^ (C₀ * M) := by
      rw [← mul_pow, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) M
    have hXb : (Cm ^ (2 * M) * (1 + ‖z‖) ^ (2 * M)) ^ μ.card ≤
        Cm ^ (Tw.N * C₀ * M) * (1 + ‖z‖) ^ (Tw.N * C₀ * M) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hCm1 hexp) (pow_le_pow_right₀ hz1 hexp) (by positivity)
        (by positivity)
    have hBb : B1 ^ J * A₁ ≤ B1 ^ J₀ * A1' :=
      mul_le_mul (pow_le_pow_right₀ hB1 hJ) (le_max_left _ _) hA0 (by positivity)
    have hWb : (1 + (qmax : ℝ) ^ M) ^ J ≤ (1 + (qmax : ℝ) ^ M) ^ J₀ :=
      pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (qmax : ℝ) ^ M := by positivity
                            linarith) hJ
    have s1 := mul_le_mul hXb hBb (by positivity) (by positivity)
    have s2 := mul_le_mul s1 hWb (by positivity) (by positivity)
    have s3 := mul_le_mul hQQ s2 (by positivity) (by positivity)
    have hcore : κ ^ M * Cm ^ (Tw.N * C₀ * M) * (B1 ^ J₀ * A1') * (1 + (qmax : ℝ) ^ M) ^ J₀ ≤ AM M :=
      le_max_right _ _
    calc ‖G z‖ ≤ _ := lb
      _ ≤ _ := s3
      _ = (κ ^ M * Cm ^ (Tw.N * C₀ * M) * (B1 ^ J₀ * A1') * (1 + (qmax : ℝ) ^ M) ^ J₀) *
            Tw.X e ^ (C₀ * M) * (1 + ‖z‖) ^ (Tw.N * C₀ * M) := by ring
      _ ≤ AM M * Tw.X e ^ (C₀ * M) * (1 + ‖z‖) ^ (Tw.N * C₀ * M) := by gcongr
      _ = A * (1 + ‖z‖) ^ (Tw.N * C₀ * M) := by rw [hAdef]
  have hfin := hKspec M G A hGd (hgr (-(M : ℝ)) 1) hline hright u hu
  calc ‖G u‖ ≤ K M * A * (1 + ‖u‖) ^ (Tw.N * C₀ * M) := hfin
    _ = (K M * AM M) * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ (C₀ * M) := by
      rw [hAdef, mul_pow, ← pow_mul, show Tw.N * C₀ * M = Tw.N * (C₀ * M) by ring]; ring

theorem reduce (har : ArN) : ArtinGalois.SolubleReductionOddPrimeRank.SolubleReductionOfOddPrimeRank := join har analyticHalf_holds

theorem reduce3 (hEnt : EntirenessOfAnalyticInputs) (hBnd : EulerProductBoundOfInputs) (hFE : FunctionalEquationOfInputs) : ArtinGalois.SolubleReductionOddPrimeRank.SolubleReductionOfOddPrimeRank :=
  reduce (of_nodes hEnt hBnd hFE)

end ArtinGaloisProofs.a13
