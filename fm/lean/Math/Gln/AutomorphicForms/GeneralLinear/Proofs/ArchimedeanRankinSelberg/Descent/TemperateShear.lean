import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.CompactSupportBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentSchwartzFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {VA VB VC VD : Type}
  [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA] [NormedAddCommGroup VB] [NormedSpace ℝ VB] [FiniteDimensional ℝ VB]
  [NormedAddCommGroup VC] [NormedSpace ℝ VC] [FiniteDimensional ℝ VC] [NormedAddCommGroup VD] [NormedSpace ℝ VD] [FiniteDimensional ℝ VD]

def sf (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (m : VC →L[ℝ] VB →L[ℝ] VD) (χ : 𝕜 → 𝕜) (q : VA × VB × VC × VD) : VD :=
  m (sc (χ (pr q.1)) q.2.2.1) q.2.1

def LL : (VA × VB × VC × VD) →L[ℝ] (VA × VB × VC) × VD :=
  ((ContinuousLinearMap.fst ℝ _ _).prod (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def ph (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (m : VC →L[ℝ] VB →L[ℝ] VD) (χ : 𝕜 → 𝕜) (q : VA × VB × VC × VD) : (VA × VB × VC) × VD :=
  LL q - ContinuousLinearMap.inr ℝ (VA × VB × VC) VD (sf pr sc m χ q)

lemma shear_apply₂ (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (m : VC →L[ℝ] VB →L[ℝ] VD) (χ : 𝕜 → 𝕜) (A : VA) (B : VB) (C : VC) (D : VD) :
    ph pr sc m χ (A, B, C, D) = ((A, B, C), D - m (sc (χ (pr A)) C) B) := by
  simp [ph, LL, sf]

lemma hasTemperateGrowth_ph (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (m : VC →L[ℝ] VB →L[ℝ] VD) (χ : 𝕜 → 𝕜) (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h2 : HasCompactSupport χ) :
    (ph (VA := VA) pr sc m χ).HasTemperateGrowth := by
  have hχ : χ.HasTemperateGrowth := (h2.toSchwartzMap h1).hasTemperateGrowth
  have a1 : (fun q : VA × VB × VC × VD => χ (pr q.1)).HasTemperateGrowth :=
    hχ.comp (f := fun q : VA × VB × VC × VD => pr q.1) (pr.comp (ContinuousLinearMap.fst ℝ VA (VB × VC × VD))).hasTemperateGrowth
  have a2 : (fun q : VA × VB × VC × VD => q.2.2.1).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ VA (VB × VC × VD)))).hasTemperateGrowth
  have a3 : (fun q : VA × VB × VC × VD => q.2.1).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ VA (VB × VC × VD))).hasTemperateGrowth
  have a4 : (sf (VA := VA) pr sc m χ).HasTemperateGrowth := m.bilinear_hasTemperateGrowth (sc.bilinear_hasTemperateGrowth a1 a2) a3
  exact LL.hasTemperateGrowth.sub ((ContinuousLinearMap.inr ℝ (VA × VB × VC) VD).hasTemperateGrowth.comp a4)

lemma exists_norm_le_mul_one_add_norm_ph_pow (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (m : VC →L[ℝ] VB →L[ℝ] VD) (χ : 𝕜 → 𝕜) (h1 : Continuous χ) (h2 : HasCompactSupport χ) :
    ∃ (k : ℕ) (C : ℝ), ∀ q : VA × VB × VC × VD, ‖q‖ ≤ C * (1 + ‖ph pr sc m χ q‖) ^ k := by
  obtain ⟨X, hX⟩ := h1.bounded_above_of_compact_support h2
  have X0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
  refine ⟨2, 1 + ‖m‖ * (‖sc‖ * X), ?_⟩
  rintro ⟨A, B, C, D⟩
  rw [shear_apply₂]
  set N := ‖((A, B, C), D - m (sc (χ (pr A)) C) B)‖ with hN
  have n0 : 0 ≤ N := norm_nonneg _
  have t1 : ‖(A, B, C)‖ ≤ N := norm_fst_le ((A, B, C), D - m (sc (χ (pr A)) C) B)
  have t2 : ‖D - m (sc (χ (pr A)) C) B‖ ≤ N := norm_snd_le ((A, B, C), D - m (sc (χ (pr A)) C) B)
  have tA : ‖A‖ ≤ N := (norm_fst_le (A, B, C)).trans t1
  have t3 : ‖(B, C)‖ ≤ N := (norm_snd_le (A, B, C)).trans t1
  have tB : ‖B‖ ≤ N := (norm_fst_le (B, C)).trans t3
  have tC : ‖C‖ ≤ N := (norm_snd_le (B, C)).trans t3
  have c0 : 0 ≤ ‖m‖ * (‖sc‖ * X) := by positivity
  have ts : ‖m (sc (χ (pr A)) C) B‖ ≤ ‖m‖ * (‖sc‖ * X) * (N * N) := by
    calc _ ≤ ‖m‖ * ‖sc (χ (pr A)) C‖ * ‖B‖ := m.le_opNorm₂ _ _
      _ ≤ ‖m‖ * (‖sc‖ * ‖χ (pr A)‖ * ‖C‖) * ‖B‖ := by gcongr; exact sc.le_opNorm₂ _ _
      _ ≤ ‖m‖ * (‖sc‖ * X * N) * N := by gcongr; exact hX _
      _ = _ := by ring
  have tD : ‖D‖ ≤ N + ‖m‖ * (‖sc‖ * X) * (N * N) := by
    calc ‖D‖ = ‖(D - m (sc (χ (pr A)) C) B) + m (sc (χ (pr A)) C) B‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add t2 ts)
  have big : ∀ y, y ≤ N + ‖m‖ * (‖sc‖ * X) * (N * N) → y ≤ (1 + ‖m‖ * (‖sc‖ * X)) * (1 + N) ^ 2 := fun y hy => by
    nlinarith [mul_nonneg c0 n0, mul_nonneg n0 n0]
  have sm : ∀ y, y ≤ N → y ≤ N + ‖m‖ * (‖sc‖ * X) * (N * N) := fun y hy => by
    nlinarith [mul_nonneg c0 (mul_nonneg n0 n0)]
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨big _ (sm _ tA), big _ (sm _ tB), big _ (sm _ tC), big _ tD⟩

end GeneralLinearForms.Proofs₂.DescentSchwartzFunction
