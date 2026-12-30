import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.Slice
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem ηlo_smooth : ContDiff ℝ ∞ (ηlo W i) := by
  have : ContDiff ℝ ∞ (fun ν : ℝ => Real.smoothTransition (ν + ((2 * aa B + 3) * lX W i + 1)) * η₀ (ν - lX W i / 20)) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (ArtinGaloisProofs.A6Cut.eta_smooth.comp (contDiff_id.sub contDiff_const))
  have e : ηlo W i = fun ν => ((Real.smoothTransition (ν + ((2 * aa B + 3) * lX W i + 1)) * η₀ (ν - lX W i / 20) : ℝ) : ℂ) := by
    funext ν; simp only [ηlo]; congr 3; ring
  rw [e]
  exact Complex.ofRealCLM.contDiff.comp this

theorem ηlo_zero (x : ℝ) (hx : lX W i / 20 + 1 ≤ x) : ηlo W i x = 0 := by
  simp only [ηlo, ArtinGaloisProofs.A6Cut.eta_zero (by linarith : 1 ≤ x - lX W i / 20), mul_zero, Complex.ofReal_zero]

theorem ηlo_cpt : HasCompactSupport (ηlo W i) := by
  refine HasCompactSupport.intro (K := Set.Icc (-((2 * aa B + 3) * lX W i + 1)) (lX W i / 20 + 1)) isCompact_Icc
    fun x hx => ?_
  rcases not_and_or.1 hx with h1 | h1
  · simp only [ηlo, Real.smoothTransition.zero_of_nonpos (by push Not at h1; linarith : x + (2 * aa B + 3) * lX W i + 1 ≤ 0),
      zero_mul, Complex.ofReal_zero]
  · exact ηlo_zero W i x (by push Not at h1; linarith)
end

theorem test_zero {H : ℝ} {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (hT : Test H r b η) (x : ℝ) (hx : H < x) : η x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => by have := (hT.2.1 hm).2; linarith

structure Good {B : Base} (c : Consts) (W : TowerWithFamilies B) (i : W.Fam) (n₀ : ℕ) (e₄ : ℝ)
    (ψ : Fin (hh B n₀) → Option B.Form) (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ) : Prop where
  hM : ArtinGalois.MeanValueSeriesProperties.Mono
  hAx : B.toPlaces.HasBoundedNormMultiplicity
  hn : ∀ p : B.P, 2 ≤ nm p
  hτ : 0 < W.T i ^ e₄
  hι : 0 < W.ι i
  hι4 : W.ι i ≤ 1 / 4
  hy : c.y ≤ 1 / 20
  hφ2 : Summable fun p => ‖sh W.φ ((W.ι i / 2 : ℝ) : ℂ) p‖ ^ 2
  hg2 : ∀ a, Summable fun p => ‖sh (off W.S (dt B (ψ a))) ((W.ι i / 2 : ℝ) : ℂ) p‖ ^ 2
  hT : ∀ a, Test ((hh B n₀ : ℕ) : ℝ) 2 1 (η a)
  hX : 0 < W.X i
  n1 : 1 ≤ lX W i / 2 - Real.log (W.T i ^ e₄)
  n2 : (hh B n₀ : ℝ) ≤ lX W i / 2 - j - (hh B n₀ : ℕ)
  n3 : lX W i / 20 + 1 ≤ lX W i / 2
  n4 : ∀ Lν : ℝ, (c.A : ℝ) * lX W i < Lν → lX W i / 20 + 1 ≤ Lν - (hh B n₀ : ℕ) * ((hh B n₀ : ℝ) + j + (hh B n₀ : ℕ))
  n5 : 0 ≤ (j : ℝ)
  n6 : 0 ≤ lX W i

theorem big_A (B : Base) (c : Consts) (hA : 2 * (A₁ B : ℝ) / ε₁ B + 1 ≤ c.A) : (2 * aa B + 4 : ℝ) ≤ c.A := by
  have hA1 : (A₁ B : ℝ) = 5 * aa B + 5 := by simp [A₁]
  have ha : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  have e : 2 * (A₁ B : ℝ) / ε₁ B = 4000 * (A₁ B : ℝ) ^ 2 := by
    have : (0 : ℝ) < A₁ B := by rw [hA1]; linarith
    simp only [ε₁, δ₁]
    field_simp
    ring
  rw [e, hA1] at hA
  nlinarith

theorem setup {B : Base} (c : Consts) (Y : Set (Option B.Form)) (n₀ : ℕ) (e₄ : ℝ) (W : TowerWithFamilies B) (hW : W.Ax c)
    (hA : 2 * (A₁ B : ℝ) / ε₁ B + 1 ≤ c.A) (hY : IsFormClass₂ B c.R Y) (hN : ⌈2 * e₄⌉₊ + 2 ≤ W.N) :
    ∃ T₀ : ℝ, ∀ i, T₀ ≤ W.T i → ∀ vdm ψ η j, Adm W i Y n₀ 2 vdm ψ η j → Good c W i n₀ e₄ ψ η j := by
  set H : ℝ := ((hh B n₀ : ℕ) : ℝ) with hH
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  refine ⟨Real.exp (2 * H ^ 2 + 5 * H + 4), fun i hi vdm ψ η j hadm => ?_⟩
  have hM : ArtinGalois.MeanValueSeriesProperties.Mono := ArtinGalois.MeanValueTheory.mono_holds
  obtain ⟨hbar, -, -, -, -, -, -, -⟩ := hM B.toPlaces hW.pl
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar p).2.2.2
  have hT2 := hW.T1 i
  have hParameterPos : 0 < W.T i := by linarith
  have hL : 2 * H ^ 2 + 5 * H + 4 ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos _) hi
    rwa [Real.log_exp] at this
  have hLpos : 0 < W.𝓛 i := by nlinarith
  have hlX : lX W i = W.N * W.𝓛 i := by simp only [lX, TowerWithFamilies.X, TowerWithFamilies.𝓛, Real.log_pow]
  have hN' : 2 * e₄ + 2 ≤ (W.N : ℝ) := by
    have h1 := Nat.le_ceil (2 * e₄)
    have h2 : ((⌈2 * e₄⌉₊ + 2 : ℕ) : ℝ) ≤ W.N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hN1 : (1 : ℝ) ≤ W.N := by
    have : (1 : ℕ) ≤ W.N := by omega
    exact_mod_cast this
  have hlXL : W.𝓛 i ≤ lX W i := by rw [hlX]; nlinarith
  have hτ : Real.log (W.T i ^ e₄) = e₄ * W.𝓛 i := by rw [Real.log_rpow hParameterPos]; rfl
  have hadm1 : lX W i / 40 ≤ ((n₀ : ℝ) + 1) * j := hadm.2.1
  have hadm2 : ((n₀ : ℝ) + 1) * j ≤ lX W i / 20 := hadm.2.2.1
  have hL4 : 4 ≤ W.𝓛 i := by nlinarith [sq_nonneg H]
  have hlX5 : 2 * H ^ 2 + 5 * H + 4 ≤ lX W i := le_trans hL hlXL
  have hn0 : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
  have hj0 : (0 : ℝ) ≤ j := by
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg hn0 hc]
  have hj1 : (j : ℝ) ≤ lX W i / 20 := by
    have : (j : ℝ) ≤ ((n₀ : ℝ) + 1) * j := by nlinarith
    linarith
  have hHj : H * j ≤ 2 * (aa B + 1) * lX W i := by
    have e : H = 40 * ((aa B : ℝ) + 1) * ((n₀ : ℝ) + 1) := by simp [hH, hh]
    rw [e]
    have ha : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hadm2 (by positivity : (0 : ℝ) ≤ 40 * ((aa B : ℝ) + 1))
    nlinarith
  have hAA := big_A B c hA
  refine ⟨hM, hW.pl, hn, Real.rpow_pos_of_pos hParameterPos _, ?_, ?_, ?_, ?_, fun a => ?_, fun a => ?_, ?_, ?_, ?_, ?_,
    fun Lν hLν => ?_, hj0, by linarith⟩
  · simp only [TowerWithFamilies.ι]; positivity
  · simp only [TowerWithFamilies.ι]; exact one_div_le_one_div_of_le (by norm_num) hL4
  · simp only [Consts.y, Consts.ϑ]
    have : 1 / ((c.R : ℝ) ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  · exact ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW _ (by simp only [TowerWithFamilies.ι]; positivity) hn
  · rcases hY with e | e
    · have hm : ψ a ∈ BoundedRankForms B c.R := e ▸ (hadm.2.2.2 a).1
      obtain ⟨π, hπ, hr⟩ := hm
      rw [hπ]
      exact hW.a4.summ π hr _ (by simp only [TowerWithFamilies.ι]; positivity)
    · have hm : ψ a ∈ Yφ B := e ▸ (hadm.2.2.2 a).1
      have hπ : ψ a = none := hm
      rw [hπ]
      exact ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW _ (by simp only [TowerWithFamilies.ι]; positivity) hn
  · exact (hadm.2.2.2 a).2.2
  · simp only [TowerWithFamilies.X]; positivity
  · rw [hτ, hlX]; nlinarith
  · rw [← hH]; nlinarith [sq_nonneg H]
  · nlinarith [sq_nonneg H]
  · have h1 : (2 * aa B + 4 : ℝ) * lX W i ≤ c.A * lX W i := mul_le_mul_of_nonneg_right hAA (by linarith)
    rw [← hH]
    nlinarith [sq_nonneg H]
end ArtinGaloisProofs.MonomialIntegralShiftProof
