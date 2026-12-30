import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TeichmullerNorm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1Cb
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_natCast_prime_padicComplex_lt_one₂ : ‖((l : ℕ) : ℂ_[l])‖ < 1 := by
  have e : ((l : ℕ) : ℂ_[l]) = (((l : ℕ) : ℚ_[l]) : ℂ_[l]) := by simp
  rw [e, PadicComplex.norm_extends]
  erw [PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_prime_le_norm_uniformizer (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : ‖((l : ℕ) : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  have h := (D.uf.1.2.2.2 (((l : ℕ) : k.1) : ℂ_[l]) (((l : ℕ) : k.1)).2).1
  have e : (((l : ℕ) : k.1) : ℂ_[l]) = ((l : ℕ) : ℂ_[l]) := by simp
  rw [e] at h
  exact h norm_natCast_prime_padicComplex_lt_one₂

theorem natCast_prime_tiltIntegers_eq_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : ((l : ℕ) : O) = 0 := by
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  set c : k.1 := ((l : ℕ) : k.1) / ϖ with hc
  have hcn : ‖(c : ℂ_[l])‖ ≤ 1 := by
    have e : ((c : k.1) : ℂ_[l]) = ((l : ℕ) : ℂ_[l]) / (ϖ : ℂ_[l]) := by simp [hc]
    rw [e, norm_div]
    have hw : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hϖ)
    rw [div_le_one hw]
    exact norm_prime_le_norm_uniformizer D
  obtain ⟨hcA, -⟩ := D.cst c hcn
  have e2 : ((l : D.A) : R) = D.al ϖ * D.al c := by
    rw [← map_mul, hc, mul_div_cancel₀ _ hϖ]
    simp
  have h0 : D.pr (l : D.A) = 0 := (D.str.2.1 (l : D.A)).2 ⟨D.al c, hcA, e2⟩
  simpa using h0

theorem tilt_charP (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : CharP B l := by
  have h : ((l : ℕ) : B) = 0 := by
    have := congrArg (fun x : O => (x : B)) (natCast_prime_tiltIntegers_eq_zero D)
    simpa using this
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 h

theorem norm_sharp_neg₄ (x : B) : ‖sh (-x)‖ = ‖sh x‖ := by
  have h1 : ‖sh (-1)‖ = 1 := by
    have h2 : ‖sh (-1)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow]; simp
    have h3 : 0 ≤ ‖sh (-1)‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖sh (-1)‖ - 1), sq_nonneg (‖sh (-1)‖ + 1)]
  rw [neg_eq_neg_one_mul, map_mul, norm_mul, h1, one_mul]

theorem norm_sharp_add_le_max_of_mem (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (x y : B) (hx : x ∈ O) (hy : y ∈ O) :
    ‖sh (x + y)‖ ≤ max ‖sh x‖ ‖sh y‖ := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  wlog hxy : ‖sh x‖ ≤ ‖sh y‖ generalizing x y
  · rw [add_comm, max_comm]; exact this y x hy hx (le_of_not_ge hxy)
  rw [max_eq_right hxy]
  rcases eq_or_ne y 0 with rfl | hy0
  · have : ‖sh x‖ ≤ 0 := by simpa using hxy
    have hx0 : sh x = 0 := norm_le_zero_iff.1 this
    simp [hx0]
  · have hsy : sh y ≠ 0 := by
      intro h; apply hy0
      by_contra h'
      have := map_mul sh y y⁻¹
      rw [mul_inv_cancel₀ h', map_one, h, zero_mul] at this
      exact one_ne_zero this
    have hq : x / y ∈ O := by
      rw [hT.mem, map_div₀, norm_div, div_le_one (norm_pos_iff.2 hsy)]
      exact hxy
    have h1 : 1 + x / y ∈ O := O.add_mem _ _ O.one_mem hq
    have h2 := (hT.mem _).1 h1
    have e : x + y = y * (1 + x / y) := by field_simp; ring
    rw [e, map_mul, norm_mul]
    calc ‖sh y‖ * ‖sh (1 + x / y)‖ ≤ ‖sh y‖ * 1 := by gcongr
      _ = ‖sh y‖ := mul_one _
end P1Cb
end PadicSections.G.LocalCurveModels
