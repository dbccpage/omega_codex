import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
set_option autoImplicit false
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.GammaNonvanishing
open ArtinGalois.Z

theorem gam_ne {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (s : ℂ)
    (hs : (∑ σ : X.Φ, ∑ i : Fin N, |(X.k σ i : ℝ)|) < s.re) : X.gam s ≠ 0 := by
  unfold Setup.gam
  refine Finset.prod_ne_zero_iff.mpr fun σ _ => mul_ne_zero (pow_ne_zero _ ?_) ?_
  · simp [Real.pi_ne_zero, I_ne_zero]
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => Complex.Gamma_ne_zero_of_re_pos ?_
    have h1 : |(X.k σ i : ℝ)| ≤ ∑ j : Fin N, |(X.k σ j : ℝ)| :=
      Finset.single_le_sum (f := fun j : Fin N => |(X.k σ j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : (∑ j : Fin N, |(X.k σ j : ℝ)|) ≤ ∑ τ : X.Φ, ∑ j : Fin N, |(X.k τ j : ℝ)| :=
      Finset.single_le_sum (f := fun τ : X.Φ => ∑ j : Fin N, |(X.k τ j : ℝ)|)
        (fun τ _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ σ)
    have h3 := neg_abs_le (X.k σ i : ℝ)
    simp only [add_re, intCast_re]
    linarith

end ArtinGaloisProofs.GammaNonvanishing

namespace ArtinGalois.Z
open ArtinGaloisProofs.GammaNonvanishing

theorem p4J_holds : ArtinGalois.Z.P4J := by
  intro hK h0 h1 h2 h3 K _ _ N Φ q q' b₀ b₂
  obtain ⟨ε, hε⟩ := h3 hK K N Φ q q' b₀ b₂
  refine ⟨ε, fun X hΦ hq hq' hb₀ hb₂ D η' η φ hD hη' hη hφ => ?_⟩
  obtain ⟨r₃, hr₃⟩ := hε X hΦ hq hq' hb₀ hb₂
  obtain ⟨r₂, hr₂⟩ := h2 K N X D η' η hD hη' hη φ hφ
  refine ⟨(h1 K N X D η' η hD hη' hη φ hφ).2,
    max (max r₂ r₃) (∑ σ : X.Φ, ∑ i : Fin N, |(X.k σ i : ℝ)|), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨⟨hs₂, hs₃⟩, hsk⟩ := hs
  set C : ℂ := ((ε : ℤ) : ℂ) * X.gam s with hC
  have hC0 : C ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ε.ne_zero) (gam_ne X s hsk)
  refine ⟨X.ZetaIntegral D φ η' η s / C, ?_, (mul_div_cancel₀ _ hC0).symm⟩
  refine ((hr₂ s hs₂).div_const C).congr_fun fun c => ?_
  rw [hr₃ D η' _ hD hη' ((h0 K N X).2 φ c X.q η hφ hη) s hs₃, eq_div_iff hC0, hC]
  ring

end ArtinGalois.Z
