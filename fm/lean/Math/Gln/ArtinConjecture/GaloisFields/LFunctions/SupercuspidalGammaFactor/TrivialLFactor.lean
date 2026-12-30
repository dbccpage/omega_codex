import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalGammaFactor.WhittakerSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF}

theorem tau_triv (τ : LocalCorrespondence.Irr x 1) (hτ : τ.IsCentralCharacter 1) (g : x.G 1) (a : τ.V) : τ.π g a = a := by
  have := hτ (GeneralLinearGroup.det g) a
  rw [diagonal_det_eq_self_gl_one] at this
  rw [this]; simp

theorem tau_one (D : LocalCorrespondence.Ms x) (τ : LocalCorrespondence.Irr x 1) (hτ : τ.IsCentralCharacter 1) (hgen : τ.Generic) :
    (fun _ => (1 : ℂ)) ∈ τ.Wh D.ψ⁻¹ := by
  obtain ⟨W, ⟨Λ, a, -, rfl⟩, hW⟩ := hgen D.ψ D.cont D.ne
  have hΛ : Λ a ≠ 0 := fun h0 => hW (funext fun g => by simp [tau_triv τ hτ, h0])
  refine ⟨(Λ a)⁻¹ • Λ, a, fun u _ _ b => ?_, funext fun g => ?_⟩
  · simp [tau_triv τ hτ]
  · simp [tau_triv τ hτ, hΛ]

theorem P_one {m : ℕ} (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 2)) (τ : LocalCorrespondence.Irr x 1) (hSC : σ.SC) (hτ : τ.IsCentralCharacter 1)
    {P Pd ε : ℂ → ℂ} (hLE : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε) (hN : IsNormalizedLocalFactors x P Pd ε) : ∀ s, P s = 1 := by
  obtain ⟨⟨Ψ, hΨ, hQ⟩, -, -⟩ := (hLE 1 hτ).1 (by omega)
  obtain ⟨p, hp0, hpP⟩ := hN.1
  obtain ⟨-, c, hc⟩ := hQ
  have hΨL : IsLaurentPolynomialInCpow x Ψ := by
    clear hc
    induction hΨ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨Ψ', ⟨W, hW, W', -, hΨ'⟩, rfl⟩ := hf
      subst hΨ'
      obtain ⟨δ, Δ, hδ, hb⟩ := sc_bounds D σ hSC W hW
      refine laurent_integral_GL1_of_det_bounded D (fun h => (∫ u, LocalCorrespondence.ev W (LocalCorrespondence.blk (m + 2) h u) ∂Measure.pi fun _ => D.dx) * W' h) _ δ Δ hδ
        (fun h hne => ?_)
      have h1 := left_ne_zero_of_mul hne
      obtain ⟨u, hu⟩ : ∃ u : Fin 0 × Fin 1 → x.K, LocalCorrespondence.ev W (LocalCorrespondence.blk (m + 2) h u) ≠ 0 := by
        by_contra hno
        simp only [not_exists, not_not] at hno
        exact h1 (by simp only [hno, integral_zero])
      exact hb h u hu
    | zero => exact isLaurentPolynomialInCpow_congr (IsLaurentPolynomialInCpow.const 0) (fun s => rfl)
    | add f g _ _ hf hg => exact IsLaurentPolynomialInCpow.add hf hg
    | smul a f _ hf => exact IsLaurentPolynomialInCpow.smul a hf
  have hall : ∀ s, (fun _ => (1 : ℂ)) s = (Ψ * P) s :=
    IsLaurentPolynomialInCpow.eq (IsLaurentPolynomialInCpow.const 1) (IsLaurentPolynomialInCpow.isLaurentPolynomialInCpow_mul_polynomial hΨL ⟨p, hpP⟩) c (fun s hs => hc s hs)
  have hp1 : p = 1 := poly_one hp0 (fun y hy h0 => by
    obtain ⟨s, hs⟩ := exists_cpow_eq (x := x) hy
    have := hall s
    simp only [Pi.mul_apply, hpP, hs, h0, mul_zero] at this
    exact one_ne_zero this)
  intro s
  rw [hpP, hp1, Polynomial.eval_one]
end ArtinGaloisProofs.LaurentFunctionalEquation
