import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.GaussFieldLattice

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]

theorem gaussField_derivation_div_mul {g' : ℕ} {ρ' : Fin g' → ℝ} [Fact (∀ i, 0 < ρ' i)] {E : Type}
    [NontriviallyNormedField E] [IsUltrametricDist E]
    (D : polyradiusTateAlgebra E g' ρ' →+ polyradiusTateAlgebra E g' ρ') (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (a b : polyradiusTateAlgebra E g' ρ')
    (hB : algebraMap (polyradiusTateAlgebra E g' ρ') (tateGaussField E g' ρ') b ≠ 0) :
    gaussFieldDerivation D hD (algebraMap _ _ a / algebraMap _ _ b) * algebraMap _ _ b =
      algebraMap _ _ (D a) - algebraMap _ _ a / algebraMap _ _ b * algebraMap _ _ (D b) := by
  have h := gaussFieldDerivation_mul D hD (algebraMap (polyradiusTateAlgebra E g' ρ') (tateGaussField E g' ρ') a /
    algebraMap (polyradiusTateAlgebra E g' ρ') (tateGaussField E g' ρ') b) (algebraMap _ _ b)
  rw [div_mul_cancel₀ _ hB, gaussFieldDerivation_alg, gaussFieldDerivation_alg] at h
  rw [h]; ring

variable {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]

theorem gaussFieldToSliceGaussField_delta (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
    (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (D' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hD' : ∀ a b, D' (a * b) = D' a * b + a * D' b) (hJD : ∀ a, J (D a) = D' (J a))
    (x : tateGaussField C' g ρ) :
    gaussFieldToSliceGaussField J hJ (gaussFieldDerivation D hD x) = gaussFieldDerivation D' hD' (gaussFieldToSliceGaussField J hJ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  have hB : algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hB' : algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (J b) ≠ 0 := by
    rw [← gaussFieldToSliceGaussField_alg J hJ]
    exact (map_ne_zero _).2 hB
  have h1 := congrArg (gaussFieldToSliceGaussField J hJ) (gaussField_derivation_div_mul D hD a b hB)
  rw [map_mul (gaussFieldToSliceGaussField J hJ), map_sub (gaussFieldToSliceGaussField J hJ), map_mul (gaussFieldToSliceGaussField J hJ),
    map_div₀ (gaussFieldToSliceGaussField J hJ)] at h1
  simp only [gaussFieldToSliceGaussField_alg, hJD] at h1
  have h2 := gaussField_derivation_div_mul D' hD' (J a) (J b) hB'
  rw [map_div₀ (gaussFieldToSliceGaussField J hJ), gaussFieldToSliceGaussField_alg, gaussFieldToSliceGaussField_alg]
  exact mul_right_cancel₀ hB' (h1.trans h2.symm)

theorem tateAlgebra_derivation_intertwine {F' : Type} [NormedField F'] [IsUltrametricDist F']
    (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (D' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F') (hιinj : Function.Injective ι)
    (κ : tateGaussField C' g ρ →+* F') (hκJ : ∀ f, κ (algebraMap _ _ f) = ι (J f))
    (hcomp : ∀ x f, κ x = ι f → κ (gaussFieldDerivation D hD x) = ι (D' f)) (a : polyradiusTateAlgebra C' g ρ) :
    J (D a) = D' (J a) := by
  apply hιinj
  have := hcomp (algebraMap _ _ a) (J a) (hκJ a)
  rw [gaussFieldDerivation_alg, hκJ] at this
  exact this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
