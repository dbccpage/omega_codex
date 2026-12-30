import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.RightInvariantIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction ArtinGalois.AdelicMeasuresSpectralDensities

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem step (hs : ShearI) (Z : Fix K n) {φ : RamanujanSelberg.G K n → ℂ} (hΨ : IsAdeleClassAddChar Z.ψ) (m : ℕ) (hm : m + 1 < n)
    (hc : Continuous (PartialWhittakerIntegral Z.ψ φ m)) (hB : ∃ C, ∀ g, ‖PartialWhittakerIntegral Z.ψ φ m g‖ ≤ C)
    (hR : ∀ γ : GL (Fin n) K, ArtinGaloisProofs.WhittakerNonvanishing.R (n - 1 - m) γ → ∀ h,
      PartialWhittakerIntegral Z.ψ φ m (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = PartialWhittakerIntegral Z.ψ φ m h)
    (he : ∀ u : RamanujanSelberg.G K n, IsUpperUnitriangular₂ u → (∀ a b : Fin n, b.val + m < n → u.val a b = if a = b then 1 else 0) →
      ∀ g, PartialWhittakerIntegral Z.ψ φ m (u * g) = (Z.ψ (superdiagonalSum₄ u) : ℂ) * PartialWhittakerIntegral Z.ψ φ m g)
    (hU : ∀ γ : RamanujanSelberg.G K n, γ ∈ RationalGeneralLinear K n → γ ∈ AdelicUpperUnipotent K n → ∀ h, PartialWhittakerIntegral Z.ψ φ m (γ * h) = PartialWhittakerIntegral Z.ψ φ m h) (g : RamanujanSelberg.G K n) :
    ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ (m + 1) (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU =
      AdelicQuotientIntegral₂ K (fun _ : {i : Fin n // i < cj n m hm} → RamanujanSelberg.Ad K => (1 : ℂ)) *
        ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ m (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU := by
  have h0 : 0 < (cj n m hm).val := by simp only [cj]; omega
  generalize hjd : cj n m hm = j at h0
  obtain ⟨C, hC⟩ := hB
  have hF : ∀ (γ : (RationalGeneralLinear K n).subgroupOf (AdelicUpperUnipotent K n)) (x : AdelicUpperUnipotent K n),
      (fun u : AdelicUpperUnipotent K n => PartialWhittakerIntegral Z.ψ φ m (u.1 * g) * (Z.χ u.1)⁻¹) (γ • x) = PartialWhittakerIntegral Z.ψ φ m (x.1 * g) * (Z.χ x.1)⁻¹ := by
    intro γ x
    have hγ : (γ.1 : RamanujanSelberg.G K n) ∈ RationalGeneralLinear K n := Subgroup.mem_subgroupOf.1 γ.2
    show PartialWhittakerIntegral Z.ψ φ m ((γ.1.1 * x.1) * g) * (Z.χ (γ.1.1 * x.1))⁻¹ = PartialWhittakerIntegral Z.ψ φ m (x.1 * g) * (Z.χ x.1)⁻¹
    rw [ArtinGaloisProofs.SpectralMeasureRelations.chi_mul Z γ.1.2 x.2, ArtinGaloisProofs.SpectralMeasureRelations.character_eq_one_of_mem_rationalPoints Z hγ, one_mul, mul_assoc, hU _ hγ γ.1.2]
  have hFG : ∀ (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) (u : AdelicUpperUnipotent K n),
      PartialWhittakerIntegral Z.ψ φ m ((u * ⟨columnUnipotent j x, columnMatrix_mem_adelicUnipotent j x⟩).1 * g) * (Z.χ (u * ⟨columnUnipotent j x, columnMatrix_mem_adelicUnipotent j x⟩).1)⁻¹ =
        PartialWhittakerIntegral Z.ψ φ m (u.1 * columnUnipotent j x * g) * chC Z.ψ j x * (Z.χ u.1)⁻¹ := by
    intro x u
    show PartialWhittakerIntegral Z.ψ φ m ((u.1 * columnUnipotent j x) * g) * (Z.χ (u.1 * columnUnipotent j x))⁻¹ = _
    rw [ArtinGaloisProofs.SpectralMeasureRelations.chi_mul Z u.2 (columnMatrix_mem_adelicUnipotent j x), mul_inv, character_columnMatrix_inv Z j h0 x]
    ring
  have hG : Continuous (Function.uncurry fun (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) (u : AdelicUpperUnipotent K n) =>
      PartialWhittakerIntegral Z.ψ φ m (u.1 * columnUnipotent j x * g) * chC Z.ψ j x * (Z.χ u.1)⁻¹) := by
    have h1 : Continuous fun p : ({i : Fin n // i < j} → RamanujanSelberg.Ad K) × AdelicUpperUnipotent K n => p.2.1 * columnUnipotent j p.1 * g :=
      ((continuous_subtype_val.comp continuous_snd).mul ((ArtinGaloisProofs.WhittakerNonvanishing.continuous_columnUnipotent₂ j).comp continuous_fst)).mul
        continuous_const
    exact ((hc.comp h1).mul ((ArtinGaloisProofs.WhittakerNonvanishing.continuous_columnCharacter Z.ψ hΨ j).comp continuous_fst)).mul
      ((chi_inv_cont Z).comp (continuous_subtype_val.comp continuous_snd))
  have := ArtinGaloisProofs.a12_unimod.scG (k := K) (r := n)
  have hf1 : IsFiniteMeasure ((ArtinGaloisProofs.AdelicIntegralLinearInvariance.μ K {i : Fin n // i < j}).restrict (AdelicFundamentalBox K _)) :=
    isFiniteMeasure_restrict.2 ArtinGaloisProofs.AdelicIntegralLinearInvariance.vol_ne_top
  have hf2 : IsFiniteMeasure (Z.μU.restrict Z.DU) :=
    isFiniteMeasure_restrict.2 (by rw [Z.one]; exact ENNReal.one_ne_top)
  have hint := Integrable.of_bound (μ := ((ArtinGaloisProofs.AdelicIntegralLinearInvariance.μ K {i : Fin n // i < j}).restrict (AdelicFundamentalBox K _)).prod
      (Z.μU.restrict Z.DU)) hG.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => by
    show ‖PartialWhittakerIntegral Z.ψ φ m (p.2.1 * columnUnipotent j p.1 * g) * chC Z.ψ j p.1 * (Z.χ p.2.1)⁻¹‖ ≤ C
    rw [norm_mul, norm_mul, norm_inv, ArtinGaloisProofs.SpectralMeasureRelations.chi_norm, inv_one, mul_one]
    have : ‖chC Z.ψ j p.1‖ = 1 := by
      unfold chC; split_ifs; exact Circle.norm_coe _
    rw [this, mul_one]; exact hC _)
  have hs1 := @instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ hf1)
  have hs2 := @instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ hf2)
  have hswap := integral_integral_swap hint
  have hL : ∀ u : AdelicUpperUnipotent K n, PartialWhittakerIntegral Z.ψ φ (m + 1) (u.1 * g) * (Z.χ u.1)⁻¹ =
      ∫ x in AdelicFundamentalBox K _, PartialWhittakerIntegral Z.ψ φ m (u.1 * columnUnipotent j x * g) * chC Z.ψ j x * (Z.χ u.1)⁻¹ ∂(ArtinGaloisProofs.AdelicIntegralLinearInvariance.μ K {i : Fin n // i < j}) := by
    intro u
    have hu : IsUpperUnitriangular₂ u.1 := (ArtinGaloisProofs.SpectralMeasureRelations.adelicUnipotent_eq_upperUnitriangular (k := K) (r := n)).le u.2
    have := shear_step hs hΨ m hm hc hR he hu g
    rw [hjd] at this
    rw [← this, integral_mul_const]; rfl
  have hR' : ∀ x : {i : Fin n // i < j} → RamanujanSelberg.Ad K,
      ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ m (u.1 * columnUnipotent j x * g) * chC Z.ψ j x * (Z.χ u.1)⁻¹ ∂Z.μU =
        ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ m (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU := fun x => by
    rw [← int_right Z (fun u : AdelicUpperUnipotent K n => PartialWhittakerIntegral Z.ψ φ m (u.1 * g) * (Z.χ u.1)⁻¹) hF ⟨columnUnipotent j x, columnMatrix_mem_adelicUnipotent j x⟩]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (hFG x u).symm
  simp only [hL]
  rw [← hswap]
  simp only [hR']
  rw [AdelicQuotientIntegral₂, integral_const, integral_const, smul_one_mul]

end ArtinGaloisProofs.WhittakerCoefficientInjective
