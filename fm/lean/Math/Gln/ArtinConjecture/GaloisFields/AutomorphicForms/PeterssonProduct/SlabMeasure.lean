import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolume
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.PeterssonFiniteVolume₂

section ab
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem fieldConstant_pos (K : Type) [Field K] [NumberField K] : 0 < AutomorphicRepresentationsGL.dK K := by
  unfold AutomorphicRepresentationsGL.dK
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases w.isReal_or_isComplex with h | h
  · have : 0 < Fintype.card (AutomorphicRepresentationsGL.RP K) := Fintype.card_pos_iff.2 ⟨⟨w, h⟩⟩
    omega
  · have : 0 < Fintype.card (AutomorphicRepresentationsGL.CP K) := Fintype.card_pos_iff.2 ⟨⟨w, h⟩⟩
    omega

theorem ab_exp (hN : 0 < N) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (x : RamanujanSelberg.G k N) :
    ArtinGalois.SliceCentralCharacter.ab x = Real.exp (AutomorphicRepresentationsGL.tG (e x) * (N * AutomorphicRepresentationsGL.dK k)) := by
  have h0 : (N : ℝ) * AutomorphicRepresentationsGL.dK k ≠ 0 := by
    have := fieldConstant_pos k; positivity
  rw [ab_eq e he x, AutomorphicRepresentationsGL.tG, Fintype.card_fin, div_mul_cancel₀ _ h0, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _)]

theorem ab_cont (hN : 0 < N) : Continuous (ArtinGalois.SliceCentralCharacter.ab : RamanujanSelberg.G k N → ℝ) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  have : (ArtinGalois.SliceCentralCharacter.ab : RamanujanSelberg.G k N → ℝ) = fun x => Real.exp (AutomorphicRepresentationsGL.tG (e x) * (N * AutomorphicRepresentationsGL.dK k)) :=
    funext fun x => ab_exp hN e he x
  rw [this]
  exact Real.continuous_exp.comp ((AutomorphicRepresentationsGL.continuous_logNormDet.comp (map_continuous e)).mul continuous_const)

theorem ab_mul (hN : 0 < N) (x y : RamanujanSelberg.G k N) : ArtinGalois.SliceCentralCharacter.ab (x * y) = ArtinGalois.SliceCentralCharacter.ab x * ArtinGalois.SliceCentralCharacter.ab y := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  rw [ab_exp hN e he, ab_exp hN e he, ab_exp hN e he, map_mul, AutomorphicRepresentationsGL.logNormDet_mul, add_mul, Real.exp_add]

theorem absDet_rational_eq_one (hN : 0 < N) (γ : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) : ArtinGalois.SliceCentralCharacter.ab (γ : RamanujanSelberg.G k N) = 1 := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  obtain ⟨δ, hδ⟩ := γ.2
  rw [ab_exp hN e he, ← hδ, (RamanujanSelberg.isoB k N e he).1 δ]
  have := SimpleTraceFormula.Soft.tG_ratG_mul_scA_zpow hN 1 (δ, 0)
  simp only [zpow_zero, mul_one, Int.cast_zero] at this
  rw [this, zero_mul, Real.exp_zero]

theorem adelicScalar_mul_comm (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * x = x * RamanujanSelberg.blockScalarDiagonal N z := by
  have e : (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N).val = Matrix.scalar (Fin N) (z : RamanujanSelberg.Ad k) := by
    ext i j
    simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.scalar_apply]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e]
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

theorem ex_central (hN : 0 < N) {r : ℝ} (hr : 0 < r) : ∃ z : (RamanujanSelberg.Ad k)ˣ, ArtinGalois.SliceCentralCharacter.ab (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = r := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  have h0 : (N : ℝ) * AutomorphicRepresentationsGL.dK k ≠ 0 := by
    have := fieldConstant_pos k; positivity
  obtain ⟨z, hz⟩ := (RamanujanSelberg.isoB k N e he).2.2.2.2.1 (AutomorphicRepresentationsGL.aI (K := k) (Real.log r / (N * AutomorphicRepresentationsGL.dK k)))
  refine ⟨z, ?_⟩
  rw [ab_exp hN e he, hz]
  have := SimpleTraceFormula.Soft.tG_ratG_mul_scA_zpow (K := k) hN (Real.log r / (N * AutomorphicRepresentationsGL.dK k)) (1, 1)
  simp only [map_one, one_mul, zpow_one, Int.cast_one] at this
  rw [this, div_mul_cancel₀ _ h0, Real.exp_log hr]

theorem ab_pos (hN : 0 < N) (x : RamanujanSelberg.G k N) : 0 < ArtinGalois.SliceCentralCharacter.ab x := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  rw [ab_exp hN e he]; exact Real.exp_pos _

theorem ab_one (hN : 0 < N) : ArtinGalois.SliceCentralCharacter.ab (1 : RamanujanSelberg.G k N) = 1 := absDet_rational_eq_one hN 1

theorem ab_inv (hN : 0 < N) (x : RamanujanSelberg.G k N) : ArtinGalois.SliceCentralCharacter.ab x⁻¹ = (ArtinGalois.SliceCentralCharacter.ab x)⁻¹ := by
  have := ab_mul hN x x⁻¹
  rw [mul_inv_cancel, ab_one hN] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem measurableSet_slab₃ (hN : 0 < N) : MeasurableSet (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
  have hm : Measurable (ArtinGalois.SliceCentralCharacter.ab : RamanujanSelberg.G k N → ℝ) := (ab_cont hN).measurable
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem integral_rightTranslate_eq_of_rational_invariant (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k N) [Z.μ.IsMulRightInvariant] {F : RamanujanSelberg.G k N → ℂ}
    (hF : ∀ (a : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) g, F (a.1 * g) = F g) (h : RamanujanSelberg.G k N) :
    ∫ y in Z.D, F (y * h) ∂Z.μ = ∫ y in Z.D, F y ∂Z.μ := by
  have := Z.h
  have := countable_rationalGL k N
  have : SMulInvariantMeasure (ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) (RamanujanSelberg.G k N) Z.μ :=
    ⟨fun c s hs => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k N) s⟩
  have e := (measurePreserving_mul_right Z.μ h).setIntegral_image_emb
    (MeasurableEquiv.mulRight h).measurableEmbedding F Z.D
  rw [← e]
  have fd : IsFundamentalDomain (ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) ((fun y => y * h) '' Z.D) Z.μ :=
    Z.fd.image_of_equiv (MeasurableEquiv.mulRight h).toEquiv
      (measurePreserving_mul_right Z.μ h⁻¹).quasiMeasurePreserving (Equiv.refl _)
      (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  exact fd.setIntegral_eq Z.fd fun g x => hF g x

theorem setIntegral_slab_mul_right (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k N) [Z.μ.IsMulRightInvariant] (hN : 0 < N) {F : RamanujanSelberg.G k N → ℂ}
    (hF : ∀ (a : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) g, F (a.1 * g) = F g) (hz : ∀ (z : (RamanujanSelberg.Ad k)ˣ) g, F (RamanujanSelberg.blockScalarDiagonal N z * g) = F g)
    (h : RamanujanSelberg.G k N) : ∫ y in Z.D ∩ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂, F (y * h) ∂Z.μ = ∫ y in Z.D ∩ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂, F y ∂Z.μ := by
  obtain ⟨z, hz'⟩ := ex_central (k := k) hN (ab_pos hN h)
  set h' := h * (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N)⁻¹
  have hab : ArtinGalois.SliceCentralCharacter.ab h' = 1 := by
    rw [ab_mul hN, ab_inv hN, hz', mul_inv_cancel₀ (ab_pos hN h).ne']
  have e1 : ∀ y, F (y * h) = F (y * h') := fun y => by
    have : y * h = RamanujanSelberg.blockScalarDiagonal N z * (y * h') := by
      rw [adelicScalar_mul_comm, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [this, hz]
  simp_rw [e1]
  have sm := measurableSet_slab₃ (k := k) hN
  have hsl : ∀ y, y * h' ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ y ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N)) := fun y => by
    show (1 ≤ ArtinGalois.SliceCentralCharacter.ab (y * h') ∧ ArtinGalois.SliceCentralCharacter.ab (y * h') ≤ 2) ↔ (1 ≤ ArtinGalois.SliceCentralCharacter.ab y ∧ ArtinGalois.SliceCentralCharacter.ab y ≤ 2)
    rw [ab_mul hN, hab, mul_one]
  have e2 : ∀ y, ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂.indicator (fun y => F (y * h')) y = ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂.indicator F (y * h') :=
    fun y => by
      by_cases hy : y ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N))
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hsl y).2 hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy ((hsl y).1 h))]
  rw [← setIntegral_indicator sm, ← setIntegral_indicator sm]
  simp_rw [e2]
  refine integral_rightTranslate_eq_of_rational_invariant Z (fun a g => ?_) h'
  have hs : a.1 * g ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ g ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
    show (1 ≤ ArtinGalois.SliceCentralCharacter.ab (a.1 * g) ∧ ArtinGalois.SliceCentralCharacter.ab (a.1 * g) ≤ 2) ↔ (1 ≤ ArtinGalois.SliceCentralCharacter.ab g ∧ ArtinGalois.SliceCentralCharacter.ab g ≤ 2)
    rw [ab_mul hN, absDet_rational_eq_one hN, one_mul]
  by_cases hg : g ∈ (ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.determinantSlab₂ : Set (RamanujanSelberg.G k N))
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hs.2 hg), hF]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun h => hg (hs.1 h))]
end ab

end ArtinGaloisProofs.PeterssonFiniteVolume₂
