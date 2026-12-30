import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.IntegrandEnds

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability

theorem main : ArchimedeanModels.MellinZetaFunctionalEquation → ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → InfinitePlacesFunctionalEquation := by
  intro hzz hkl hch 𝕜 _ _ _ μ ι _ n L m hμ hm ⟨C, hC⟩ hGG
  have hH : μ.IsAddHaarMeasure := hμ.1
  have hH' : (muM μ n n).IsAddHaarMeasure := haar μ
  choose σ₀ hσ using fun i => hzz 𝕜 μ n _ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i) m hμ.1 (hGG i).1
  obtain ⟨c, hc, hk⟩ := hkl 𝕜 μ hμ.1
  refine ⟨∑ i, |σ₀ i| + ((n : ℝ) + 1) / 2, fun Ψ hΨ s hs => ?_⟩
  have hsum : 0 ≤ ∑ i, |σ₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs1 : ∀ i, s.re < -σ₀ i := by
    intro i
    have h1 : |σ₀ i| ≤ ∑ i, |σ₀ i| := Finset.single_le_sum (f := fun i => |σ₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (σ₀ i)
    linarith
  obtain ⟨k₀, hk0, hM⟩ := k0_ex hch μ ((0, s) : CharacterEntry)
  have hloc : ∀ i g, GaussianGammaProductLeft 𝕜 (L i) s * GodementJacquetIntegralLeft μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i) m (Ψ i) (0, s) g =
      GaussianGammaProductRight 𝕜 (L i) s * GodementJacquetIntegralRight μ (MonoidHom.mulSingle (fun _ : ι => GL (Fin n) 𝕜) i) m (MatrixFourierTransform₂ μ (Ψ i)) (0, s) g := by
    intro i g
    obtain ⟨kd1, kd2, hmel, -⟩ := hk 0 k₀ hk0 (L i)
    have h := hσ i _ _ kd1 kd2 ((hGG i).2 0 k₀ hk0) (Ψ i) (0, s) g (Or.inl ⟨hΨ i, hs1 i⟩)
    rw [(hmel s).1, (hmel s).2] at h
    have e0 : ((L i : Multiset CharacterEntry).map (· + ((0 : ℤ), (0 : ℂ)))) = L i := by
      have : (fun x : CharacterEntry => x + ((0 : ℤ), (0 : ℂ))) = id := funext fun x => by simp
      rw [this, Multiset.map_id]
    rw [e0] at h
    have hcc : c ^ (L i).length * UnitsMellinTransform μ k₀ (0, s) ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) hM
    apply mul_left_cancel₀ hcc
    linear_combination h
  have T := turn (muM μ n n) m hm C hC (fun i => aE (Ψ i) (s - ((n : ℂ) + 1) / 2)) (fun i => aE (MatrixFourierTransform₂ μ (Ψ i)) (1 - s - ((n : ℂ) + 1) / 2))
    (fun i => integrable_aE_of_compact_support μ (Ψ i) (hΨ i) _) (fun i => integrable_aE_fourier_of_one_le_re μ (Ψ i) _ (by
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
      linarith))
    (fun i => GaussianGammaProductLeft 𝕜 (L i) s) (fun i => GaussianGammaProductRight 𝕜 (L i) s) (fun i g => by rw [← local_zeta_eq_integral_extend_zero, ← ZR_eq_integral_aE]; exact hloc i g)
  have z1 : ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) m s = ∫ X, PlaceByPlaceIntegrand m (fun i => aE (Ψ i) (s - ((n : ℂ) + 1) / 2)) (fun i => aE (MatrixFourierTransform₂ μ (Ψ i)) (1 - s - ((n : ℂ) + 1) / 2)) ∅ X
      ∂(Measure.pi fun _ => muM μ n n) := by
    unfold ArchimedeanZetaIntegral₃
    exact integral_congr_ae (Eventually.of_forall fun X => ZIi_eq_FF_empty _ m s _ X)
  have z2 : ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => m x⁻¹) (1 - s) = ∫ X, PlaceByPlaceIntegrand m (fun i => aE (Ψ i) (s - ((n : ℂ) + 1) / 2))
      (fun i => aE (MatrixFourierTransform₂ μ (Ψ i)) (1 - s - ((n : ℂ) + 1) / 2)) Finset.univ X ∂(Measure.pi fun _ => muM μ n n) := by
    unfold ArchimedeanZetaIntegral₃
    exact integral_congr_ae (Eventually.of_forall fun X => ZIi_inv_eq_FF_univ _ m s _ X)
  rw [z1, z2]
  exact T

end GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
