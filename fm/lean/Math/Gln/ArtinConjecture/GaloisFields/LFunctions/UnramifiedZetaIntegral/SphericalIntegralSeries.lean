import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.SeriesConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.SphericalCosetSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer LocalCorrespondence

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_maximalCompact_iff₆ {k : x.G n} : k ∈ RamanujanSelberg.KO x.v n ↔ k ∈ IntegralGLSubgroup x.v (Fin n) := SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL k

theorem int_sum (μ : Measure (x.G n)) [μ.IsMulLeftInvariant] (h1 : μ (RamanujanSelberg.KO x.v n : Set (x.G n)) = 1)
    {f : x.G n → ℂ} (hf : ∀ k ∈ RamanujanSelberg.KO x.v n, ∀ g, f (g * k) = f g) (z : ℂ)
    (hs : Summable fun i : HermiteFormIndex n x.v => ‖f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ z‖) :
    HasSum (fun i : HermiteFormIndex n x.v => f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ z)
      (∫ g, (if ∀ a b, ‖g.val a b‖ ≤ 1 then (1 : ℂ) else 0) * f g * ((‖g.val.det‖ : ℝ) : ℂ) ^ z ∂μ) := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at h1
  set Φ : x.G n → ℂ := fun g => (if ∀ a b, ‖g.val a b‖ ≤ 1 then (1 : ℂ) else 0) * f g * ((‖g.val.det‖ : ℝ) : ℂ) ^ z
    with hΦ
  let C : HermiteFormIndex n x.v → Set (x.G n) := fun i => ((hr i)⁻¹ * ·) ⁻¹' (IntegralGLSubgroup x.v (Fin n) : Set (x.G n))
  have hC : ∀ i, MeasurableSet (C i) := fun i => (integralGLSubgroup_open.preimage (continuous_const_mul _)).measurableSet
  have hμ : ∀ i, μ (C i) = 1 := fun i => by rw [← h1]; exact measure_preimage_mul μ _ _
  have hd : Pairwise (Function.onFun Disjoint C) := fun i j hij => Set.disjoint_left.2 fun g a b => hij (hermiteForm_unique (by
    simpa [C, mul_assoc] using mul_mem (show (hr i)⁻¹ * g ∈ IntegralGLSubgroup x.v (Fin n) from a)
      (inv_mem (show (hr j)⁻¹ * g ∈ IntegralGLSubgroup x.v (Fin n) from b))))
  have hval : ∀ i, ∀ g ∈ C i, Φ g = f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ z := fun i g hg => by
    have hk : (hr i)⁻¹ * g ∈ IntegralGLSubgroup x.v (Fin n) := hg
    have e : g = hr i * ((hr i)⁻¹ * g) := by group
    have hi : ∀ a b, ‖g.val a b‖ ≤ 1 := by
      rw [e, Units.val_mul]
      exact (her_hr i).int.mul (mem_integralGLSubgroup.1 hk).1
    have hdet : ‖g.val.det‖ = ‖(hr i).val.det‖ := by
      conv_lhs => rw [e]
      rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, mul_one]
    rw [hΦ]
    simp only [if_pos hi, one_mul]
    rw [hdet, e, hf _ (mem_maximalCompact_iff₆.2 hk)]
  have hint : ∀ i, IntegrableOn Φ (C i) μ := fun i =>
    (integrableOn_const (by rw [hμ]; simp)).congr_fun (fun g hg => (hval i g hg).symm) (hC i)
  have hI : ∀ i, ∫ g in C i, Φ g ∂μ = f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ z := fun i => by
    rw [setIntegral_congr_fun (hC i) (hval i), setIntegral_const, measureReal_def, hμ]; simp
  have hN : ∀ i, ∫ g in C i, ‖Φ g‖ ∂μ = ‖f (hr i) * ((‖(hr i).val.det‖ : ℝ) : ℂ) ^ z‖ := fun i => by
    rw [setIntegral_congr_fun (hC i) (fun g hg => congrArg (‖·‖) (hval i g hg)), setIntegral_const, measureReal_def,
      hμ]
    simp
  have hU : IntegrableOn Φ (⋃ i, C i) μ :=
    integrableOn_iUnion_of_summable_integral_norm hint (by simpa only [hN] using hs)
  have key := hasSum_integral_iUnion hC hd hU
  simp only [hI] at key
  have hz : ∫ g in ⋃ i, C i, Φ g ∂μ = ∫ g, Φ g ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by
    have : ¬ ∀ a b, ‖g.val a b‖ ≤ 1 := fun h => hg (Set.mem_iUnion.2 (exists_hermiteForm h))
    simp only [hΦ, if_neg this, zero_mul]
  rw [hz] at key
  exact key

end ArtinGaloisProofs.z6sph
