import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.CentreTimesCompact
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unif_ratio {ϖ ϖ' : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ') :
    ∃ w : x.v.adicCompletionIntegers x.F, (ϖ : x.K) = ϖ' * w := by
  have hne : (ϖ' : x.K) ≠ 0 := ϖ'.ne_zero
  refine ⟨⟨ϖ * (ϖ' : x.K)⁻¹, ?_⟩, ?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀]
    unfold RamanujanSelberg.Unif at h h'
    rw [h, h', mul_inv_cancel₀ (by simp)]
  · show (ϖ : x.K) = ϖ' * (ϖ * (ϖ' : x.K)⁻¹)
    field_simp

theorem unif_mem (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : (ϖ : x.K) ∈ x.v.adicCompletionIntegers x.F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]; unfold RamanujanSelberg.Unif at h; rw [h]
  exact le_of_lt (by decide)

theorem unif_res (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) :
    IsLocalRing.residue (x.v.adicCompletionIntegers x.F) ⟨ϖ, unif_mem ϖ h⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  unfold RamanujanSelberg.Unif at h; show ¬ Valued.v (ϖ : x.K) = 1
  rw [h]; decide

theorem res_zero_div (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) (y : x.v.adicCompletionIntegers x.F)
    (hy : IsLocalRing.residue _ y = 0) : ∃ y' : x.v.adicCompletionIntegers x.F, (y : x.K) = ϖ * y' := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hy
  have hle : Valued.v (y : x.K) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 y.2
  have hlt : Valued.v (y : x.K) < 1 := lt_of_le_of_ne hle hy
  have hle' : Valued.v (y : x.K) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v (y : x.K) = 0
    · rw [h0]; exact zero_le
    · rw [← WithZero.exp_log h0] at hlt ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      rw [WithZero.exp_le_exp]; omega
  have hne : (ϖ : x.K) ≠ 0 := ϖ.ne_zero
  refine ⟨⟨(y : x.K) * (ϖ : x.K)⁻¹, ?_⟩, ?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀]
    unfold RamanujanSelberg.Unif at h; rw [h]
    calc Valued.v (y : x.K) * (WithZero.exp (-1 : ℤ))⁻¹ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ (by simp)
  · show (y : x.K) = ϖ * ((y : x.K) * (ϖ : x.K)⁻¹)
    field_simp

theorem conj_mem_maximalCompact_and_levelCongruence {ϖ : x.Kˣ} {e : ℕ} {k u : x.G n} (hk : k ∈ IntegralPointsGL x n) (hu : u ∈ IntegralPointsGL x n) {X : IntegralLocalMatrix x n}
    (hX : InCongruenceSubgroup₂ ϖ e X u) : k⁻¹ * u * k ∈ IntegralPointsGL x n ∧ ∃ X' : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ e X' (k⁻¹ * u * k) := by
  refine ⟨mul_mem_maximalCompact (mul_mem_maximalCompact (inv_mem_maximalCompact hk) hu) hk, ?_⟩
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := (mem_maximalCompact_iff_integral_and_inv_integral k).1 hk
  refine ⟨B * X * A, ?_⟩
  unfold InCongruenceSubgroup₂ at *
  have hBA : (k⁻¹).val * k.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Units.val_mul, Units.val_mul, hX, map_coe, map_coe, Matrix.map_mul, Matrix.map_mul, ← map_coe, ← map_coe,
    ← map_coe, ← hA, ← hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hBA, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

theorem exists_maximalCompact_conj_eq {g u : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) :
    ∃ k, k ∈ IntegralPointsGL x n ∧ g⁻¹ * u * g = k⁻¹ * u * k := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  refine ⟨k, hk, ?_⟩
  have hc := centralElement_commute₂ (n := n) z u
  have : (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * u * RamanujanSelberg.blockScalarDiagonal n z = u := by rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [_root_.mul_inv_rev, show k⁻¹ * (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * u * (RamanujanSelberg.blockScalarDiagonal n z * k) =
    k⁻¹ * ((RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * u * RamanujanSelberg.blockScalarDiagonal n z) * k by simp only [mul_assoc], this]

end ArtinGaloisProofs.a5_e1f
