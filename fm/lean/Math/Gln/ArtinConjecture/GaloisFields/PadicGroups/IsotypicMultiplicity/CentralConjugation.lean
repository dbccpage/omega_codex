import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionFiniteResidueField
set_option autoImplicit false
noncomputable section
open scoped Classical
open IsDedekindDomain
namespace ArtinGaloisProofs.a5_e1e
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

instance rkFinite (x : LocalCorrespondence.LF) : Finite (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := by
  have : Finite (NumberField.RingOfIntegers x.F ⧸ x.v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ x.v.ne_bot
  exact IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers x.F x.v

instance matFinite (x : LocalCorrespondence.LF) (n : ℕ) : Finite (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) :=
  inferInstanceAs (Finite (Fin n → Fin n → ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x))

def cO (x : LocalCorrespondence.LF) : x.v.adicCompletionIntegers x.F →+* x.K := (x.v.adicCompletionIntegers x.F).subtype

theorem map_coe_eq_map_integerInclusion (A : IntegralLocalMatrix x n) : A.map (fun y => (y : x.K)) = A.map (cO x) := rfl

theorem norm_le_one_iff' (y : x.K) : ‖y‖ ≤ 1 ↔ y ∈ x.v.adicCompletionIntegers x.F := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff

theorem norm_integerInclusion_le_one (a : x.v.adicCompletionIntegers x.F) : ‖cO x a‖ ≤ 1 :=
  (norm_le_one_iff' _).2 a.2

theorem mem_maximalCompact_iff_exists_integral (g : x.G n) : g ∈ IntegralPointsGL x n ↔ ∃ A B : IntegralLocalMatrix x n,
    A.map (fun y => (y : x.K)) = g.val ∧ B.map (fun y => (y : x.K)) = (g⁻¹).val := by
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    refine ⟨Matrix.of fun i j => ⟨g.val i j, (norm_le_one_iff' _).1 (h1 i j)⟩,
      Matrix.of fun i j => ⟨(g⁻¹).val i j, (norm_le_one_iff' _).1 (h2 i j)⟩, ?_, ?_⟩ <;> ext i j <;> rfl
  · rintro ⟨A, B, hA, hB⟩
    have hdA : (g.val).det = cO x A.det := by rw [← hA, map_coe_eq_map_integerInclusion, RingHom.map_det]; rfl
    have hdB : ((g⁻¹).val).det = cO x B.det := by rw [← hB, map_coe_eq_map_integerInclusion, RingHom.map_det]; rfl
    have hprod : ‖(g.val).det‖ * ‖((g⁻¹).val).det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, norm_one]
    have h1 : ‖(g.val).det‖ ≤ 1 := hdA ▸ norm_integerInclusion_le_one _
    have h2 : ‖((g⁻¹).val).det‖ ≤ 1 := hdB ▸ norm_integerInclusion_le_one _
    have h1' : 0 ≤ ‖(g.val).det‖ := norm_nonneg _
    have h2' : 0 ≤ ‖((g⁻¹).val).det‖ := norm_nonneg _
    refine ⟨⟨fun i j => ?_, by nlinarith⟩, ⟨fun i j => ?_, by nlinarith⟩⟩
    · rw [← hA]; exact norm_integerInclusion_le_one (A i j)
    · rw [← hB]; exact norm_integerInclusion_le_one (B i j)

theorem one_mem_KO₂ : (1 : x.G n) ∈ IntegralPointsGL x n :=
  (mem_maximalCompact_iff_exists_integral _).2 ⟨1, 1, by rw [map_coe_eq_map_integerInclusion, Matrix.map_one _ (map_zero _) (map_one _)]; rfl,
    by rw [map_coe_eq_map_integerInclusion, Matrix.map_one _ (map_zero _) (map_one _), inv_one]; rfl⟩

theorem mul_mem_KO {g h : x.G n} (hg : g ∈ IntegralPointsGL x n) (hh : h ∈ IntegralPointsGL x n) : g * h ∈ IntegralPointsGL x n := by
  obtain ⟨A, B, hA, hB⟩ := (mem_maximalCompact_iff_exists_integral _).1 hg
  obtain ⟨A', B', hA', hB'⟩ := (mem_maximalCompact_iff_exists_integral _).1 hh
  refine (mem_maximalCompact_iff_exists_integral _).2 ⟨A * A', B' * B, ?_, ?_⟩
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hA, hA', Units.val_mul]
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hB, hB', mul_inv_rev, Units.val_mul]

theorem inv_mem_KO {g : x.G n} (hg : g ∈ IntegralPointsGL x n) : g⁻¹ ∈ IntegralPointsGL x n := by
  obtain ⟨A, B, hA, hB⟩ := (mem_maximalCompact_iff_exists_integral _).1 hg
  exact (mem_maximalCompact_iff_exists_integral _).2 ⟨B, A, hB, by rw [inv_inv]; exact hA⟩

theorem centralElement_val₂ (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • (1 : Matrix (Fin n) (Fin n) x.K) := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.one_apply]

theorem centralElement_mul_comm (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  ext : 1
  rw [Units.val_mul, Units.val_mul, centralElement_val₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem scalarMatrix_mul_scalarMatrix (z z' : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) * RamanujanSelberg.blockScalarDiagonal n z' = RamanujanSelberg.blockScalarDiagonal n (z * z') := by
  ext : 1
  rw [Units.val_mul, centralElement_val₂, centralElement_val₂, centralElement_val₂, Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.val_mul]

theorem scalarElement_one_eq_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
  ext : 1
  rw [centralElement_val₂, Units.val_one, one_smul, Units.val_one]

theorem inv_scalarMatrix (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n)⁻¹ = RamanujanSelberg.blockScalarDiagonal n z⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, scalarMatrix_mul_scalarMatrix, mul_inv_cancel, scalarElement_one_eq_one]

theorem mem_ZK_of_mem_KO {k : x.G n} (hk : k ∈ IntegralPointsGL x n) : k ∈ CenterMulIntegralPoints x n := ⟨1, k, hk, by rw [scalarElement_one_eq_one, one_mul]⟩

theorem mul_mem_ZK {g h : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hh : h ∈ CenterMulIntegralPoints x n) : g * h ∈ CenterMulIntegralPoints x n := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  obtain ⟨z', k', hk', rfl⟩ := hh
  refine ⟨z * z', k * k', mul_mem_KO hk hk', ?_⟩
  rw [← scalarMatrix_mul_scalarMatrix, mul_assoc, ← mul_assoc k, ← centralElement_mul_comm z' k, mul_assoc, mul_assoc]

theorem inv_mem_ZK {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) : g⁻¹ ∈ CenterMulIntegralPoints x n := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  refine ⟨z⁻¹, k⁻¹, inv_mem_KO hk, ?_⟩
  rw [mul_inv_rev, inv_scalarMatrix, centralElement_mul_comm]

theorem mem_ZK_of_mul_mem_left {g h : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hgh : g * h ∈ CenterMulIntegralPoints x n) : h ∈ CenterMulIntegralPoints x n := by
  have := mul_mem_ZK (inv_mem_ZK hg) hgh
  rwa [← mul_assoc, inv_mul_cancel, one_mul] at this

theorem mem_ZK_of_mul_mem_right {g h : x.G n} (hh : h ∈ CenterMulIntegralPoints x n) (hgh : g * h ∈ CenterMulIntegralPoints x n) : g ∈ CenterMulIntegralPoints x n := by
  have := mul_mem_ZK hgh (inv_mem_ZK hh)
  rwa [mul_assoc, mul_inv_cancel, mul_one] at this

theorem conj_scalarMatrix_mul (z : x.Kˣ) (k h : x.G n) : (RamanujanSelberg.blockScalarDiagonal n z * k)⁻¹ * h * (RamanujanSelberg.blockScalarDiagonal n z * k) = k⁻¹ * h * k := by
  have hc : RamanujanSelberg.blockScalarDiagonal n z⁻¹ * h * RamanujanSelberg.blockScalarDiagonal n z = h := by
    rw [centralElement_mul_comm z⁻¹ h, mul_assoc, scalarMatrix_mul_scalarMatrix, inv_mul_cancel, scalarElement_one_eq_one, mul_one]
  rw [mul_inv_rev, inv_scalarMatrix]
  calc _ = k⁻¹ * (RamanujanSelberg.blockScalarDiagonal n z⁻¹ * h * RamanujanSelberg.blockScalarDiagonal n z) * k := by simp only [mul_assoc]
    _ = _ := by rw [hc]

end ArtinGaloisProofs.a5_e1e
