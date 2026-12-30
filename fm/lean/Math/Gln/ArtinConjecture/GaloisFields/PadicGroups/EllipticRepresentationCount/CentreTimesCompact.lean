import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev cO (x : LocalCorrespondence.LF) : x.v.adicCompletionIntegers x.F →+* x.K := (x.v.adicCompletionIntegers x.F).subtype

theorem mem_O (a : x.K) : a ∈ x.v.adicCompletionIntegers x.F ↔ ‖a‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

theorem norm_coe_le (y : x.v.adicCompletionIntegers x.F) : ‖(y : x.K)‖ ≤ 1 := (mem_O _).1 y.2

theorem map_coe (A : IntegralLocalMatrix x n) : A.map (fun y => (y : x.K)) = A.map (cO x) := rfl

theorem int_of_norm (g : Matrix (Fin n) (Fin n) x.K) (h : ∀ i j, ‖g i j‖ ≤ 1) :
    ∃ A : IntegralLocalMatrix x n, g = A.map (fun y => (y : x.K)) :=
  ⟨Matrix.of fun i j => ⟨g i j, (mem_O _).2 (h i j)⟩, by ext i j; rfl⟩

theorem det_norm_le (A : IntegralLocalMatrix x n) : ‖(A.map (fun y => (y : x.K))).det‖ ≤ 1 := by
  rw [map_coe, show A.map (cO x) = (cO x).mapMatrix A from rfl, ← RingHom.map_det]; exact norm_coe_le _

theorem mem_maximalCompact_iff_integral_and_inv_integral (g : x.G n) : g ∈ IntegralPointsGL x n ↔
    (∃ A : IntegralLocalMatrix x n, g.val = A.map (fun y => (y : x.K))) ∧ ∃ B : IntegralLocalMatrix x n, (g⁻¹).val = B.map (fun y => (y : x.K)) := by
  constructor
  · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
    exact ⟨int_of_norm _ h1, int_of_norm _ h2⟩
  · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    have hd1 : ‖g.val.det‖ ≤ 1 := hA ▸ det_norm_le A
    have hd2 : ‖(g⁻¹).val.det‖ ≤ 1 := hB ▸ det_norm_le B
    have hp : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
    have e1 : ‖g.val.det‖ = 1 := by nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]
    have e2 : ‖(g⁻¹).val.det‖ = 1 := by nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]
    refine ⟨⟨fun i j => ?_, e1⟩, ⟨fun i j => ?_, e2⟩⟩
    · rw [hA]; exact norm_coe_le _
    · rw [hB]; exact norm_coe_le _

theorem mul_mem_maximalCompact {g h : x.G n} (hg : g ∈ IntegralPointsGL x n) (hh : h ∈ IntegralPointsGL x n) : g * h ∈ IntegralPointsGL x n := by
  rw [mem_maximalCompact_iff_integral_and_inv_integral] at *
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hg
  obtain ⟨⟨A', hA'⟩, ⟨B', hB'⟩⟩ := hh
  refine ⟨⟨A * A', ?_⟩, ⟨B' * B, ?_⟩⟩
  · rw [Units.val_mul, hA, hA', map_coe, map_coe, map_coe, Matrix.map_mul]
  · rw [_root_.mul_inv_rev, Units.val_mul, hB, hB', map_coe, map_coe, map_coe, Matrix.map_mul]

theorem inv_mem_maximalCompact {g : x.G n} (hg : g ∈ IntegralPointsGL x n) : g⁻¹ ∈ IntegralPointsGL x n := by
  rw [mem_maximalCompact_iff_integral_and_inv_integral] at *
  obtain ⟨h1, h2⟩ := hg
  exact ⟨h2, by rw [inv_inv]; exact h1⟩

theorem one_mem_maximalCompact : (1 : x.G n) ∈ IntegralPointsGL x n := by
  rw [mem_maximalCompact_iff_integral_and_inv_integral]
  exact ⟨⟨1, by rw [map_coe, Matrix.map_one _ (map_zero _) (map_one _)]; rfl⟩,
    ⟨1, by rw [inv_one, map_coe, Matrix.map_one _ (map_zero _) (map_one _)]; rfl⟩⟩

theorem centralElement_val_eq_smul_one (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • (1 : Matrix (Fin n) (Fin n) x.K) := by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, Matrix.one_apply]

theorem centralElement_commute₂ (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  ext1; rw [Units.val_mul, Units.val_mul, centralElement_val_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem centralElement_mul₂ (a b : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n (a * b) : x.G n) = RamanujanSelberg.blockScalarDiagonal n a * RamanujanSelberg.blockScalarDiagonal n b := by
  ext1; rw [Units.val_mul, centralElement_val_eq_smul_one, centralElement_val_eq_smul_one, centralElement_val_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    Units.val_mul]

theorem centralElement_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
  ext1; rw [centralElement_val_eq_smul_one]; simp

theorem scalarMatrix_mem_maximalCompact (w : x.Kˣ) (hw : ‖(w : x.K)‖ = 1) : (RamanujanSelberg.blockScalarDiagonal n w : x.G n) ∈ IntegralPointsGL x n := by
  have hw' : ‖((w⁻¹ : x.Kˣ) : x.K)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, hw, inv_one]
  rw [mem_maximalCompact_iff_integral_and_inv_integral]
  refine ⟨⟨(⟨w, (mem_O _).2 hw.le⟩ : x.v.adicCompletionIntegers x.F) • 1, ?_⟩,
    ⟨(⟨(w⁻¹ : x.Kˣ), (mem_O _).2 hw'.le⟩ : x.v.adicCompletionIntegers x.F) • 1, ?_⟩⟩
  · rw [centralElement_val_eq_smul_one]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · have : (RamanujanSelberg.blockScalarDiagonal n w : x.G n)⁻¹ = RamanujanSelberg.blockScalarDiagonal n w⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, ← centralElement_mul₂, mul_inv_cancel, centralElement_one]
    rw [this, centralElement_val_eq_smul_one]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]

theorem mem_centreCompact_of_mem_maximalCompact {k : x.G n} (hk : k ∈ IntegralPointsGL x n) : k ∈ CenterMulIntegralPoints x n := ⟨1, k, hk, by rw [centralElement_one, one_mul]⟩

theorem scalarMatrix_mem_centreCompact (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) ∈ CenterMulIntegralPoints x n := ⟨z, 1, one_mem_maximalCompact, by rw [mul_one]⟩

theorem one_mem_centreCompact : (1 : x.G n) ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_maximalCompact one_mem_maximalCompact

theorem mul_mem_centreCompact_of_mem {g h : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hh : h ∈ CenterMulIntegralPoints x n) : g * h ∈ CenterMulIntegralPoints x n := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  obtain ⟨z', k', hk', rfl⟩ := hh
  refine ⟨z * z', k * k', mul_mem_maximalCompact hk hk', ?_⟩
  rw [centralElement_mul₂, mul_assoc, ← mul_assoc k, ← centralElement_commute₂ z' k]; simp only [mul_assoc]

end ArtinGaloisProofs.a5_e1f
