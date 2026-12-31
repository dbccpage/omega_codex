import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.InverseTranspose

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetSum₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalHecke

theorem transposeInv_map_mul {R : Type} [CommRing R] {n : ℕ} (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h :=
  Units.ext (transpose_mul _ _)
theorem transposeInv_involutive {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g :=
  Units.ext (transpose_transpose _)

theorem main : AdelicAnalysis.St_cmp → GammaMultiplicativity.DualSatakeParametersInverse → SphericalZetaIntegral.TamagawaSumSpherical → St_q3 → St_bij → St_sum := by
  intro _ hmir htam hq3 hbij n p k v Ψ a g hp hq hS h0
  obtain ⟨⟨ϖ, -, hϖ⟩, -⟩ := hq3 v p hp hq
  obtain ⟨hc, hK, hH⟩ := hmir ℚ n v Ψ a hS h0
  set W : GL (Fin n) (v.adicCompletion ℚ) → ℂ := fun x => (Ψ ∘ transposeInverse₃) (transposeInverse₃ g * finitePlaceEmbedding v x) with hW
  have hWK : ∀ x ∈ KO v n, ∀ y, W (y * x) = W y := by
    intro x hx y
    simp only [hW, map_mul, ← mul_assoc]
    exact hK x hx _
  have hSph : SpinorDefinitions.Sph ϖ (a.map (·⁻¹)) W := by
    refine ⟨hWK, fun i hi y => ?_⟩
    have := hH ϖ hϖ i hi (transposeInverse₃ g * finitePlaceEmbedding v y)
    simp only [hecke] at this
    simp only [hW, map_mul, ← mul_assoc]
    exact this
  have hpr : (a.map (·⁻¹)).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff]
    intro h
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    rw [inv_eq_zero] at hz0
    exact h0 (hz0 ▸ hz)
  have hT := htam ℚ v n ϖ _ W hϖ hc hpr hSph k 1
  have hW1 : W 1 = Ψ g := by simp [hW, transposeInv_involutive]
  rw [hW1, hq] at hT
  rw [← hT, ← finsum_mem_coe_finset]
  apply finsum_mem_eq_of_bijOn _ (hbij n p k v hp hq)
  intro C _
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (transposeInverse₃ (natMatrixToGL (v.adicCompletion ℚ) C)⁻¹)
  rw [one_mul, hκ, hWK _ κ.2]
  simp only [hW, Function.comp, transposeInv_map_mul, transposeInv_involutive, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.tinv_jFin_eq_jFin_tinv]

end GeneralLinearForms.Proofs₂.HeckeCosetSum₂
