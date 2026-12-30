import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.SimpleRootBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.ZetaIntegrals.InverseTransposeDual
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement (invTranspose_mul₁₁ tinv_apply_eq_inv_transpose)
open GeneralLinearForms.Proofs₂.InverseTranspose₂ (inverseTranspose_jFin inverseTranspose_mem_maximalCompact₂)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (scalarMatrix_commute_left)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem rho_mem_maximalCompact (B : St_base) (u : Pl k) (κ : GL (Fin m) (u.adicCompletion k)) (hκ : κ ∈ KO u m) : rho κ ∈ KO u (m + 1) :=
  mul_mem (mul_mem (GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.longestElement_mem_maximalCompact (B.cmp k (m + 1))) (inverseTranspose_mem_maximalCompact₂ B.cmp (GeneralLinearForms.Proofs₂.TorusLaurentExpansion.upperLeftEmbedding_mem_maximalCompact B.cmp B.mat u hκ))) (GeneralLinearForms.Proofs₂.SphericalHeckeTranslates.longestElement_mem_maximalCompact (B.cmp k (m + 1)))

section
variable {R : Type} [CommRing R]
theorem transposeInverse_one : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by show ((1 : GL (Fin n) R).inv)ᵀ = 1; simp)
theorem transposeInverse_map_inv (a : GL (Fin n) R) : transposeInverse₃ a⁻¹ = (transposeInverse₃ a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← invTranspose_mul₁₁, inv_mul_cancel, transposeInverse_one]
theorem transposeInverse_partialScalar_inv (j : ℕ) (x : Rˣ) : transposeInverse₃ ((blockScalarDiagonal j x : GL (Fin n) R)⁻¹) = blockScalarDiagonal j x := by
  apply Units.ext
  show (((blockScalarDiagonal j x : GL (Fin n) R)⁻¹).inv)ᵀ = _
  show ((blockScalarDiagonal j x : GL (Fin n) R).val)ᵀ = _
  simp [blockScalarDiagonal]
theorem tinv_conj_dia_inv (κ : GL (Fin n) R) (j : ℕ) (x : Rˣ) : transposeInverse₃ (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ) = (transposeInverse₃ κ)⁻¹ * blockScalarDiagonal j x * transposeInverse₃ κ := by
  rw [invTranspose_mul₁₁, invTranspose_mul₁₁, transposeInverse_map_inv, transposeInverse_partialScalar_inv]
end

theorem mul_mul_mul_conj_eq {H : Type} [Group H] (y d κ e : H) : y * d * κ * (κ⁻¹ * e * κ) = y * d * e * κ := by group
theorem mul_rearrange_of_commute {H : Type} [Group H] (y d e z g : H) (hz : z * g = g * z) : y * d * (e * z) * g = y * (d * e * g * z) := by
  simp only [mul_assoc, hz]
theorem mul_inv_mul_cancel_left₂ {H : Type} [Group H] (a q : H) : a * (a⁻¹ * q) = q := by group

theorem termA (B : St_base) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M : (Ad k)ˣ} {Λ : G k (m + 1) → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (hL : Lev S M Λ) (ε₀ : ℝ) (hε : ε₀ ≤ ‖pv u M.val‖)
    (i : ℕ) (t' : Fin (m + 1) → (u.adicCompletion k)ˣ) (x : (u.adicCompletion k)ˣ) (g₀ : GL (Fin (m + 1)) (u.adicCompletion k))
    (J : ∀ W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ, (∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * W g) →
      (∀ x ∈ KO u (m + 1), (∀ a b, ‖(x.val - 1) a b‖ ≤ ε₀) → ∀ g, W (g * x) = W g) → W (dg t' * blockScalarDiagonal i x⁻¹ * g₀) = W (dg t' * g₀))
    (hx : (blockScalarDiagonal (m + 1) x : GL (Fin (m + 1)) (u.adicCompletion k)) ∈ KO u (m + 1)) (hx' : ∀ a b, ‖((blockScalarDiagonal (m + 1) x : GL (Fin (m + 1)) (u.adicCompletion k)).val - 1) a b‖ ≤ ε₀)
    (y' : GL (Fin (m + 1)) (u.adicCompletion k)) (hy : Uni y') (q : G k (m + 1)) (hq : gv u q = 1) :
    Λ (finitePlaceEmbedding u (y' * dg t' * (blockScalarDiagonal i x⁻¹ * blockScalarDiagonal (m + 1) x) * g₀) * q) = Λ (finitePlaceEmbedding u (y' * dg t' * g₀) * q) := by
  have hb := B.bas k
  have hc := B.cmp k (m + 1)
  have e1 : y' * dg t' * (blockScalarDiagonal i x⁻¹ * blockScalarDiagonal (m + 1) x) * g₀ = y' * (dg t' * blockScalarDiagonal i x⁻¹ * g₀ * blockScalarDiagonal (m + 1) x) := by
    exact mul_rearrange_of_commute _ _ _ _ _ (scalarMatrix_commute_left x g₀)
  rw [e1, W1 hb hc B.mat hu hT q _ _ hy, W2 hc hu hL q hq _ _ hx (fun a b => (hx' a b).trans hε), mul_assoc y', W1 hb hc B.mat hu hT q _ _ hy]
  have j : Λ (finitePlaceEmbedding u (dg t' * blockScalarDiagonal i x⁻¹ * g₀) * q) = Λ (finitePlaceEmbedding u (dg t' * g₀) * q) := J (fun b => Λ (finitePlaceEmbedding u b * q)) (fun y g h => W1 hb hc B.mat hu hT q y g h) (fun x h1 h2 g => W2 hc hu hL q hq g x h1 fun a b => (h2 a b).trans hε)
  rw [j]

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
