import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.TermInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UnitEntryDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorCentre
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.HeckeTermInvariance

theorem embedding_scalar_eq_scalar {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (n : ℕ) (z : Aˣ) : ∃ t : Bˣ, (emb ι (blockScalarDiagonal n z) : GL (Fin n) B) = blockScalarDiagonal n t := by
  have key : ∀ a b : A, a + b + a * b = 0 → (1 + ι a) * (1 + ι b) = 1 := fun a b h => by
    have : (1 + ι a) * (1 + ι b) = 1 + ι (a + b + a * b) := by rw [map_add, map_add, map_mul]; ring
    rw [this, h, map_zero, add_zero]
  refine ⟨⟨1 + ι (z.val - 1), 1 + ι (z.inv - 1), key _ _ ?_, key _ _ ?_⟩, ?_⟩
  · have := z.val_inv; linear_combination this
  · have := z.val_inv; linear_combination this
  · refine Units.ext (Matrix.ext fun a b => ?_)
    show (1 + ((blockScalarDiagonal n z : GL (Fin n) A).val - 1).map ι) a b = (blockScalarDiagonal n _ : GL (Fin n) B).val a b
    simp only [blockScalarDiagonal, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, a.isLt, if_true]
    by_cases h : a = b
    · simp [h]
    · simp [h]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → SeriesCentralEigenfunction := by
  intro _ k _ _ m X hB z
  obtain ⟨t, ht⟩ : ∃ t : (Ad k)ˣ, (finitePlaceEmbedding X.v (blockScalarDiagonal (m + 1) z) : G k (m + 1)) = blockScalarDiagonal (m + 1) t := embedding_scalar_eq_scalar _ _ z
  obtain ⟨w, hw⟩ := hB.cen t
  have cm : ∀ g : G k (m + 1), g * blockScalarDiagonal (m + 1) t = blockScalarDiagonal (m + 1) t * g := fun g => (UnitEntryDecomposition.scalarMatrix_succ_mul_comm t g).symm
  refine ⟨w, fun g => ?_⟩
  rw [ht]
  have hs : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → G k (m + 1) → ℂ), (∀ i, c i ≠ 0 → ∀ g, F i (g * blockScalarDiagonal (m + 1) t) = w * F i g) →
      ∀ g, (∑ i, c i * F i (g * blockScalarDiagonal (m + 1) t)) = w * ∑ i, c i * F i g := fun n c F h g => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : c i = 0
    · rw [hc]; ring
    · rw [h i hc]; ring
  have h1 : ∀ i F, (∀ g, F (g * blockScalarDiagonal (m + 1) t) = w * F g) → ∀ g, ep X.v X.ϖ i F (g * blockScalarDiagonal (m + 1) t) = w * ep X.v X.ϖ i F g := fun i F hF g => by
    unfold ep hecke
    rw [mul_left_comm]
    congr 1
    conv_rhs => rw [← smul_eq_mul, smul_finsum]
    refine finsum_congr fun h => ?_
    rw [smul_finsum]
    refine finsum_congr fun _ => ?_
    simp only [one_mul, smul_eq_mul]
    rw [mul_assoc, ← cm, ← mul_assoc, hF]
  unfold Dat.A
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by
    rw [hp_inv _ (fun F => ∀ g, F (g * blockScalarDiagonal (m + 1) t) = w * F g) h1 hs m j X.Φ (fun g => by rw [cm, hw]) g]; ring

end GeneralLinearForms.Proofs₂.LocalEigenvectorCentre
