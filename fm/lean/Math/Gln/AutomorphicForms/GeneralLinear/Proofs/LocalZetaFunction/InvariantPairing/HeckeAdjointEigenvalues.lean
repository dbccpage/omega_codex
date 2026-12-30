import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.Generators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingUnitarity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.SphericalHeckeTranslates

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem heckeOperator_conj (ϖ : (v.adicCompletion k)ˣ) (j : ℕ) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) :
    NormalisedHeckeOperator₂ v ϖ j (fun x => conj (θ x)) g = conj (NormalisedHeckeOperator₂ v ϖ j θ g) := by
  unfold NormalisedHeckeOperator₂
  rw [map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  congr 1
  have e1 : ∀ {α : Sort _} (f : α → ℂ), conj (∑ᶠ i, f i) = ∑ᶠ i, conj (f i) := fun f => (starRingAut : ℂ ≃+* ℂ).toAddEquiv.map_finsum f
  have e2 : ∀ {α : Prop} (f : α → ℂ), conj (∑ᶠ i, f i) = ∑ᶠ i, conj (f i) := fun f => (starRingAut : ℂ ≃+* ℂ).toAddEquiv.map_finsum f
  rw [e1]; simp only [e2]

theorem heckeOperator_top (ϖ : (v.adicCompletion k)ˣ) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightSpherical v θ) (g : GL (Fin n) (v.adicCompletion k)) :
    NormalisedHeckeOperator₂ v ϖ n θ g = θ (g * blockScalarDiagonal n ϖ) := by
  have := hs_cen (v := v) (z := blockScalarDiagonal n ϖ) (fun x => scalarMatrix_mul_comm₃ ϖ x) (θ := θ) hθ g
  unfold DoubleCosetSum₃ at this
  unfold NormalisedHeckeOperator₂
  rw [this]; simp

theorem loc {ϖ : (v.adicCompletion k)ˣ} {𝔥} (hk : IsHeckeRealisation₂ (n := n) v ϖ 𝔥) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightSpherical v θ) (e : ℕ → ℂ)
    (he : ∀ j ≤ n, NormalisedHeckeOperator₂ v ϖ j θ = e j • θ) (hn : e n ≠ 0) (j : ℕ) (hj : j ≤ n) (g : GL (Fin n) (v.adicCompletion k)) :
    ((𝔥 (MvPolynomial.X j)).sum fun y c => c * θ (g * y)) = e j * θ g ∧
    ((𝔥 (MvPolynomial.X j)).sum fun y c => conj c * θ (g * y⁻¹)) = e (n - j) / e n * θ g := by
  constructor
  · have := congrFun ((hk.gen j hj θ hθ).trans (he j hj)) g
    simpa [act] using this
  have hθ' : IsRightSpherical v (fun x => conj (θ x)) := fun x hx g => by simp only [hθ x hx g]
  have hd : dl n (MvPolynomial.X j) = MvPolynomial.X (n - j) * MvPolynomial.X (n + 1) := by
    simp [dl, show j ≠ n + 1 by omega]
  have hz : ∀ g, θ (g * (blockScalarDiagonal n ϖ)⁻¹) = (e n)⁻¹ * θ g := by
    intro g
    have h1 := congrFun (he n le_rfl) (g * (blockScalarDiagonal n ϖ)⁻¹)
    rw [heckeOperator_top ϖ hθ] at h1
    simp only [inv_mul_cancel_right, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]; field_simp
  have h1 := congrFun (hk.adj (MvPolynomial.X j) _ hθ') g
  rw [act_mapDomain₃, hd, hk.mul _ _ _ hθ', hk.inv _ hθ'] at h1
  have h2 : (fun g => conj (θ (g * (blockScalarDiagonal n ϖ)⁻¹))) = conj (e n)⁻¹ • fun x => conj (θ x) := by
    funext g; simp [hz g]
  rw [h2, act_smul', hk.gen _ (Nat.sub_le n j) _ hθ'] at h1
  simp only [Pi.smul_apply, smul_eq_mul, heckeOperator_conj, he _ (Nat.sub_le n j)] at h1
  have h3 := congrArg conj h1
  simp only [Finsupp.sum, map_sum, map_mul, Complex.conj_conj] at h3
  simp only [Finsupp.sum]
  rw [h3]; field_simp

end GeneralLinearForms.Proofs₂.InvariantPairingUnitarity
