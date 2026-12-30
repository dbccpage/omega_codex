import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

def L {l : ℕ} (ξ : Fin l → k) : (Fin l → EE k) →ₗ[ℝ] ℝ :=
  (2 * Real.pi) • ∑ i, (Algebra.trace ℝ (EE k)) ∘ₗ (LinearMap.mulLeft ℝ (mixedEmbedding k (ξ i))) ∘ₗ (LinearMap.proj i)

theorem L_apply {l : ℕ} (ξ : Fin l → k) (x : Fin l → EE k) :
    L ξ x = 2 * Real.pi * ∑ i, Algebra.trace ℝ (EE k) (mixedEmbedding k (ξ i) * x i) := by
  simp [L, LinearMap.sum_apply]

theorem L_single {l : ℕ} (ξ : Fin l → k) (i : Fin l) (z : EE k) :
    L ξ (Pi.single i z) = 2 * Real.pi * Algebra.trace ℝ (EE k) (mixedEmbedding k (ξ i) * z) := by
  rw [L_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem tr_one : Algebra.trace ℝ (EE k) 1 ≠ 0 := by
  have := Algebra.trace_algebraMap (R := ℝ) (S := EE k) 1
  rw [map_one] at this
  rw [this, mixedEmbedding.finrank]
  have : 0 < Module.finrank ℚ k := Module.finrank_pos
  simp; omega

theorem L_inj {l : ℕ} {ξ ξ' : Fin l → k} (h : L ξ = L ξ') : ξ = ξ' := by
  funext i
  by_contra hne
  have hη : ξ i - ξ' i ≠ 0 := sub_ne_zero.2 hne
  have h1 := L_single ξ i (mixedEmbedding k (ξ i - ξ' i)⁻¹)
  have h2 := L_single ξ' i (mixedEmbedding k (ξ i - ξ' i)⁻¹)
  rw [h, h2] at h1
  have h3 := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h1
  rw [← map_mul, ← map_mul] at h3
  have h4 : Algebra.trace ℝ (EE k) (mixedEmbedding k ((ξ i - ξ' i) * (ξ i - ξ' i)⁻¹)) = 0 := by
    rw [sub_mul, map_sub, map_sub, h3, sub_self]
  rw [mul_inv_cancel₀ hη, map_one] at h4
  exact tr_one h4

theorem partialUnipotent_mono_index {R : Type} [CommRing R] {n p p' : ℕ} (h : p ≤ p') {g : GL (Fin n) R} (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow p' g :=
  fun a b ha hb => hg a b (h.trans ha) hb

theorem sup_one {R : Type} [CommRing R] {n : ℕ} (M : MatApi R n) : SymmetricFunctions.sup 0 (1 : GL (Fin n) R) = 0 := by
  have h1 : Uni (1 : GL (Fin n) R) := (M.z0 1).1.2 (M.qs 0).1
  have := M.sup 0 1 1 h1 h1
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem col_zero {R : Type} [CommRing R] {n : ℕ} (M : MatApi R n) (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  have := (M.col l 0 0).2.1
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem psi_dot (hB : St_base) {l : ℕ} (ξ : Fin l → k) (x : Fin l → EE k) :
    psi ((algebraMap k (Ad k) ∘ ξ) ⬝ᵥ (infiniteInclusion ∘ x)) = exp (L ξ x * I) := by
  have hb := hB.bas k
  have e : (algebraMap k (Ad k) ∘ ξ) ⬝ᵥ (infiniteInclusion ∘ x) = infiniteInclusion (∑ i, mixedEmbedding k (ξ i) * x i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine hb.ext _ _ ?_ fun w => ?_
    · simp only [Function.comp]; rw [map_mul, (hb.infiniteEmbeddingComponents _).1, (hb.infiniteEmbeddingComponents _).1, (hb.alg _).1]
    · simp only [Function.comp]; rw [map_mul, (hb.infiniteEmbeddingComponents _).2, (hb.infiniteEmbeddingComponents _).2, mul_zero]
  rw [e, (hB.psi k).2.2.2.2 _ fun v => by rw [(hb.infiniteEmbeddingComponents _).2]; simp, (hb.infiniteEmbeddingComponents _).1, ee, L_apply, map_sum]
  congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
