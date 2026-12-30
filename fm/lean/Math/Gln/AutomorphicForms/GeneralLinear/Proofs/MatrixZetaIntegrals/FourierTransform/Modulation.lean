import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem pinf_fn_eq_zero (hb : AdeleComponentProperties k) (x : Ad k) : pinf (fn x) = 0 := by
  simp [fn, map_sub, (hb.infiniteEmbeddingComponents _).1]

theorem component_finitePart (hb : AdeleComponentProperties k) (v : Pl k) (x : Ad k) : pv v (fn x) = pv v x := by
  simp [fn, map_sub, (hb.infiniteEmbeddingComponents _).2 v]

theorem infEmbedding_mul₂ (hb : AdeleComponentProperties k) (t : EE k) (z : Ad k) : infiniteInclusion t * z = infiniteInclusion (t * pinf z) :=
  hb.ext _ _ (by simp [map_mul, (hb.infiniteEmbeddingComponents _).1]) (fun v => by simp [map_mul, (hb.infiniteEmbeddingComponents _).2 v])

theorem fn_mul (hb : AdeleComponentProperties k) (a z : Ad k) : fn a * fn z = fn a * z := by
  have h : fn a * infiniteInclusion (pinf z) = 0 := by
    rw [mul_comm, infEmbedding_mul₂ hb, pinf_fn_eq_zero hb, mul_zero, map_zero]
  simp only [fn] at h ⊢
  rw [mul_sub, h, sub_zero]

theorem fn_dot (hb : AdeleComponentProperties k) {m : ℕ} (u y : Fin m → Ad k) : (fun i => fn (u i)) ⬝ᵥ y = fn (u ⬝ᵥ y) := by
  have h : ∀ i, fn (u i) * y i = u i * y i - infiniteInclusion (pinf (u i * y i)) := by
    intro i; simp only [fn]; rw [sub_mul, infEmbedding_mul₂ hb, (map_mul pinf (u i) (y i)).symm]
  simp only [dotProduct]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]
  simp only [fn, map_sum]

theorem integralAdele_congr {x y : Ad k} (h : ∀ v, pv v x = pv v y) : IsIntegralAdele₂ x ↔ IsIntegralAdele₂ y := by
  simp only [IsIntegralAdele₂, h]

theorem infComponent_inv_eq_one (N : (Ad k)ˣ) (h : pinf N.val = 1) : pinf (N⁻¹).val = 1 := by
  have := congrArg pinf N.inv_mul
  rw [map_mul, h, mul_one, map_one] at this
  exact this

theorem pinf_comp_vec_one {n : ℕ} : (pinf ∘ GeneralLinearForms.MatrixZetaIntegrals.vec (1 : Matrix (Fin n) (Fin n) (Ad k))) = GeneralLinearForms.MatrixZetaIntegrals.vec 1 := by
  funext i
  simp only [Function.comp, GeneralLinearForms.MatrixZetaIntegrals.vec, Matrix.one_apply]
  split_ifs <;> simp

theorem psi_zero (hψ : (∀ x y : Ad k, psi (x + y) = psi x * psi y) ∧ (∀ x : Ad k, ‖psi x‖ = 1) ∧
    Continuous (psi (k := k)) ∧ (∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1) ∧ ∀ x : Ad k, IsIntegralAdele₂ x → psi x = ee (pinf x)) :
    psi (0 : Ad k) = 1 := by
  simpa using hψ.2.2.2.1 0

theorem ft_modulation_eq_shift [AdeleTopologyProperties k] {m : ℕ} (hadd : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (c0 : ℂ) (F : (Fin m → Ad k) → ℂ)
    (w y : Fin m → Ad k) : ft (fun x => c0 * F x * conj (psi (x ⬝ᵥ w))) y = c0 * ft F (y + w) := by
  simp only [ft]
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [dotProduct_add, hadd, map_mul]
  ring

end GeneralLinearForms.Proofs₂.MatrixZetaFourierTransform
