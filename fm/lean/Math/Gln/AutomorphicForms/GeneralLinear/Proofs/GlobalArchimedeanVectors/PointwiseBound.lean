import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.TorusBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem pt (b : ConverseTheoremPreliminaries.St_base) (hpc : PoincareParseval.AllPlaceFactorProperties) (W : G k (m + 1) → ℂ) (x : ℝ)
    (h : ∀ Y : Set (GL (Fin (m + 1)) (EE k)), IsCompact Y → ∃ C : ℝ, ∀ τ : Fin (m + 1) → (Ad k)ˣ, τ ⟨m + 1 - 1, by omega⟩ = 1 → (∀ v, gv v (dg τ : G k (m + 1)) = 1) → ∀ y ∈ Y,
      ‖W (dg τ * jE y)‖ ≤ C * Real.exp ((∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - 2 * i.val - x) * ln (τ i)) / 2))
    (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (Y : Set (GL (Fin (m + 1)) (EE k))) (hP : P.Inf) (hY : IsCompact Y) : UniformTorusBound (ArchimedeanWhittaker.dd 𝕜) (x / 2) fun (y : Y) g => W (P.j g * jE y.1) := by
  intro Ω hΩ
  have A := hpc k 𝕜 P (m + 1)
  obtain ⟨C, hC⟩ := h _ ((hΩ.image ((b.cmp k _).cont.1.comp A.cont.1)).mul hY)
  refine ⟨C, fun y t o ho => ?_⟩
  have := hC (fun i => P.ι (if e : i.val < m then t ⟨i, e⟩ else 1)) (by simp [A.dg.2.2.2.1]) (fun v => by rw [← A.dg.1]; exact (A.ap v (hP.fin v)).1 _) _
    (Set.mul_mem_mul ⟨o, ho, rfl⟩ y.2)
  rw [← A.dg.1, ← RankinSelbergPairLocalFactors.blockEmbedding_diagonal_eq_diagonal_pad m.le_succ, map_mul, Function.comp_apply, (A.inf hP.fin).1, ← mul_assoc, ← map_mul] at this
  refine this.trans_eq ?_
  congr 1
  have l1 : ln (1 : (Ad k)ˣ) = 0 := by have := (b.ln k).mul 1 1; simpa using this
  rw [Fin.sum_univ_castSucc, dif_neg (by simp), A.dg.2.2.2.1, l1, mul_zero, add_zero, Finset.sum_div, Real.exp_sum]
  unfold AdaptedFunctions.bd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dif_pos (by simp), hP.ln, Real.rpow_def_of_pos (norm_pos_iff.2 (t i).ne_zero)]
  unfold ArchimedeanWhittaker.md
  rw [Real.log_pow]
  congr 1
  simp only [Fin.val_castSucc, Fin.eta]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
