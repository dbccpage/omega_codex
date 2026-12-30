import Gln.GaussianModel.Corollaries.SatoTate.CompactGroups
import Gln.GaussianModel.Corollaries.SatoTate.LogarithmicWeights
import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Representations

namespace ModelCorollaries.Statement.SatoTateLaw₂

open GaussianFoundations Filter Topology Finset MeasureTheory TopologicalSpace
open GaussianFoundations.Ideles (Place)
open GaussianFoundations.SlidingFunctions.SatoTate (integralMap integralMap_apply class_mem)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G] {g : Place E → G}

variable (g) in
def Sharp : Prop := ∀ ⦃d f m⦄, IsChar d f → Mean f m → HasSharpMean (fun v => f (g v)) m

theorem Sharp.equidistributed [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] (h : Sharp g) : Equidistributed g where
  error _ R := h (isChar_and_mean R).1 (isChar_and_mean R).2
  law μ _ _ f c central := by
    let T (x : ℝ) : C(G, ℂ) →L[ℂ] ℂ := (#(primes E x) : ℂ)⁻¹ • ∑ v ∈ primes E x, ContinuousMap.evalCLM ℂ (g v)
    have value x f : T x f = (∑ v ∈ primes E x, f (g v)) / #(primes E x) := by simp [T, inv_mul_eq_div]
    let V : Submodule ℂ C(G, ℂ) := {
      carrier := {f | Tendsto (T · f) atTop (𝓝 (integralMap μ f))}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, tendsto_const_nhds]
      add_mem' a b := by simpa only [Set.mem_ofPred_eq, map_add] using Tendsto.add a b
      smul_mem' c _ a := by simpa only [Set.mem_ofPred_eq, map_smul] using Tendsto.const_smul a c }
    have mem f : f ∈ V ↔ HasMean (fun v => f (g v)) (∫ x, f x ∂μ) := by
      simp only [hasMean_iff, ← value, ← integralMap_apply]; rfl
    have short x : LipschitzWith 1 (T x) := AddMonoidHomClass.lipschitz_of_bound_nnnorm _ _ fun f => by
      change ‖T x f‖ ≤ 1 * ‖f‖
      rw [value, norm_div, Complex.norm_natCast, one_mul]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) ((norm_sum_le_of_le _ fun v _ => f.norm_coe_le_norm (g v)).trans (by simp [mul_comm]))
    have closed : IsClosed (V : Set C(G, ℂ)) :=
      (LipschitzWith.uniformEquicontinuous (T ·) 1 short).equicontinuous.isClosed_setOfPred_tendsto (integralMap μ).continuous
    refine (mem ⟨f, c⟩).1 (class_mem closed (fun n π f _ e => ?_) _ central)
    obtain ⟨m, char, mean⟩ : ∃ m, IsChar n f ∧ Mean f m := by
      rw [show ⇑f = _ from funext e]
      exact ⟨_, isChar_and_mean ⟨π.1.toHomUnits, Units.continuous_iff.2 ⟨π.continuous, π.continuous.comp continuous_inv⟩⟩⟩
    rw [mem, integral_of_mean μ f.continuous mean]
    exact hasMean_of_sharp (h Automorphic.isChar_one (SteinbergRankThree.Full.Input.mean_const 1)) (h char mean) fun _ => char.norm_le _

open Matrix in
theorem continuous_roots {n : ℕ} {Φ : Multiset ℂ → ℂ} (c : Continuous fun α : Fin n → ℂ => Φ (univ.val.map α)) :
    Continuous fun A : unitaryGroup (Fin n) ℂ => Φ A.1.charpoly.roots := continuous_iff_isClosed.2 fun F closed => by
  let d (p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ) := (star p.2.1 * p.1.1 * p.2.1).diag
  have cont : Continuous d := .matrix_diag (by fun_prop)
  have : IsClosed {p | p.1.1 = p.2.1 * diagonal (d p) * star p.2.1 ∧ Φ (univ.val.map (d p)) ∈ F} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).and (closed.preimage (c.comp cont))
  convert (this.isCompact.image continuous_fst).isClosed
  refine Set.Subset.antisymm (fun A (m : _ ∈ F) => ?_) (Set.image_subset_iff.2 fun p h => ?_)
  · obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal A.2
    have : d (A, V) = x := by simp only [d, e, ← mul_assoc, V.2.1, one_mul]; rw [mul_assoc, V.2.1, mul_one, diag_diagonal]
    refine ⟨(A, V), ⟨by rwa [this], ?_⟩, rfl⟩
    rwa [this, ← LanglandsGroupTheory.Forms.roots_conj V.2.1, ← e]
  · change Φ p.1.1.charpoly.roots ∈ F
    rw [h.1, LanglandsGroupTheory.Forms.roots_conj p.2.2.1]; exact h.2

end ModelCorollaries.Statement.SatoTateLaw₂
