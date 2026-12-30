import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData


open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem linearIndependent_map_ringAut_entries {ι β : Type*} [Fintype ι] (σ : RingAut ℂ_[q]) (x : ι → β → ℂ_[q])
    (hx : LinearIndependent ℂ_[q] x) : LinearIndependent ℂ_[q] (fun i b => σ (x i b)) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg i
  have h2 : ∑ i, (σ.symm (g i)) • x i = 0 := by
    funext b
    have h3 := congrArg σ.symm (congrFun hg b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum, map_mul,
      RingEquiv.symm_apply_apply, map_zero] at h3
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h3
  have h4 := hx _ h2 i
  simpa using h4

theorem conjugateCoordinatesIndependent_holds : PadicSections.Y.ConjugateCoordinatesIndependent := by
  intro q _ h ph w hw k
  exact linearIndependent_map_ringAut_entries (ph ^ k) (fun j : Fin h => fun n => w n j) hw

theorem norm_ringAut_pow_apply (ph : RingAut ℂ_[q]) (hn : ∀ x, ‖ph x‖ = ‖x‖) :
    ∀ k : ℕ, ∀ x, ‖(ph ^ k) x‖ = ‖x‖ := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih => intro x; rw [pow_succ]; exact (ih (ph x)).trans (hn x)

theorem ringAut_pow_algebraMap_padic (ph : RingAut ℂ_[q])
    (hf : ∀ x : ℚ_[q], ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) :
    ∀ k : ℕ, ∀ x : ℚ_[q], (ph ^ k) (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x; rw [pow_succ]
    show (ph ^ k) (ph (algebraMap ℚ_[q] ℂ_[q] x)) = _
    rw [hf, ih]

theorem vectorSeries_eval_map_ringAut {h : ℕ} (σ : RingAut ℂ_[q]) (hc : Continuous σ) (hc' : Continuous σ.symm)
    (w : ℕ → (Fin h → ℂ_[q])) (t : ℂ_[q]) :
    L6_ev (fun n j => σ (w n j)) (σ t) = fun j => σ (L6_ev w t j) := by
  let Φ : (Fin h → ℂ_[q]) →+ (Fin h → ℂ_[q]) :=
    (σ.toAddEquiv.toAddMonoidHom).compLeft (Fin h)
  have hΦ : Continuous Φ := continuous_pi fun j => hc.comp (continuous_apply j)
  have hΦ' : Continuous (fun x : Fin h → ℂ_[q] => fun j => σ.symm (x j)) :=
    continuous_pi fun j => hc'.comp (continuous_apply j)
  have hinv : Function.LeftInverse (fun x : Fin h → ℂ_[q] => fun j => σ.symm (x j)) Φ := by
    intro x; funext j
    show σ.symm (σ (x j)) = x j
    exact σ.symm_apply_apply _
  have hm := Function.LeftInverse.map_tsum (L := SummationFilter.unconditional ℕ) (fun n => t ^ n • w n) hΦ hΦ' hinv
  unfold L6_ev
  have e1 : (fun j => σ ((∑' n, t ^ n • w n) j)) = Φ (∑' n, t ^ n • w n) := rfl
  rw [e1, hm]
  congr 1
  funext n j
  change (σ t) ^ n * σ (w n j) = σ (t ^ n * w n j)
  rw [map_mul, map_pow]

theorem vectorSeries_deriv_map_ringAut {h : ℕ} (σ : RingAut ℂ_[q]) (w : ℕ → (Fin h → ℂ_[q])) :
    VectorSeriesDerivative (fun n j => σ (w n j)) = fun n j => σ (VectorSeriesDerivative w n j) := by
  funext n j
  change ((n + 1 : ℕ) : ℂ_[q]) * σ (w (n + 1) j) = σ (((n + 1 : ℕ) : ℂ_[q]) * w (n + 1) j)
  rw [map_mul, map_natCast]

theorem transpose_mulVec_map_ringAut {h : ℕ} (σ : RingAut ℂ_[q])
    (hf : ∀ x : ℚ_[q], σ (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x)
    (N : Matrix (Fin h) (Fin h) ℚ_[q]) (x : Fin h → ℂ_[q]) :
    (N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ (fun j => σ (x j)) =
      fun j => σ (((N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ x) j) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, map_sum,
    map_mul, hf]

theorem conjugateScalarCriterion_holds : PadicSections.Y.ConjugateScalarCriterion := by
  intro q _ h ρ ph w N hn hf H k hk
  apply H
  intro t ht hLI
  set σ := ph ^ k with hσ
  have hnσ : ∀ x, ‖σ x‖ = ‖x‖ := norm_ringAut_pow_apply ph hn k
  have hfσ := ringAut_pow_algebraMap_padic ph hf k
  have hc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hnσ).continuous
  have hnσ' : ∀ x, ‖σ.symm x‖ = ‖x‖ := fun x => by
    rw [← hnσ (σ.symm x), σ.apply_symm_apply]
  have hc' : Continuous σ.symm := (AddMonoidHomClass.isometry_of_norm σ.symm hnσ').continuous
  have hcj : VectorSeriesConjugate ph k w = fun n j => σ (w n j) := rfl
  refine hk (σ t) (by rw [hnσ]; exact ht) ?_
  rw [hcj, vectorSeries_deriv_map_ringAut, vectorSeries_eval_map_ringAut σ hc hc', vectorSeries_eval_map_ringAut σ hc hc', transpose_mulVec_map_ringAut σ hfσ]
  have hL := linearIndependent_map_ringAut_entries σ _ hLI
  convert hL using 1
  funext i j
  fin_cases i <;> rfl

end Y
end PadicSections
