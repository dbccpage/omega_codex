import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Defs
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.TaylorRemainder
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.EntireExponentialIntegral
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.LocalMomentDerivative
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

section abstract
variable {B : Base} (W : TowerWithFamilies B)

lemma x_cont (i : W.Fam) (p : B.P) : Continuous (W.x i p) := by
  have hg : Continuous (fun g : W.K => ((g (pl p)).val.val : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply (pl p)))
  have h1 : Continuous (fun g : W.K => ((((W.ζ i (pl p) : ℂ) • ((g (pl p)).val.val : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)) ^ deg p).trace)) :=
    (((continuous_const_smul ((W.ζ i (pl p) : ℂ))).comp hg).pow (deg p)).matrix_trace
  have h2 : Continuous (fun g : W.K => ((((g (pl p)).val.val : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)) ^ deg p).trace) :=
    (hg.pow (deg p)).matrix_trace
  have h3 : Continuous (W.tracePowerAtPrime i p) := by
    unfold TowerWithFamilies.tracePowerAtPrime
    split_ifs
    · exact Complex.continuous_conj.comp h1
    · exact h1
    · exact h2
  unfold TowerWithFamilies.x
  exact (h3.sub continuous_const).div_const _

lemma continuous_gpt (v : B.V) : Continuous (associatedPoint W v) := by
  unfold associatedPoint
  exact continuous_const.update v continuous_id

lemma tr_bound (M : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin (2 * W.n + 1)) ℂ) (m : ℕ) :
    ‖(M ^ m).trace‖ ≤ 2 * W.n + 1 := by
  have hMm : M ^ m ∈ Matrix.unitaryGroup (Fin (2 * W.n + 1)) ℂ := Submonoid.pow_mem _ hM m
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => entry_norm_bound_of_unitary hMm j j).trans ?_
  simp

lemma x_bound (i : W.Fam) (p : B.P) (g : W.K) : ‖W.x i p g‖ ≤ 2 * W.n + 2 := by
  have hM := (g (pl p)).val.prop
  have ht : ‖W.tracePowerAtPrime i p g‖ ≤ 2 * W.n + 1 := by
    unfold TowerWithFamilies.tracePowerAtPrime
    split_ifs
    · rw [Complex.norm_conj, smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow,
        one_mul]
      exact tr_bound W _ hM _
    · rw [smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      exact tr_bound W _ hM _
    · exact tr_bound W _ hM _
  have hmu : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast p.1.2.2.pos
  unfold TowerWithFamilies.x
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_iff₀ (by linarith)]
  have := (norm_sub_le (W.tracePowerAtPrime i p g) (mu p)).trans (add_le_add ht hmu)
  nlinarith

end abstract
end ArtinGaloisProofs.LocalMomentDerivative
