import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.PlaceSumStatement
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdealSumSummability

variable (K : Type) [Field K] [NumberField K]

theorem ideal_summable_iff {s : ℝ} (hs : 0 < s) :
    (Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ↔
      LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s := by
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
    summable_sigma_of_nonneg fun _ => by simp only [Function.comp]; positivity,
    LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ _)]
  refine (and_iff_right fun n => ?_).trans (summable_congr fun n => ?_)
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  · have : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∘
          (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I)) ⟨n, y⟩
          = (n : ℝ) ^ (-s) := fun y => by simp [y.2]
    rw [tsum_congr this, tsum_const, LSeries.norm_term_eq]
    split_ifs with h
    · simp [h, hs.ne']
    · simp [Real.rpow_neg, div_eq_mul_inv]

theorem ideal_summable {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  rw [ideal_summable_iff K (by linarith)]
  have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hs)).exists
  refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
  by_contra h
  exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])

end ArtinAllFieldsLemmas.IdealSumSummability

namespace ArtinAllFieldsProofs.Z.B

theorem headPlaceSum_holds : ArtinAllFieldsProofs.Z.B.HeadPlaceSum := by
  unfold ArtinAllFieldsProofs.Z.B.HeadPlaceSum
  intro K _ _ σ hσ
  exact (ArtinAllFieldsLemmas.IdealSumSummability.ideal_summable K hσ).comp_injective
    (i := fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) fun a b h => HeightOneSpectrum.ext h

end ArtinAllFieldsProofs.Z.B
