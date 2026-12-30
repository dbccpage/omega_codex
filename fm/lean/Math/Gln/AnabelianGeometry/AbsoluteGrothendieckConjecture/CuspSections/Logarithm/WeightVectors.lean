import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.BinomialPowers
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem log_eig {I : Type} [Fintype I] (H1 Hv : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p])
    (hD : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ) (ho : IsOpen (Hv : Set (padicInertiaSubgroup p))) (hle : Hv ≤ H1)
    (m : I → ℂ_[p]) (hfix : ∀ (σ : padicInertiaSubgroup p) j, σ • m j = m j) (k : ℕ)
    (hB : ∀ σ ∈ Hv, infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) m = (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) ^ k • m) :
    infiniteMatrixMulVec p Θ m = (k : ℂ_[p]) • m := by
  have hc : ∀ σ, padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) = cyclotomicCharCp p σ := fun σ => by
    rw [padicIntToComplexPadic_eq_algebraMap, cyclotomicCharCp]
  have hrho : ∀ σ ∈ Hv, semilinearMatrixAction p (repMatrixComplexPadic p B) σ m = (cyclotomicCharCp p σ) ^ k • m := by
    intro σ hσ
    rw [← hc, ← hB σ hσ]
    funext i
    simp only [semilinearMatrixAction, infiniteMatrixMulVec, hfix]
  have hdiff : hasSenDerivAt p H1 (repMatrixComplexPadic p B) m ((k : ℂ_[p]) • m) := by
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hv, ho, hle, fun σ hσ h1 => ?_, ?_⟩
    · rw [hrho σ hσ, cyclotomicCharCp, h1]
      simp
    · refine (tendsto_vectorSupNorm_sub_iff p (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (repMatrixComplexPadic p B) σ m i - m i)) _).2 ?_
      have t0 : Tendsto (fun σ => (∑ i ∈ Finset.range k, (cyclotomicCharCp p σ) ^ i) • m)
          (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 ((∑ _i ∈ Finset.range k, (1 : ℂ_[p])) • m)) := by
        refine Tendsto.smul_const (tendsto_finsetSum _ fun i _ => ?_) m
        have := (chiC_tendsto p {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}).pow i
        rwa [one_pow] at this
      have e1 : (∑ _i ∈ Finset.range k, (1 : ℂ_[p])) = (k : ℂ_[p]) := by simp
      rw [e1] at t0
      refine t0.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      have hne := cyclotomicCharCp_sub_one_ne_zero p hσ.2
      funext i
      show _ = (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p (repMatrixComplexPadic p B) σ m i - m i)
      rw [hrho σ hσ.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hg := geom_sum_mul (cyclotomicCharCp p σ) k
      have : (cyclotomicCharCp p σ) ^ k * m i - m i = ((cyclotomicCharCp p σ) ^ k - 1) * m i := by ring
      rw [this, ← hg]
      field_simp
  exact (hD.1 m _ (tendsto_cofinite_zero_of_finite p _) hdiff).symm

theorem inertia_smul_padicIntToComplexPadic (σ : padicInertiaSubgroup p) (z : ℤ_[p]) : σ • padicIntToComplexPadic p z = padicIntToComplexPadic p z :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ z

theorem log_fix_q (σ : padicInertiaSubgroup p) (a b : ℕ) : σ • ((a : ℂ_[p]) / (b : ℂ_[p])) = (a : ℂ_[p]) / (b : ℂ_[p]) := by
  have h := map_div₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (a : ℂ_[p]) (b : ℂ_[p])
  rw [map_natCast, map_natCast] at h
  exact h

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
