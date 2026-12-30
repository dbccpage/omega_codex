import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisSpanningFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetsAtOne

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn
  MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_exists_pure_weight_family_spanning_jets_atEveryPrime (hp3 : 2 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hB : Bare p d e R act c up U T) (k : ℕ) :
    ∃ (Hz : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (M : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : Fin N → ℕ),
      IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ act.G ∧
      (∀ σ ∈ Hz, ∀ l r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ (M l) r - C (chi p (σ : padicAbsGaloisGroup p) ^ w l) * M l r)) ∧
      (∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ l r,
        mvSeriesVanishesToOrder k (senDerivation₂ p d e c t (M l r) + T.mulVec (M l) r - C ((w l : ℂ_[p])) * M l r)) ∧
      ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), ∃ μ : Fin N → ℂ_[p], ∀ r, mvSeriesVanishesToOrder k (v r - ∑ l, C (μ l) * M l r) := by
  classical
  obtain ⟨-, H0, H1, n1, c', hGal, -⟩ := id hB
  obtain ⟨Hz, hHzo, hHz0, -, N, K, cc, mm, w, -, heigJ, hspanJ⟩ := hGal.2.2.2.2 0 0 (fun i => by simp) k
  have heig : ∀ σ ∈ Hz, ∀ l r I, multiIndexTotalDegree I ≤ k →
      coeff I (semilinearVectorAction₂ p act U σ (integralSeriesCombination cc mm l) r) = chi p (σ : padicAbsGaloisGroup p) ^ w l * coeff I (integralSeriesCombination cc mm l r) := by
    intro σ hσ l r I hI
    have h1 := congrFun (congrFun (heigJ σ hσ l) r) I
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hI, integral_taylor_zero_eq_zc_coeff] at h1
    rw [actV_M, M_coeff, chi_inertia_eq_iota_chi, AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
    simp only [map_sum, coeff_C_mul, coeff_map]
    rw [h1, AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  refine ⟨Hz, N, integralSeriesCombination cc mm, w, hHzo, hHz0.trans hGal.1.2, ?_, ?_, ?_⟩
  · intro σ hσ l r I hI
    rw [map_sub, coeff_C_mul, heig σ hσ l r I hI, sub_self]
  · intro t u hL l r I hI
    have h2 := thetaEigenvalueOnJets_at_one_atEveryPrime (p := p) hp3 d e R act c up U T hB Hz (integralSeriesCombination cc mm l) (w l : ℤ) k hHzo
      (fun σ hσ r I hI => by rw [heig σ hσ l r I hI, zpow_natCast]) t u hL r I hI
    rw [map_sub, h2, coeff_C_mul, Int.cast_natCast, sub_self]
  · intro v
    set J : Fin R → (Fin (d + 1 + e) →₀ ℕ) → ℂ_[p] := fun r I => if multiIndexTotalDegree I ≤ k then coeff I (v r) else 0
      with hJ
    have hJm := hspanJ J (fun r I hI => by simp only [hJ]; rw [if_neg (by omega)])
    rw [Submodule.mem_span_range_iff_exists_fun] at hJm
    obtain ⟨μ, hμ⟩ := hJm
    refine ⟨μ, fun r I hI => ?_⟩
    have h1 := congrFun (congrFun hμ r) I
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hI, integral_taylor_zero_eq_zc_coeff, hJ] at h1
    rw [map_sub, map_sum, sub_eq_zero, ← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_C_mul, M_coeff, Finset.mul_sum]

end

end AbsoluteGrothendieck.W71.Js
