import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.VanishingOrder

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem onS_sub {h : ℕ} (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f g : padicComplexPowerSeries p h) :
    onS io β f - onS io β g = onS io β (f - g) := by
  simp only [← restrictionToSigmaHom_apply, map_sub]

theorem onS_lin {h R N : ℕ} (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (μ : Fin N → ℂ_[p])
    (M : Fin N → Fin R → padicComplexPowerSeries p h) :
    (fun r => onS io β (∑ l, C (μ l) * M l r)) = ∑ l, io (μ l) • (fun r => onS io β (M l r)) := by
  funext r
  rw [Finset.sum_apply]
  simp only [← restrictionToSigmaHom_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [restrictionToSigmaHom_apply, onS_C, Pi.smul_apply, PowerSeries.smul_eq_C_mul, restrictionToSigmaHom_apply]

theorem mem_span_vectorJetTruncation_onS {d e R k N : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up t u)
    (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC) (hθ : θ 0 ≠ 0) (M : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e))
    (hM : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), ∃ μ : Fin N → ℂ_[p], ∀ r, mvSeriesVanishesToOrder k (v r - ∑ l, C (μ l) * M l r))
    (y : Fin R × Fin (k + 1) → CC) :
    y ∈ Submodule.span CC (Set.range fun l => vectorJetTruncation k (fun r => onS io (beta p io θ c) (M l r))) := by
  classical
  set β := beta p io θ c with hβ
  have hlin : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      vectorJetTruncation k (fun r => onS io β (v r)) ∈
        Submodule.span CC (Set.range fun l => vectorJetTruncation k (fun r => onS io β (M l r))) := by
    intro v
    obtain ⟨μ, hμ⟩ := hM v
    have e1 : vectorJetTruncation k (fun r => onS io β (v r)) = vectorJetTruncation k (fun r => onS io β (∑ l, C (μ l) * M l r)) :=
      vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by rw [onS_sub]; exact onS_Z io β (hμ r)
    rw [e1, onS_lin, map_sum]
    exact Submodule.sum_mem _ fun l _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hsingle : ∀ ri : Fin R × Fin (k + 1), (fun j => if ri = j then (1 : CC) else 0) ∈
      Submodule.span CC (Set.range fun l => vectorJetTruncation k (fun r => onS io β (M l r))) := by
    intro ri
    have h := hlin (fun r => if r = ri.1 then t 0 ^ (ri.2 : ℕ) else 0)
    have e : vectorJetTruncation k (fun r => onS io β (if r = ri.1 then t 0 ^ (ri.2 : ℕ) else 0)) =
        (θ 0 ^ (ri.2 : ℕ)) • (fun j => if ri = j then (1 : CC) else 0) := by
      funext j
      simp only [vectorJetTruncation, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hr : j.1 = ri.1
      · rw [if_pos hr, ← restrictionToSigmaHom_apply, map_pow, restrictionToSigmaHom_apply, hβ, onS_th hHT hL io θ 0, mul_pow, ← map_pow,
          PowerSeries.coeff_C_mul_X_pow]
        by_cases hi : (j.2 : ℕ) = ri.2
        · rw [if_pos hi, if_pos (Prod.ext hr.symm (Fin.ext hi.symm)), mul_one]
        · rw [if_neg hi, if_neg (fun h0 => hi (by rw [← h0])), mul_zero]
      · rw [if_neg hr, onS_zero, map_zero, if_neg (fun h0 => hr (by rw [← h0])), mul_zero]
    have h2 := Submodule.smul_mem _ ((θ 0 ^ (ri.2 : ℕ))⁻¹) h
    rwa [e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hθ), one_smul] at h2
  rw [pi_eq_sum_univ y]
  exact Submodule.sum_mem _ fun ri _ => Submodule.smul_mem _ _ (hsingle ri)

end
end AbsoluteGrothendieck.W71.Js
