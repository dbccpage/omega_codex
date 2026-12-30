import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AdmissibleFunctions

open NumberField RamanujanSelberg Matrix MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {m : ℕ}

theorem D_meas : Measurable fun p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜) => ∏ i, dl (p i) :=
  Finset.measurable_prod _ fun i _ => measurable_dl.comp (measurable_pi_apply i)

theorem D_lt (p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜)) : ∏ i, dl (p i) < ⊤ :=
  ENNReal.prod_lt_top fun i _ => by unfold dl; exact ENNReal.ofReal_lt_top

theorem fin_part (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin m) 𝕜)) [IsProbabilityMeasure ν]
    (Ψ : ι → GL (Fin m) 𝕜 → ℂ) (hΨ : ∀ i, INi μ ν (Ψ i)) :
    Integrable (fun p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜) => ∏ i, Ψ i (tk (p i)))
      ((Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)).withDensity fun p => ∏ i, dl (p i)) ∧
    ∫ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), ∏ i, Ψ i (tk (p i))
      ∂((Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)).withDensity fun p => ∏ i, dl (p i)) = ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i) := by
  have i1 : SigmaFinite (Measure.pi fun _ : Fin m => μ) := inferInstance
  have i2 : SigmaFinite (ν.prod (Measure.pi fun _ : Fin m => μ)) := inferInstance
  have e : ∀ᵐ p ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin m => μ)),
      (∏ i, dl (p i)).toReal • ∏ i, Ψ i (tk (p i)) = ∏ i, (fun q : GL (Fin m) 𝕜 × (Fin m → 𝕜) => inI (Ψ i) q.1 q.2) (p i) := by
    refine (ae_nz μ ν ι).mono fun p hp => ?_
    rw [ENNReal.toReal_prod, Complex.real_smul]
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => loc (Ψ i) (p i) (hp i)
  have hint : Integrable (fun p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
      ∏ i, (fun q : GL (Fin m) 𝕜 × (Fin m → 𝕜) => inI (Ψ i) q.1 q.2) (p i))
      (Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ : Fin m => μ)) := Integrable.fintype_prod hΨ
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' D_meas (ae_of_all _ D_lt)).2 (hint.congr (e.mono fun p hp => hp.symm))
  · rw [integral_withDensity_eq_integral_toReal_smul D_meas (ae_of_all _ D_lt), integral_congr_ae e]
    refine (integral_fintype_prod_eq_prod (μ := fun _ : ι => ν.prod (Measure.pi fun _ : Fin m => μ))
      (fun i (q : GL (Fin m) 𝕜 × (Fin m → 𝕜)) => inI (Ψ i) q.1 q.2)).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold UnipotentQuotientIntegral₄
    exact integral_prod _ (hΨ i)

end GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
