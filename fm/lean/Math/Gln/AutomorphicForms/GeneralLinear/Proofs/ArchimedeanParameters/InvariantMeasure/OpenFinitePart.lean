import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.ClassMembership

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.NearIdentityTestVectors

theorem main : St_mInf → ReductionTheory.St_right → ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → FinitePartSetMeasureFormula := by
  intro hInf hright hom hcmp hbas hm k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m ν M Ω hν hM h1 h2 h3 h4
  obtain ⟨c₀, hc₀, hI⟩ := hInf k 𝕜 ι A μ hμ m ν M hν hM
  have hc := hcmp k m
  have hb := hbas k
  obtain ⟨Q, hQne, hQ, hcov⟩ := classes hb hc hm (hom k m) M Ω h1 h2 h4
  refine ⟨Q.card * c₀, mul_pos (by exact_mod_cast Finset.card_pos.2 hQne) hc₀, fun Ψ F hF hZ hsup hval hΨ => ?_⟩
  have f2 : ∀ g, F g ≠ 0 → fin g ∈ Ω := fun g hg => by
    obtain ⟨y, x, z, hy, hz, e⟩ := hsup g hg
    rw [e, fin_mul hc, fin_mul hc, finite_part_arch_embedding hc, mul_one, fin_id hc z (h1 z hz).1]
    exact (h2 _ z (uni_fin hb hc y hy) (ginf_fin_eq_one hc y)).2 hz
  have f1 : ∀ g, fin g ∈ Ω → F g = ∏ i, Ψ i (A.gI i (glInfiniteComponent g)) := fun g hg => by
    have := hval (glInfiniteComponent g) (fin g) hg
    rwa [← eq_fin g] at this
  have DΩ : ∀ κ ∈ Ω, D M κ ⊆ Ω := by
    rintro κ hκ _ ⟨y, σ, hy, hy1, hσ, rfl⟩
    rw [mul_assoc]
    exact (h2 y _ hy hy1).2 ((h3 κ σ hσ).2 hκ)
  have mes : ∀ κ, MeasurableSet (FinitePartPreimage (D M κ)) := fun κ => (isOpen_Ct hc M _ (D_right hc M κ)).measurableSet
  have mG₀ : Measurable ((FinitePartPreimage (D M 1)).indicator F) := hF.indicator (mes 1)
  have zG₀ : IsInvariantUnipotentTrivialColumns 0 ((FinitePartPreimage (D M 1)).indicator F) := invariant_indicator_finitePartPreimage hb hc hm M F hZ
  obtain ⟨iG₀, vG₀⟩ := hI Ψ ((FinitePartPreimage (D M 1)).indicator F) mG₀ zG₀ (fun g hg => sG hc M g (Set.mem_of_indicator_ne_zero hg))
    (fun x σ hσ => by
      rw [Set.indicator_of_mem (mG hc M x σ hσ)]
      exact hval x σ (by have := (h3 1 σ hσ).2 h4; rwa [one_mul] at this)) hΨ
  have tr : ∀ κ ∈ Ω, Near Set.univ 0 1 κ → (FinitePartPreimage (D M κ)).indicator F = fun g => (FinitePartPreimage (D M 1)).indicator F (g * κ⁻¹) := by
    intro κ hκ hκ1
    funext g
    have e := mem_tr hc M κ g hκ1
    by_cases hg : g ∈ FinitePartPreimage (D M κ)
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (e.1 hg), f1 g (DΩ κ hκ hg), f1 _ (DΩ 1 h4 (e.1 hg)), map_mul, map_inv,
        infinite_component_eq_one_of_near_zero hκ1, inv_one, mul_one]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun h => hg (e.2 h))]
  have each : ∀ B ∈ Q, Integrable ((FinitePartPreimage B).indicator F) (qm k m 0) ∧ ∫ g, (FinitePartPreimage B).indicator F g ∂qm k m 0 = c₀ * ∏ i, UnipotentQuotientIntegral₄ μ ν (Ψ i) := by
    intro B hB
    obtain ⟨κ, hκ, hκ1, rfl⟩ := hQ B hB
    have r := rinv hright hm _ mG₀ zG₀ κ⁻¹
    rw [tr κ hκ hκ1]
    exact ⟨r.1.2 iG₀, r.2.trans vG₀⟩
  have hsum : F = fun g => ∑ B ∈ Q, (FinitePartPreimage B).indicator F g := by
    funext g
    by_cases hg : F g = 0
    · rw [hg]
      refine (Finset.sum_eq_zero fun B _ => ?_).symm
      by_cases h : g ∈ FinitePartPreimage B
      · rw [Set.indicator_of_mem h, hg]
      · rw [Set.indicator_of_notMem h]
    · obtain ⟨B₀, hB₀, hz⟩ := hcov _ (f2 g hg)
      rw [Finset.sum_eq_single B₀ (fun B hB hne => ?_) (fun h => absurd hB₀ h), Set.indicator_of_mem ((mem_Ct_iff_finite_part_mem B₀ g).2 hz)]
      refine Set.indicator_of_notMem (fun h : g ∈ FinitePartPreimage B => hne ?_) _
      replace h := (mem_Ct_iff_finite_part_mem B g).1 h
      obtain ⟨κ, -, -, rfl⟩ := hQ B hB
      obtain ⟨κ', -, -, rfl⟩ := hQ B₀ hB₀
      exact D_eq hm hc M h hz
  constructor
  · rw [hsum]
    exact integrable_finsetSum _ fun B hB => (each B hB).1
  · conv_lhs => rw [hsum]
    rw [integral_finsetSum _ fun B hB => (each B hB).1, Finset.sum_congr rfl fun B hB => (each B hB).2, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring

end GeneralLinearForms.Proofs₂.OpenFinitePart
