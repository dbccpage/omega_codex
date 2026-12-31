import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.IteratedIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem fin_ext (fin1 : St_fin1) {n : ℕ} (J : Subgroup (GL (Fin n) K)) (Y : Type) (F : GL (Fin n) K → Y → ℂ)
    (hF : ∀ y, Continuous fun κ => F κ y)
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : J => F κ.1))) :
    ∃ (N : ℕ) (x : Fin N → GL (Fin n) K) (c : Fin N → GL (Fin n) K → ℂ),
      (∀ r, x r ∈ J ∧ ContinuousOn (c r) (J : Set (GL (Fin n) K))) ∧ ∀ κ ∈ J, ∀ y, F κ y = ∑ r, c r κ * F (x r) y := by
  obtain ⟨N, x, c, hc, hF'⟩ := fin1 J Y (fun κ => F κ.1) hfd
  have hcc : ∀ r, Continuous (c r) := by
    intro r
    refine Submodule.span_induction (p := fun f _ => Continuous f) ?_ ?_ ?_ ?_ (hc r)
    · rintro _ ⟨y, rfl⟩
      exact (hF y).comp continuous_subtype_val
    · exact continuous_const
    · intro f g _ _ hf hg; exact hf.add hg
    · intro a f _ hf; exact continuous_const.mul hf
  refine ⟨N, fun r => (x r).1, fun r κ => if h : κ ∈ J then c r ⟨κ, h⟩ else 0, fun r => ⟨(x r).2, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (J : Set (GL (Fin n) K)).domRestrict (fun κ => if h : κ ∈ J then c r ⟨κ, h⟩ else 0) = c r := by
      funext κ; exact dif_pos κ.2
    exact this ▸ hcc r
  · intro κ hκ y
    rw [hF' ⟨κ, hκ⟩ y]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [hκ]

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem int_nu {n : ℕ} (J : Subgroup (GL (Fin n) K)) (hJ : IsCompact (J : Set (GL (Fin n) K)))
    (ν : Measure (GL (Fin n) K)) [IsFiniteMeasure ν] (hν : ∀ᵐ κ ∂ν, κ ∈ J) (f : GL (Fin n) K → ℂ)
    (hf : ContinuousOn f J) : Integrable f ν := by
  obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn hf
  have hs : MeasurableSet (J : Set (GL (Fin n) K)) := hJ.isClosed.measurableSet
  have hr : ν.restrict J = ν := Measure.restrict_eq_self_of_ae_mem hν
  have hm : AEStronglyMeasurable f ν := by rw [← hr]; exact hf.aestronglyMeasurable hs
  exact Integrable.of_bound hm M (hν.mono fun κ hκ => hM κ hκ)

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
