import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocallyConstantCompactMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem B0_closed (hc : St_cmp) : IsClosed (B0 k m) := by
  have : B0 k m = {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2} ∩ ⋂ u, (gv u) ⁻¹' (KO u m : Set (GL (Fin m) (u.adicCompletion k))) := by
    ext y; simp [B0]
  rw [this]
  refine IsClosed.inter ?_ (isClosed_iInter fun u => (isClosed_maximalCompact hc u).preimage ((hc k m).cont.2.2 u))
  exact isClosed_le (continuous_norm.comp ((Units.continuous_val.comp (hc k m).cont.1).sub continuous_const)) continuous_const

variable [AdeleTopologyProperties k]

theorem compactAverage_eq_finite_sum (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (u : Pl k) {t : u.adicCompletion k} (ht : t ≠ 0) :
    ∃ (ι : Type) (T : Finset ι) (κ : ι → GL (Fin m) (u.adicCompletion k)) (a : ι → ℂ), ∀ f : GL (Fin m) (u.adicCompletion k) → ℂ,
      (∀ κ' ∈ PrincipalCongruenceSubgroup₉ u m t, ∀ g, f (g * κ') = f g) → mK u f = ∑ c ∈ T, a c * f (κ c) := by
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (GL (Fin m) (u.adicCompletion k)), H = KlS (hb k) (hc k m) u t := ⟨_, rfl⟩
  have hHo : IsOpen (H : Set (GL (Fin m) (u.adicCompletion k))) := by rw [hH]; exact isOpen_congruenceSubgroup₄ (hb k) (hc k m) u ht
  have hmem : ∀ x, x ∈ H → x ∈ PrincipalCongruenceSubgroup₉ u m t := by intro x hx; rw [hH] at hx; exact hx
  have dt : DiscreteTopology (GL (Fin m) (u.adicCompletion k) ⧸ H) := QuotientGroup.discreteTopology hHo
  have hp : Continuous fun y : G k m => (QuotientGroup.mk (gv u y) : GL (Fin m) (u.adicCompletion k) ⧸ H) :=
    QuotientGroup.continuous_mk.comp ((hc k m).cont.2.2 u)
  have hB : IsCompact (B0 k m) := ((ho k m).cpt 2).of_isClosed_subset (B0_closed hc) (baseSet_subset_omega_two (hc k m))
  have hfin := isCompact_iff_finite.1 (hB.image hp)
  refine ⟨_, hfin.toFinset, Quotient.out, fun c => (∫ y in B0 k m, (if (QuotientGroup.mk (gv u y) : GL (Fin m) (u.adicCompletion k) ⧸ H) = c then (1 : ℂ) else 0) ∂Measure.haar) /
    ((Measure.haar : Measure (G k m)) (B0 k m)).toReal, fun f hf => ?_⟩
  unfold mK
  have h1 : ∀ y ∈ B0 k m, f (gv u y) = ∑ c ∈ hfin.toFinset, f (Quotient.out c) * (if (QuotientGroup.mk (gv u y) : GL (Fin m) (u.adicCompletion k) ⧸ H) = c then (1 : ℂ) else 0) := by
    intro y hy
    rw [Finset.sum_eq_single (QuotientGroup.mk (gv u y) : GL (Fin m) (u.adicCompletion k) ⧸ H)]
    · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (gv u y)
      rw [if_pos rfl, mul_one, hh, hf _ (hmem _ h.2)]
    · intro c _ hne; rw [if_neg (Ne.symm hne), mul_zero]
    · intro hn; exact absurd (hfin.mem_toFinset.2 ⟨y, hy, rfl⟩) hn
  rw [setIntegral_congr_fun (B0_meas hc) h1, integral_finsetSum]
  · simp only [integral_const_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · intro c _
    refine Integrable.const_mul ?_ _
    have hms : MeasurableSet {y : G k m | (QuotientGroup.mk (gv u y) : GL (Fin m) (u.adicCompletion k) ⧸ H) = c} :=
      ((isOpen_discrete {c}).preimage hp).measurableSet
    have := (integrableOn_const (μ := (Measure.haar : Measure (G k m))) (s := B0 k m) (C := (1 : ℂ)) (B0_fin (ho k m) (hc k m)).ne).indicator hms
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [Set.indicator]

end GeneralLinearForms.Proofs₂.LocallyConstantCompactMean
