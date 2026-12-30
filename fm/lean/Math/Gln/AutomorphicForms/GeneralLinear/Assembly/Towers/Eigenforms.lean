import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.EigenformOfForm

open NumberField Filter Complex RamanujanSelberg Matrix Topology MeasureTheory
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TwistCentralCharacter
variable {K : Type} [Field K] [NumberField K]

theorem isCuspK_of_isCuspForm {n : ℕ} {φ : G K n → ℂ} (h : IsCuspForm φ) : IsCuspK φ := by
  have := s_Ra_adelesLocallyCompact K
  refine ⟨h.ne, h.cont, h.bdd, h.inv, ?_⟩
  intro _ _ μ _ i hi hin g
  refine (integral_const_term h.cont h.bdd h.inv μ i g).trans ?_
  rw [((adelicAnalysis_cusp_holds K n φ).1 h).2 i hi hin g, smul_zero]

theorem cuK [AdeleTopologyProperties K] {n : ℕ} {φ : G K n → ℂ} (h : IsCuspK φ) : IsCuspidalFunction₂ φ := by
  refine ⟨fun γ g _ => h.inv γ g, fun i hi hin g => ?_⟩
  borelize (AdeleClassK K)
  have : CompactSpace (AdeleClassK K) := compact_cls
  let μ : Measure (Fin n → Fin n → AdeleClassK K) := Measure.addHaar
  have e := (integral_const_term h.cont h.bdd h.inv μ i g).symm.trans (h.cusp μ i hi hin g)
  exact (smul_eq_zero.1 e).resolve_left (measureReal_univ_ne_zero)

theorem s_eig : St_eig := by
  intro K _ _
  refine ⟨fun f S a h => ?_, fun n hn E => ?_⟩
  · have : ∀ v, ∃ α : Fin f.n → ℂ, v ∉ S → Finset.univ.val.map α = a v := fun v => by
      by_cases hv : v ∈ S
      · exact ⟨0, fun h' => absurd hv h'⟩
      · exact (exists_list _ (h v hv).1).imp fun _ e _ => e
    choose α hα using this
    refine ⟨⟨f.φ, S, α, isCuspK_of_isCuspForm f.cusp, fun v hv => ⟨(h v hv).2.1, fun ϖ hϖ j _ hj g => ?_⟩⟩, hα⟩
    rw [← Finset.esymm_map_val, hα v hv]
    exact (h v hv).2.2 ϖ hϖ j hj g
  · haveI := s_Ra_adelesLocallyCompact K
    refine ⟨⟨n, hn, E.φ, (adelicAnalysis_cusp_holds K n E.φ).2 E.cusp.cont (cuK E.cusp) (eigenform_centre_acts_by_scalar n hn E) E.cusp.bdd E.cusp.ne⟩, fun v hv => ?_⟩
    have hs := E.sat v hv
    refine ⟨by simp [EigenformK.params], hs.unr, fun ϖ hϖ i hi g => ?_⟩
    show hecke v (blockScalarDiagonal i ϖ) E.φ g = √(q v) ^ (i * (n - i)) * (E.params v).esymm i * E.φ g
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [((s_Ve_uniformiserAndDetCompatibility K n v).2.2.2.2.2 E.φ ϖ hs.unr g).2, esymm_zero', zero_mul, pow_zero, one_mul, one_mul]
    · rw [EigenformK.params, Finset.esymm_map_val]
      exact hs.eig ϖ hϖ i h0 hi g

end GeneralLinearForms.LanglandsGroupStatements
