import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.ThetaDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ChangeOfSection

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries Filter Topology
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv sc_l sc_q sc_l_mem sc_l_eq sc_D0 hasCyclotomicDeriv_map hasCyclotomicDeriv_congr sc_z0 sc_jet_eq)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen (convergentVectors actionConvergent jetLinearMap jetL_bd jet_lim lin_vec act_vector_sub_sum)
open AbsoluteGrothendieck.ClosedSurfaceClasses (IsFreeSenModule)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
  {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
  {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

def tr_D {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (Th : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p h)) : Set (Fin R → padicComplexPowerSeries p h) :=
  {v | hasCyclotomicDeriv (fun σ => semilinearVectorAction₂ p act U σ v) v (Th v)}

theorem tr_closed {ι : Type} [Fintype ι] (Q : Submodule ℂ_[p] (ι → ℂ_[p])) : IsClosed (Q : Set (ι → ℂ_[p])) :=
  Q.closed_of_finiteDimensional

theorem tr_D_span (hB : IsFreeSenModule p d e R act c up U T) (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ)
    (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    ∃ s ∈ Submodule.span ℂ_[p] (tr_D act U (senThetaOperator c t T)), ∀ r, mvSeriesVanishesToOrder k (x r - s r) := by
  obtain ⟨H0, H1, _, _, -, hSen⟩ := hB.2
  have hP := (hSen.2.2.2.2.2 t u hL).2 0
  have mem : ∀ (v : convergentVectors p (d + 1 + e) R (torsionPointRadius p 0)) w, hasSenDerivativeAtRadius p act (torsionPointRadius p 0) H1 U v w →
      v.1 ∈ tr_D act U (senThetaOperator c t T) := fun v w hd => by
    have e0 : w = senThetaOperator c t T v.1 := hP.1 _ _ hd
    obtain ⟨-, hw, K, hK, -, hf, hl⟩ := hd
    rw [sc_l_eq hK] at hl
    refine ⟨⟨K, hK, hf⟩, ?_⟩
    rw [← e0]
    refine tendsto_pi_nhds.2 fun r => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun I => ?_
    have h1 := jet_lim (jetLinearMap R sc_z0 (multiIndexTotalDegree I)) (jetL_bd sc_z0 _) _ (fun σ => actionConvergent act U 0 σ v) v
      ⟨w, hw⟩ hl
    have h2 := tendsto_pi_nhds.1 h1 (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 le_rfl⟩)
    have h3 : ∀ x : convergentVectors p (d + 1 + e) R (torsionPointRadius p 0),
        jetLinearMap R sc_z0 (multiIndexTotalDegree I) x (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 le_rfl⟩) = coeff I (x.1 r) := fun x => taylorCoeffAt_zero_eq_coeff _ _
    simp only [Pi.smul_apply, Pi.sub_apply, h3] at h2
    refine h2.congr fun σ => ?_
    rw [Pi.smul_apply, Pi.sub_apply, map_smul, map_sub (coeff I)]
    rfl
  obtain ⟨hx', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 x
  generalize jetPolynomial (0 : Fin (d + 1 + e) → ℂ_[p]) (jetCoeffsAt 0 k x) = x' at hx' hZ
  have hbd := jetL_bd (R := R) (sc_z0 (p := p) (h := d + 1 + e)) k
  generalize 1 / torsionPointRadius p 0 ^ k = B at hbd
  have h1 : jetLinearMap R sc_z0 k ⟨x', hx'⟩ ∈ ((Submodule.span ℂ_[p] (tr_D act U (senThetaOperator c t T))).comap
      (convergentVectors p (d + 1 + e) R (torsionPointRadius p 0)).subtype).map (jetLinearMap R sc_z0 k) := by
    rw [← SetLike.mem_coe, ← (tr_closed _).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hB : 0 < |B| + 1 := by positivity
    obtain ⟨n, a, v, hv, hlt⟩ := hP.2 x' hx' (ε / (|B| + 1)) (div_pos hε hB)
    have hm : ∀ l, v l ∈ convergentVectors p (d + 1 + e) R (torsionPointRadius p 0) := fun l => (hv l).elim fun w hw => hw.1
    refine ⟨∑ l, a l • jetLinearMap R sc_z0 k ⟨v l, hm l⟩, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.mem_map_of_mem (Submodule.subset_span ((hv l).elim fun w hw => mem ⟨v l, hm l⟩ w hw))), ?_⟩
    have h1 := hbd (⟨x', hx'⟩ - ∑ l, a l • ⟨v l, hm l⟩)
    simp only [map_sub, map_sum, map_smul, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [lin_vec] at h1
    rw [dist_eq_norm]
    rw [lt_div_iff₀ hB] at hlt
    have h0 := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.vectorGaussNorm_nonneg₂ (r := torsionPointRadius p 0) (fun i => x' i - ∑ t, C (a t) * v t i)
    nlinarith [le_abs_self B]
  obtain ⟨s, hs, e⟩ := h1
  refine ⟨s.1, hs, fun r => ?_⟩
  have h3 := mvSeriesVanishesToOrder_add k _ _ (hZ r) ((sc_jet_eq k _ _).1 e.symm r)
  rwa [sub_add_sub_cancel] at h3

theorem tr_quot {ι : Type} [Fintype ι] (Q : Submodule ℂ_[p] (ι → ℂ_[p])) :
    ∃ (n : ℕ) (L : (ι → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])), ∀ y, L y = 0 ↔ y ∈ Q :=
  ⟨_, (Module.finBasis ℂ_[p] ((ι → ℂ_[p]) ⧸ Q)).equivFun.toLinearMap.comp Q.mkQ, fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]⟩

theorem tr_diff (hp3 : 3 ≤ p) (hB : IsFreeSenModule p d e R act c up U T) (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ)
    {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (Z : Submodule (padicComplexPowerSeries p (d + 1 + e)) (Fin R → padicComplexPowerSeries p (d + 1 + e)))
    (hk : ∀ x, (∀ r, mvSeriesVanishesToOrder k (x r)) → x ∈ Z) (hρ : ∀ σ ∈ K, ∀ x ∈ Z, semilinearVectorAction₂ p act U σ x ∈ Z)
    {a : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p (d + 1 + e)} {v w : Fin R → padicComplexPowerSeries p (d + 1 + e)} (ha : hasCyclotomicDeriv a v w)
    (hv : ∀ σ ∈ K, semilinearVectorAction₂ p act U σ v - a σ ∈ Z) : senThetaOperator c t T v - w ∈ Z := by
  let J : (Fin R → padicComplexPowerSeries p (d + 1 + e)) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :=
    LinearMap.pi fun rK => (coeff rK.2.1).comp (LinearMap.proj rK.1)
  have hJc : Continuous J := continuous_pi fun rK =>
    (WithPiTopology.continuous_coeff ℂ_[p] rK.2.1).comp (continuous_apply rK.1)
  obtain ⟨n, L, hLQ⟩ := tr_quot ((Z.restrictScalars ℂ_[p]).map J)
  have hπ : ∀ y, (L.comp J) y = 0 ↔ y ∈ Z := fun y => by
    rw [LinearMap.comp_apply, hLQ]
    refine ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
    have := Z.add_mem (hk (y - z) fun r I hI => by
      have h1 : coeff I (z r) = coeff I (y r) := congrFun e (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
      rw [Pi.sub_apply, map_sub, h1, sub_self]) hz
    rwa [sub_add_cancel] at this
  have hc : Continuous (L.comp J) := L.continuous_of_finiteDimensional.comp hJc
  generalize L.comp J = π at hπ hc
  have hπ' : ∀ y z, π y = π z ↔ y - z ∈ Z := fun y z => by rw [← hπ, map_sub, sub_eq_zero]
  rw [← hπ']
  refine tr_abs hp3 π (semilinearVectorAction₂ p act U) _ hK (fun σ κ _ c v u => act_vector_sub_sum σ c v u)
    (fun σ hσ v hv => (hπ _).2 (hρ σ hσ v ((hπ v).1 hv))) (tr_D act U (senThetaOperator c t T))
    (fun u hu => hasCyclotomicDeriv_map π hc hu) (fun x => ?_) v w
    (hasCyclotomicDeriv_congr hK (fun σ hσ => ((hπ' _ _).2 (hv σ hσ)).symm) (hasCyclotomicDeriv_map π hc ha))
  obtain ⟨s, hs, hZ⟩ := tr_D_span hB hL k x
  refine ⟨s, hs, (hπ' _ _).2 (hk _ hZ), (hπ' _ _).2 (hk _ fun r => ?_)⟩
  rw [← map_sub]
  exact mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hZ r)) (Z_mulVec k T (x - s) hZ r)

theorem tr_dense (hB : IsFreeSenModule p d e R act c up U T) (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ) {R' : ℕ}
    (N : Submodule (padicComplexPowerSeries p (d + 1 + e)) (Fin R' → padicComplexPowerSeries p (d + 1 + e)))
    (hk : ∀ x, (∀ r, mvSeriesVanishesToOrder k (x r)) → x ∈ N)
    (L : (Fin R → padicComplexPowerSeries p (d + 1 + e)) →ₗ[padicComplexPowerSeries p (d + 1 + e)] (Fin R' → padicComplexPowerSeries p (d + 1 + e)))
    (h1 : ∀ v ∈ tr_D act U (senThetaOperator c t T), L v ∈ N) (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) : L x ∈ N := by
  classical
  obtain ⟨s, hs, hZ⟩ := tr_D_span hB hL k x
  have h2 : L s ∈ N := (Submodule.span_le (p := (N.comap L).restrictScalars ℂ_[p])).2 h1 hs
  rw [← sub_add_cancel x s, map_add]
  refine N.add_mem (hk _ fun i => ?_) h2
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  refine mvSeriesVanishesToOrder_sum k _ _ fun r => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact mvSeriesVanishesToOrder_mul_left _ _ _ (hZ r)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
