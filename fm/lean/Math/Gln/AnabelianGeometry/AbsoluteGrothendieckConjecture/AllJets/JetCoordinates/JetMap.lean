import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.QuotientDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.JetAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Jets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.JetMap.JetVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Filtration.CoordinateMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.LinkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Matrix Filter Topology
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem jetCoord_H (m : ℕ) {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ r, v r ∈ openDiscConvergentSubring p h) : v ∈ convergentVectors p h R (torsionPointRadius p m) :=
  fun r => hv r _ (rho_mem_admissibleNormRadii₂ m)

def integralVectorAtRadius (m : ℕ) (x : Fin R → padicIntMvPowerSeries p h) : convergentVectors p h R (torsionPointRadius p m) :=
  ⟨fun r => zA p (x r), jetCoord_H m fun _ => zA_mem_H _⟩

theorem jetMap_coordinates_apply {m : ℕ} {z : Fin h → ℂ_[p]} (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m) (k : ℕ) (x : Fin R → padicIntMvPowerSeries p h)
    (q : Fin R × multiIndexDegLe h k) : jetLinearMap R hzm k (integralVectorAtRadius m x) q = padicSeriesVecJet p k z x q.1 q.2.1 := by
  rw [padicSeriesVecJet, if_pos (mem_multiIndicesDegreeLe_iff.1 q.2.2)]
  show taylorCoeffAt z (zA p (x q.1)) q.2.1 = _
  simp only [padicSeriesTaylorCoeff, taylorCoeffAt, zA, coeff_map, Sec.sc_iota]

theorem shift_senOperator_eq_senOperator_map_shift {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (N : Matrix (Fin h) (Fin h) ℂ_[p])
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hT : ∀ r l, T r l ∈ openDiscConvergentSubring p h) {v : Fin R → padicComplexPowerSeries p h}
    (hv : ∀ r, v r ∈ openDiscConvergentSubring p h) :
    (fun r => shift p ζ (SenOperatorOnVectors p N T v r)) = SenOperatorOnVectors p N (T.map (shift p ζ)) fun r => shift p ζ (v r) := by
  funext r
  simp only [SenOperatorOnVectors, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [shift_add_of_mem_openDisc hζ (discEuler_mem_H _ (hv r)) (sum_mem fun l _ => mul_mem (hT r l) (hv l)), shift_discEuler_comm _ hζ (hv r),
    shift_sum_of_mem_openDisc hζ _ fun l => mul_mem (hT r l) (hv l)]
  simp only [fun l => shift_mul_of_mem_openDisc hζ (hT r l) (hv l)]

theorem jet_factors_through_coordinates_and_surjective {n m m' : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, (1 + z i) ^ p ^ n = 1) (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m)
    (k : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p])) (hπ : Coord p h n (k + 1) π) :
    ∃ s : Fin R × Fin m' → Fin R → padicIntMvPowerSeries p h, (∀ q, pc p π (s q) = Pi.single q 1) ∧
      (∀ x, jetLinearMap R hzm k (integralVectorAtRadius m x) = ∑ q, complexPadicCoordinates p π x q • jetLinearMap R hzm k (integralVectorAtRadius m (s q))) ∧
      ∀ t, ∃ y : Fin R × Fin m' → ℂ_[p], t = ∑ q, y q • jetLinearMap R hzm k (integralVectorAtRadius m (s q)) := by
  classical
  obtain ⟨hadd, hsm, hker, hspan⟩ := AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesJets.jet_main p h R n k z hz
  choose s hs using fun a : Fin m' => hπ.1 (Pi.single a (1 : ℤ_[p]))
  have hje := AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.end_jet_eq p z π hπ s hs le_rfl hadd hsm hker
  have h2 : ∀ x, jetLinearMap R hzm k (integralVectorAtRadius m x) =
      ∑ q : Fin R × Fin m', complexPadicCoordinates p π x q • jetLinearMap R hzm k (integralVectorAtRadius m (Pi.single q.1 (s q.2))) := fun x => by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, jetMap_coordinates_apply, hje x, AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.coordinateJet]
  refine ⟨fun q => Pi.single q.1 (s q.2), fun q => ?_, h2, fun t => ?_⟩
  · funext q'
    obtain ⟨r, a⟩ := q
    obtain ⟨r', a'⟩ := q'
    by_cases hr : r' = r
    · subst hr
      simp [pc, hs, Pi.single_apply]
    · simp [pc, hr, Pi.single_apply]
  · let ρ : (Fin R → (Fin h →₀ ℕ) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) :=
      { toFun := fun v q => v q.1 q.2.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := Submodule.mem_map_of_mem (f := ρ) (hspan (extendByZeroMultiIndex t) fun r I hI => by
      rw [extendByZeroMultiIndex, dif_neg fun hb => absurd (mem_multiIndicesDegreeLe_iff.1 hb) (by omega)])
    have e : ρ (extendByZeroMultiIndex t) = t := funext fun q => by
      show extendByZeroMultiIndex t q.1 q.2.1 = _
      rw [extendByZeroMultiIndex, dif_pos q.2.2]
    rw [e, Submodule.map_span] at h1
    have h3 : t ∈ Submodule.span ℂ_[p] (Set.range fun q : Fin R × Fin m' =>
        jetLinearMap R hzm k (integralVectorAtRadius m (Pi.single q.1 (s q.2)))) := by
      refine Submodule.span_le.2 ?_ h1
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have e2 : ρ (padicSeriesVecJet p k z x) = jetLinearMap R hzm k (integralVectorAtRadius m x) := funext fun q => (jetMap_coordinates_apply hzm k x q).symm
      show ρ (padicSeriesVecJet p k z x) ∈ _
      rw [e2, h2]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h3
    exact ⟨y, hy.symm⟩
end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
