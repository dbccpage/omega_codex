import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.DenominatorUnit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.DiscMaps

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

theorem towerFieldIsUnionOfCurveFields_holds₈ (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    (μ0 : ℝ) (m k r : ℕ) (hP : TateAlgebraMapsExist CC m) (hE : GaussPointsExist CC m) (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) :
    TowerFieldIsUnionOfCurveFields p CC μ0 m k r := by
  intro S W
  obtain ⟨p0⟩ := hE.2
  exact ⟨{
    toTw1 := W
    ϱ := elementOfNormRadius S
    ϱ_norm := norm_elementOfNormRadius S
    φ := fun z i _ z' h => tateEdgeMap W.toTw0 hP z i z' h
    φ_is := fun z i _ z' h => isPhi_tateEdgeMap W.toTw0 hP z i z' h
    φ_norm := fun z i hi => (φ_iso W.toTw0 hP z i hi).1
    φ_dense := fun z i hi => (φ_iso W.toTw0 hP z i hi).2
    phi_algebraMap₂ := fun z i _ z' h c => edgeMap_cT_algebraMap W.toTw0 hP z i z' h c
    φ_top := fun z i _ h t => by rw [tateEdgeMap_top_eq_evalZero]
    φ_lift := exists_tateEdgeMap_eq_ev W.toTw0 hP
    φ_q := exists_tateEdgeMap_mul_ev_denom_eq_one W.toTw0 hP
    DT := fun z i hi t => (exists_tateEdgeMap_eq_derivation W.toTw0 hP hIn z i hi t).choose
    φ_D := fun z i hi z' h t => (exists_tateEdgeMap_eq_derivation W.toTw0 hP hIn z i hi t).choose_spec z' h
    p0 := p0
    ψ := fun z _ z' hz' hn => tateDiscMap W.toTw0 hP p0 z z' hz' hn
    ψ_is := fun z _ z' hz' hn => isPhi_tateDiscMap W.toTw0 hP p0 z z' hz' hn
    ψ_norm := fun z hz => (ψ_iso W.toTw0 hP p0 z hz).1
    ψ_dense := fun z hz => (ψ_iso W.toTw0 hP p0 z hz).2
    psi_algebraMap₃ := fun z _ z' hz' hn c => discMap_cT W.toTw0 hP p0 z z' hz' hn c
    ψ_lift := exists_tateDiscMap_eq_ev W.toTw0 hP p0
    ψ_res := fun z _ z' hz' hn t => exists_tateDiscMap_eq_tateDiscMap_self W.toTw0 hP p0 z z' hz' hn t
    ψ_τ := exists_action_tateDiscMap_eq W.toTw0 hP p0 hSb hIn
    DD := fun z hz t => (exists_tateDiscMap_eq_derivation W.toTw0 hP p0 hIn z hz t).choose
    ψ_D := fun z hz z' hz' hn t => (exists_tateDiscMap_eq_derivation W.toTw0 hP p0 hIn z hz t).choose_spec z' hz' hn
    z0_le := norm_evalZero_le_tateGaussNorm }, rfl⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
