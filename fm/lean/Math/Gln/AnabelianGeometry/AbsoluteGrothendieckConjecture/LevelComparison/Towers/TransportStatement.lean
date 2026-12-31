import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.ExtensionAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.SurfaceGroupCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.MarkedCharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
def towerTransportTwoGroups (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
    [T2Space F1] [TotallyDisconnectedSpace F1] {g1 n1 : ℕ} {α1 β1 : Fin g1 → F1} {y : Fin n1 → F1}
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : F1 →* RingAut KK}
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] {pr : D →* padicAbsGaloisGroup p}
    {Φ : D →* RingAut KK} {κ : D →* MulAut F1}
    {F2 : Type} [Group F2] [TopologicalSpace F2] [IsTopologicalGroup F2] [CompactSpace F2]
    [T2Space F2] [TotallyDisconnectedSpace F2] {g2 n2 : ℕ} {α2 β2 : Fin g2 → F2} {y' : Fin n2 → F2}
    {KK' : Type} [Field KK'] [Algebra (Qb p) KK'] {af' : F2 →* RingAut KK'}
    {D' : Type} [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [CompactSpace D'] {pr' : D' →* padicAbsGaloisGroup p}
    {Φ' : D' →* RingAut KK'} {κ' : D' →* MulAut F2} (σ : padicAbsGaloisGroup p) (φ : F1 ≃* F2)
    (hP : ProP p F1) (hM : MarkSys p α1 β1 y) (hGT : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) (hAr : ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af pr Φ)
    (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f))
    (hP' : ProP p F2) (hM' : MarkSys p α2 β2 y') (hGT' : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af' ⊥ y' g2) (hAr' : ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af' pr' Φ')
    (hκ' : ∀ (d : D') (f : F2), Φ' d * af' f * (Φ' d)⁻¹ = af' (κ' d f))
    (hφ : Continuous φ) (hK : ProPCurveIsomorphisms.PreservesCuspClasses y y' φ)
    (hW : ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ d : D, pr d ∈ W →
      ∃ (d' : D') (w : F2), pr' d' = σ * pr d * σ⁻¹ ∧ ∀ f : F1, φ (κ d f) = w * κ' d' (φ f) * w⁻¹),
    ∃! θ : KK ≃+* KK', ProPCurveIsomorphisms.Semi p σ θ ∧ ∀ (f : F1) (z : KK), θ (af f z) = af' (φ f) (θ z)

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
