import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.PlaneFormStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ConstantClassPlane Matrix
open AbsoluteGrothendieck.L0 (KK BaseChangeStatement FunAuxiliaryStatement)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def oneCuspPlaneFormAtEveryPrime : Prop := Up.L0.DualityThetaCompatibilityAtEveryPrime p → ClassDualityAtEveryPrime p → BaseChangeStatement p → FunAuxiliaryStatement p → Up.L0.ClassesOfPointAtEveryPrime p →
    ClassesOfPointAtEveryPrime p → CuspStatementAtEveryPrime p → Up.ConstantClassPlane.Dth_Cut_atEveryPrime p →
    ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z.up) (H : Subgroup s.Γ), s.BaseProperties H → s.OnP →
    ∀ (g : ℕ) (α β : Fin g → M.up.V) (y : Fin 1 → M.up.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y →
    ∃ Bz : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p M.h),
      (∀ v v', dP s.β s.γ s.δ v = 0 → dP s.β s.γ s.δ v' = 0 →
        PlaneEulerOperator (bP (Bz.map s.iwasawaToPlane) v v') + bP (Bz.map s.iwasawaToPlane) v v' =
          bP (Bz.map s.iwasawaToPlane) (ThP s.T v) v' + bP (Bz.map s.iwasawaToPlane) v (ThP s.T v')) ∧
      (∃ (a : M.B) (la : Fin M.FreeModuleRank → AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p M.h)
        (η : Fin M.FreeModuleRank → Fin M.FreeModuleRank → AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p M.h), a ≠ 0 ∧
        ∑ r, s.iwasawaToPlane (la r) * s.iwasawaToPlane (M.D (y 0) r) = ex (s.β a) (s.γ a) - 1 ∧
        (∀ k, dP s.β s.γ s.δ (fun r => s.iwasawaToPlane (η k r)) = 0) ∧
        ∀ v, dP s.β s.γ s.δ v = 0 → ∃ t : IteratedPowerSeries s.G.CC, ∀ k, bP (Bz.map s.iwasawaToPlane) v (fun r => s.iwasawaToPlane (η k r)) =
          (ex (s.β a) (s.γ a) - 1) * v k - t * s.iwasawaToPlane (M.D (y 0) k)) ∧
      ∀ x : z.G.CC, z.CuspSectionSpace x = ⊥ → ∀ w ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x),
        ((∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = 0) → w = 0) ∧
        ∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = b0 (Bz.map s.iwasawaToPlane) w' w ∧
          ((∀ r, PowerSeries.constantCoeff (w r) = 0) → (∀ r, PowerSeries.constantCoeff (w' r) = 0) →
            b0 (Bz.map s.iwasawaToPlane) w w' = 0)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
