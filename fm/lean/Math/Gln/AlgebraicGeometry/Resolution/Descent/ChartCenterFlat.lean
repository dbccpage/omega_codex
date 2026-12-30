import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFrozenFlat
import Gln.AlgebraicGeometry.Resolution.Descent.IdealSheafFlatDescent
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

namespace ChartBaseChange

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']
  {S : ChartSetup k Y pY} {S' : ChartSetup k' Y' pY'}

private theorem map_eq_ker {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem ambientCenterTrace_eq_comap (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    S'.ambientCenterTrace j =
      (S.ambientCenterTrace (F.reindex j)).comap (F.descentDef3 j hj.le) := by
  have h1 : S'.ambientCenter j
      = (S.ambientCenter (F.reindex j)).comap (F.levelMap j hj.le) := F.center_eq j hj
  have h2 : F.descentDef3 j hj.le ≫ S.resolutionDef21 (F.reindex j)
      = S'.resolutionDef21 j ≫ F.levelMap j hj.le := F.aliveCompare_comp j hj.le
  calc S'.ambientCenterTrace j = (S'.ambientCenter j).comap (S'.resolutionDef21 j) := rfl
    _ = ((S.ambientCenter (F.reindex j)).comap (F.levelMap j hj.le)).comap (S'.resolutionDef21 j) := by
        rw [h1]
    _ = (S.ambientCenter (F.reindex j)).comap (S'.resolutionDef21 j ≫ F.levelMap j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.ambientCenter (F.reindex j)).comap
          (F.descentDef3 j hj.le ≫ S.resolutionDef21 (F.reindex j)) := by rw [h2]
    _ = ((S.ambientCenter (F.reindex j)).comap (S.resolutionDef21 (F.reindex j))).comap
          (F.descentDef3 j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.ambientCenterTrace (F.reindex j)).comap (F.descentDef3 j hj.le) := rfl

theorem aliveCenter_eq_comap (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    S'.resolutionDef9 j =
      (S.resolutionDef9 (F.reindex j)).comap (F.descentDef3 j hj.le) := by
  have hflat : AlgebraicGeometry.Flat (F.descentDef3 j hj.le) := F.flat_aliveCompare j hj.le
  have hnoe : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 (F.reindex j)) :=
    S.noetherianSpace_aliveScheme_of_le (F.reindex j) (F.reindex_le hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.frozenCompl (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.descentDef3 j hj.le ∣_ S.frozenCompl (F.reindex j))
      ((F.descentDef3 j hj.le ⁻¹ᵁ S.frozenCompl (F.reindex j)).ι)
      (S.frozenCompl (F.reindex j)).ι (F.descentDef3 j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := comap_map_of_isPullback hpb
      ((S.ambientCenterTrace (F.reindex j)).comap (S.frozenCompl (F.reindex j)).ι)
  have htrace : S'.ambientCenterTrace j
      = (S.ambientCenterTrace (F.reindex j)).comap (F.descentDef3 j hj.le) :=
    F.ambientCenterTrace_eq_comap j hj
  have hcomap :
      ((S.ambientCenterTrace (F.reindex j)).comap (S.frozenCompl (F.reindex j)).ι).comap
          (F.descentDef3 j hj.le ∣_ S.frozenCompl (F.reindex j))
        = (S'.ambientCenterTrace j).comap
            ((F.descentDef3 j hj.le ⁻¹ᵁ S.frozenCompl (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.aliveCenter_eq j, S.aliveCenter_eq (F.reindex j),
    ← map_eq_ker (S'.frozenCompl j).ι, ← map_eq_ker (S.frozenCompl (F.reindex j)).ι,
    F.frozenCompl_eq_preimage j hj, key, hcomap]

end ChartBaseChange

end Hironaka

end
