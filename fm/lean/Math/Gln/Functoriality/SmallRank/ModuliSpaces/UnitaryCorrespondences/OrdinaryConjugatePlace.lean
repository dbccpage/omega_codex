import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.Strata
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InfiniteLevelPoints
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.OrdinaryConjugatePlace
open MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG

theorem ord_conj (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces₂) (hn : NilCalc) (oa : ObjAt) (lc : LevelStructureCalculus) (c : Cy) (w : c.D.I)
    {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : LocalDataAtPlace₂ c.D c.L w v) {x : c.A.Pts} {u : NaiveModuliObject₃ c.i c.κ}
    (h : c.AtK x u) : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u) ↔ c.L.IsOrdinaryAt₂ (c.L.c w) (underlyingSchemeWithAction u) := by
  obtain ⟨R⟩ := rl c w E v lw
  obtain ⟨y, rfl⟩ := DerivedPatching.InfiniteLevelPointLifts.pts_lift c x
  obtain ⟨q, hq⟩ := DerivedPatching.InfiniteLevelPointLifts.lift_p c oa lc y
  obtain ⟨p, -, rfl⟩ := R.surj y q hq
  have e := (rs _ _ c.L _ c.κ E v w c.i.t R.sys (DerivedPatching.ClosedPointObjects.lz c) lw.deg c.ht p).2.2.2.1
  have a := DerivedPatching.ClosedPointObjects.str_iff oa hn h (R.holds_at_field p)
  exact (a w).1.symm.trans (e.trans (a (c.L.c w)).1)
end DerivedPatching.OrdinaryConjugatePlace
namespace MiddleDegreeVanishing.HeckeCorrespondence
theorem ordSymC (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces₂) (hn : NilCalc) (oa : ObjAt) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) : OrdSymC := by
  intro c w x u h
  obtain ⟨E, _, _, v, ⟨lw⟩⟩ := c.lws w
  exact DerivedPatching.OrdinaryConjugatePlace.ord_conj rl rs hn oa lc c w lw h
end MiddleDegreeVanishing.HeckeCorrespondence
