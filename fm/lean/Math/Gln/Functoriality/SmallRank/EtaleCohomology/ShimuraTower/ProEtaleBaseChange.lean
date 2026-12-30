import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem proEtBCSt : ProEtBCSt := by
  intro T S S' T' s g s' g' hs hpb
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hs
  let P : Over S ⥤ Over S' := Over.pullback g
  let e : Over.mk s' ≅ P.obj (Over.mk s) := Over.isoMk hpb.isoPullback (by simp [P])
  have hlim := (isLimitOfPreserves P hl).ofIsoLimit ((Cone.extendIso _ e.symm))
  refine ⟨I, inferInstance, inferInstance, F ⋙ P, _, ⟨hlim⟩, fun i => ⟨?_, ?_⟩⟩
  · have := (hF i).1
    exact (inferInstance : MorphismProperty.IsStableUnderBaseChange @Etale.{0}).of_isPullback (IsPullback.of_hasPullback (F.obj i).hom g) this
  · have := (hF i).2
    exact (inferInstance : MorphismProperty.IsStableUnderBaseChange @IsAffineHom.{0}).of_isPullback (IsPullback.of_hasPullback (F.obj i).hom g) this

end EtaleCohomologyTheory
