import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
set_option backward.isDefEq.respectTransparency false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
theorem unramifiedTwist_iff_local {K : Fld} [NumberField K] [IsCMField K] (fd : PolarisedDeformation.Fd K) {n : ℕ} (π₁ π₂ : Cusp K (Fin n))
    {w : Pl K} {P : Ideal Zb} (o : Ov w P) : PolarisedDeformation.IsUnramifiedTwistAt π₁ π₂ P ↔ DefiniteUnitaryGroup.IsUnramifiedTwist (π₁.loc w) (π₂.loc w) := by
  obtain ⟨hP, rfl⟩ := (liesOver_iff_exists w P).1 o
  exact (dict K fd).2.2.2.2.2.2.1 n _ _ P hP

theorem unitaryDatumMembership : MemP := by
  intro l a _ K _ _ ι T π' cx wx ok x
  obtain ⟨-, -, fd, -, -, cs, -, tw⟩ := ok
  obtain ⟨⟨π, Pi⟩, -, hb, hf, ht⟩ := x
  have D := dict K fd
  have cP : PolarisedDeformation.IsUnitaryConjSelfDual Pi := ⟨hb.unit, inferInstance, hb.conjSelfDual₂⟩
  refine ⟨cP, hb.wt, fun P hP hs => ?_, fun P hP ho => ?_⟩
  · have o : Ov (PolarisedDeformation.pt K P hP).v P := (liesOver_iff_exists _ P).2 ⟨hP, rfl⟩
    have e : conjPlace K (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt K P hP).v :=
      by_contra fun h => hs ((D.2.2.2.2.1 _ P o).2 h)
    exact ⟨hP, hb.inert _ e ⟨_, cx.hyp _ e, hf _ e⟩⟩
  · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at ho
    obtain ⟨t, htT, g, hg, rfl⟩ := ho
    obtain ⟨hPt, ew⟩ := tw ⟨t, htT⟩
    obtain ⟨σ', hl, χ, h1, h2⟩ := ht ⟨t, htT⟩
    have ri := (locU K a Pi _).2 σ' (hb.div _ ((cx.wS _).2 ⟨_, .inl rfl⟩) σ' hl)
    have o : Ov (cx.w ⟨t, htT⟩) t := (liesOver_iff_exists _ _).2 ⟨hPt, ew.symm⟩
    exact uTc K a Pi π' t fd cP cs ((unramifiedTwist_iff_local fd _ _ o).2 ⟨χ, h1, AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy ri) h2⟩) g hg

theorem unitaryDatumDescent (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hLo : PolarisedDeformation.K.Lo) : UnitaryDatumDescent₂ := by
  intro l a _ K _ _ ι T π' cx wx ok σ h
  obtain ⟨oa, a1, fd, reps, -, cs, tt, tw⟩ := ok
  have D := dict K fd
  have a0 : 0 < a := by omega
  have uni := h.conjSelfDual₂.1
  have cσ : UnitaryBaseChange.IsConjugateSelfDual₂ σ := let ⟨_, _, e⟩ := h.conjSelfDual₂; e
  have ov : ∀ t : T, Ov (cx.w t) t.1 := fun t =>
    let ⟨hP, e⟩ := tw t; (liesOver_iff_exists _ _).2 ⟨hP, e.symm⟩
  have hut : ∀ t : T, PolarisedDeformation.IsUnramifiedTwistAt σ π' t.1 := fun t =>
    h.ut t.1 (reps.1 _ t.2) fun ho => ho t.1 t.2 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have hsc : ∀ t : T, PolarisedDeformation.IsSupercuspidalAt₂ σ t.1 := fun t =>
    ((hLo a K σ t.1 a0 fd uni).2.2.2.2.2.2.2.2.2.1 π' cs.1 (hut t)).2.1 (tt t.1 t.2).2.2
  have sc : ∀ (w : Pl K) (P : Ideal Zb), Ov w P → PolarisedDeformation.IsSupercuspidalAt₂ σ P → AutomorphicRepresentationsGL.SC (σ.loc w) := fun w P o s => by
    obtain ⟨hP, rfl⟩ := (liesOver_iff_exists w P).1 o
    exact (D.2.2.2.2.2.2.2 a σ P hP).1 s
  have hS : ∀ w ∈ cx.S, AutomorphicRepresentationsGL.SC (σ.loc w) := by
    intro w hw
    obtain ⟨t, rfl | rfl⟩ := (cx.wS w).1 hw
    · exact sc _ _ (ov t) (hsc t)
    · obtain ⟨P', o'⟩ := D.2.2.1 (conjPlace K (cx.w t))
      obtain ⟨g, hg, rfl⟩ := (D.2.2.2.1 _ _ _ _ (ov t) o').2 (.inr rfl)
      exact sc _ _ o' (((hLo a K σ t.1 a0 fd uni).2.2.2.2.2.2.2.2.2.2 g hg h.conjSelfDual₂).2.2.1 (hsc t))
  have hI : ∀ w, conjPlace K w = w → (σ.loc w).Sph := fun w hw => by
    obtain ⟨P, o⟩ := D.2.2.1 w
    have ns : ¬ PolarisedDeformation.Spl K P := fun hs => (D.2.2.2.2.1 _ P o).1 hs hw
    obtain ⟨hP, rfl⟩ := (liesOver_iff_exists _ _).1 o
    exact (h.inert P hP ns).2
  obtain ⟨π, c1, c2, c3, c4⟩ := hD K cx.B a cx.C cx.S cx.A D.1 oa a1 cx.dat wx.lw σ uni cσ h.wt hS hI
  exact ⟨⟨(π, σ), c1, c2, fun v hv => c4 v hv _ (cx.hyp v hv), fun t =>
    ⟨_, c3 _ ((cx.wS _).2 ⟨t, .inl rfl⟩), (unramifiedTwist_iff_local fd _ _ (ov t)).1 (hut t)⟩⟩, rfl⟩
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
