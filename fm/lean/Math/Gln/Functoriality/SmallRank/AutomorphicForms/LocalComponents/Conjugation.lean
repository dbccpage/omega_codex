import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
open NumberField Matrix Filter Topology
noncomputable section
namespace AutomorphicRepresentationsGL
open SymplecticTransfer (rt)
theorem locConj (hF : FlathTheorem) (hI : T.Inv) (hC : T.Cusps) (hA : T.HeckeAbs) : T.LocConj := by
  intro K L _ _ _ _ σ n π' π v w ⟨e, ⟨_, c, c1, c2, c3⟩, h2⟩ ho
  obtain rfl : v = plE σ w := Over.eq ho
  have hc : ∀ x, c x = afH σ x := congrFun (ring_ext c1 continuous_finiteAdeleTransport fun a => (c2 a).trans (finiteAdeleTransport_algebraMap a).symm)
  have iso := (over_placeTransport σ w).equiv.choose_spec.1
  have ej : ∀ g, e (finitePlaceEmbeddingGL (plE σ w) g) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom g) := fun g => by
    refine (c3 _).trans (Prod.ext rfl (Loc.gl_ext fun u => ?_))
    have : Loc.cp u (GeneralLinearGroup.map c.toRingHom (finitePlaceEmbeddingGL (plE σ w) g).2) =
        GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom (Loc.cp (plE σ u) (finitePlaceEmbeddingGL (plE σ w) g).2) :=
      Units.ext (Matrix.ext fun a b => congrArg (ev u) (hc _))
    refine this.trans ?_
    by_cases z : u = w
    · subst z; rw [Loc.cp_jF_snd, Loc.cp_jF_snd]
    · rw [Loc.localComponent_finiteEmbedding_of_ne₂ z, Loc.localComponent_finiteEmbedding_of_ne₂ fun h => z ((plE σ).injective h), map_one]
  obtain ⟨g, j, j0, j1, j2⟩ := (locF_of_flath hF hI hC hA L n π w).1
  refine ⟨completionTransportEquiv σ w, iso, completionTransportEquiv_toV w, Loc.good_of g (LinearMap.id (R := ℂ)) Function.bijective_id
    (GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom) (SymplecticTransfer.glMap_cont iso.continuous) (fun x =>
      ⟨GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom x, by ext a b; simp⟩) (map_one _) 1 (by simp) (by simp)
      fun _ _ => (one_smul _ _).symm, LinearMap.funLeft ℂ ℂ e ∘ₗ j, fun z => j0 ?_,
    fun y => h2.ge ⟨_, j1 y, rfl⟩, fun x y => funext fun a => ?_⟩
  · ext y x
    simpa using congrFun (DFunLike.congr_fun z y) (e.symm x)
  · show j ((π.loc w).π _ y) (e a) = j y (e (a * _))
    rw [j2, map_mul, ej]; rfl
theorem locAll (hF : FlathTheorem) (hL : Langlands) : T.LocalComponentsAdmissible ∧ T.LocInf ∧ T.ComplexConjLocalComponents ∧ T.LocConj :=
  ⟨locF_of_flath hF inv cusps heckeAbs, locInf hF hL inv cusps heckeAbs, complexConjLocalComponents_of_flath hF hL inv heckeAbs conj,
    locConj hF inv cusps heckeAbs⟩
end AutomorphicRepresentationsGL
