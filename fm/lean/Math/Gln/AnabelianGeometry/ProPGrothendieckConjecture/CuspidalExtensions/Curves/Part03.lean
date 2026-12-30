import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem curves_FE_of_CU : HyperbolicSurfaceCuspLemma → FillingLastCuspLemma := by
  classical
  intro _ p _ g n B F E _ _ _ _ _ _ _ _ _ χ M P E' _ _ _ _ _ _ r A C i S b ε π _ _ ⟨ic, hg, hχ, hε, hπ, hb, hi⟩
  let S₀ := Finset.univ.image (b ∘ Fin.castSucc)
  have mS : ∀ V, V ∈ S₀ ↔ ∃ a, (b ∘ Fin.castSucc) a = V := fun V => by simp [S₀]
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π₀, h₀⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S₀
  obtain ⟨q, q1, q2, q3, q4⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.capping_quotient_holds p C.k C.M C.Ω Q P π₀ π S₀ S ε _ b _ h₀ hπ
    (fun V hV => by obtain ⟨a, h⟩ := (mS V).1 hV; exact (hb.2.1 V).2 ⟨_, h⟩) hε hb
  have c1 : A.φ (A.N.S.c (Fin.last n) (ofAdd 1)) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  refine ⟨S₀, A.f.continuous.comp ic, hg, fun γ => (congrArg χ (A.base _)).trans (hχ γ), hε,
    ⟨A.φ.continuous.comp hπ.1, A.onto.comp hπ.2.1, fun γ => ?_⟩, ⟨hb.1.comp (Fin.castSucc_injective n), mS, fun a => ?_⟩,
    fun γ => (congrArg A.f (hi γ)).trans (A.fj _)⟩
  · rw [← h₀.2.2, ← q2]
    refine ⟨fun h => ?_, fun h => eq_of_forall_openNormal_quotient_eq fun V => ?_⟩
    · refine closure_minimal (t := (q.ker : Set P)) (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal ?_))
        (isClosed_eq q1 continuous_const) (A.ker.le h)
      rintro _ rfl
      refine q3 _ fun h => ?_
      obtain ⟨a, h⟩ := (mS _).1 h
      exact Fin.castSucc_ne_last a (hb.1 h)
    · have := finite_quotient_openNormalSubgroup V
      obtain ⟨t, -, ht⟩ := q4 _ ((QuotientGroup.mk' V.toSubgroup).comp A.φ.toMonoidHom) (isPGroup_quotient_of_Pp M.S.pro V) ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous A.φ.continuous) fun a ha => by
        induction a using Fin.lastCases with
        | last => exact (congrArg _ c1).trans (map_one (QuotientGroup.mk' V.toSubgroup))
        | cast a => exact absurd ((mS _).2 ⟨a, rfl⟩) ha
      refine (ht _).symm.trans ?_
      rw [h, map_one, map_one]
  · obtain ⟨ν, h1, h2⟩ := hb.2.2 a.castSucc
    exact ⟨ν, h1, (A.φ.toMonoidHom.map_isConj h2).trans (A.old a).symm⟩
end ProPGrothendieck.CuspidalExtension
