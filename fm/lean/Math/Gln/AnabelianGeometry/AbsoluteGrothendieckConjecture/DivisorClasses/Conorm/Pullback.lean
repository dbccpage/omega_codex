import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Degree

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C

theorem cst_of_adm {k k' : Type} [Field k] [Field k'] {X : Cv k} {Z : Cv k'} {a : X.F →+* Z.F} (h : Adm a) :
    MapsConstantsToConstants a := h.1.elim fun _ hτ => cst_of_semi hτ

theorem adm_of_semi {k k' : Type} [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] {X : Cv k} {Z : Cv k'}
    {τ : k → k'} (hτ : Function.Surjective τ) {a : X.F →+* Z.F} (h : Semi (X := X) (Y := Z) τ a) : Adm a :=
  ⟨⟨τ, h⟩, trans_semi hτ h trans_X⟩

theorem conormProperties_holds : PullbackProperties := by
  intro k k' _ _ _ _ X Z a h
  have ha := cst_of_adm h
  refine ⟨isPull_pull_of_mapsConstantsToConstants ha, fun E => ⟨divisorConorm₂ a E, (pull_iff_eq_divisorConorm a E _).2 rfl, fun D hD => (pull_iff_eq_divisorConorm a E D).1 hD⟩,
    fun f E D hE hD => ?_, fun k'' _ _ U b hb => ⟨⟨?_, ?_⟩, divisorClass_pull_comp ha (cst_of_adm hb)⟩⟩
  · rw [(pull_iff_eq_divisorConorm a E D).1 hD]
    exact con_isDiv ha hE
  · obtain ⟨τ, hτ⟩ := h.1
    obtain ⟨τ', hτ'⟩ := hb.1
    exact ⟨τ' ∘ τ, fun c => by rw [RingHom.comp_apply, hτ c, hτ' (τ c)]; rfl⟩
  · exact transcendental_map_of_mapsConstantsToConstants (cst_of_adm hb) hb.2 h.2

theorem actionOnCurveDatum_holds₂ : ActionOnCurveDatum := by
  intro k _ _ X
  refine ⟨divisorClass_pull_id, fun τ σ h => ⟨adm_of_semi τ.surjective h, fun τ' σ' h' => ?_⟩⟩
  exact divisorClass_pull_comp (X := X) (Z := X) (U := X) (a := (σ' : X.F ≃+* X.F).toRingHom)
    (b := (σ : X.F ≃+* X.F).toRingHom) (cst_of_semi h') (cst_of_semi h)

end AbsoluteGrothendieck.CurvePicardCorrespondences
