import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex

namespace ProjAux

theorem isZero_succ_of_subsingleton {R G : Type} [CommRing R] [Group G] [Subsingleton G]
    (B : Rep.{0} R G) (n : ℕ) : IsZero (groupHomology B (n + 1)) := by
  have : Projective (Rep.trivial R G R) :=
    Projective.of_iso (Rep.mkIso (Representation.ofMulActionSubsingletonEquivTrivial R G G))
      (inferInstance : Projective (Rep.leftRegular R G))
  exact IsZero.of_iso (Rep.isZero_Tor_succ_of_projective B (Rep.trivial R G R) n)
    (groupHomologyIsoTor B (n + 1))

end ProjAux

theorem isZero_proj {R G : Type} [CommRing R] [Group G] (P : Rep.{0} R G) [Projective P] (n : ℕ) :
    IsZero (groupHomology P (n + 1)) := by
  let adj := Rep.indResAdjunction R (⊥ : Subgroup G).subtype
  let ε := adj.counit.app P
  have : Epi ε := adj.counit_epi_of_R_faithful P
  have hs : Projective.factorThru (𝟙 P) ε ≫ ε = 𝟙 P := Projective.factorThru_comp _ _
  have hZ : IsZero (groupHomology (Rep.ind (⊥ : Subgroup G).subtype
      (Rep.res (⊥ : Subgroup G).subtype P)) (n + 1)) :=
    IsZero.of_iso (ProjAux.isZero_succ_of_subsingleton _ n) (groupHomology.indIso ⊥ _ (n + 1))
  let F := groupHomology.functor R G (n + 1)
  have h2 : F.map (Projective.factorThru (𝟙 P) ε) ≫ F.map ε = 𝟙 (F.obj P) := by
    rw [← F.map_comp, hs, F.map_id]
  rw [IsZero.iff_id_eq_zero]
  show 𝟙 (F.obj P) = 0
  have h3 : F.map (Projective.factorThru (𝟙 P) ε) = 0 := hZ.eq_of_tgt _ _
  rw [← h2, h3, zero_comp]

section Desc
variable {R G : Type} [CommRing R] [Group G] (K : Subgroup G) [K.Normal]

namespace ProjAux

def desc {X : Rep.{0} R G} {Y : Rep.{0} R (G ⧸ K)}
    (ψ : X ⟶ (Rep.resFunctor (QuotientGroup.mk' K)).obj Y) :
    (Rep.quotientToCoinvariantsFunctor R K).obj X ⟶ Y :=
  Rep.ofHom ⟨Representation.Coinvariants.lift _ ψ.hom.toLinearMap (fun s => by
      ext x
      have h := Rep.hom_comm_apply ψ (s : G) x
      have h1 : (QuotientGroup.mk' K) (s : G) = 1 := (QuotientGroup.eq_one_iff _).2 s.2
      simp only [MonoidHom.coe_comp, Function.comp_apply, h1, map_one,
        Module.End.one_apply] at h
      simpa using h), fun g => by
      induction g using QuotientGroup.induction_on with
      | H g =>
        ext x
        have h := Rep.hom_comm_apply ψ g x
        simpa using h⟩

theorem desc_mk {X : Rep.{0} R G} {Y : Rep.{0} R (G ⧸ K)}
    (ψ : X ⟶ (Rep.resFunctor (QuotientGroup.mk' K)).obj Y) (x : X) :
    (desc K ψ).hom (Representation.Coinvariants.mk _ x) = ψ.hom x := rfl

end ProjAux

theorem projective_quotientToCoinvariants (P : Rep.{0} R G) [Projective P] :
    Projective ((Rep.quotientToCoinvariantsFunctor R K).obj P) where
  factors {E X} f e he := by
    have : Epi ((Rep.resFunctor (QuotientGroup.mk' K)).map e) := Functor.map_epi _ _
    obtain ⟨g, hg⟩ := Projective.factors (P := P)
      (Rep.toCoinvariantsMkQ P K ≫ (Rep.resFunctor (QuotientGroup.mk' K)).map f)
      ((Rep.resFunctor (QuotientGroup.mk' K)).map e)
    refine ⟨ProjAux.desc K g, ?_⟩
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
    have h := congrArg (fun φ => φ.hom x) hg
    exact h

end Desc

end ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex
