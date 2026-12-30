import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
namespace ArtinAllFields.Top
open ArtinSoluble ArtinSoluble.CA IsLocalRing

theorem ResolutionSupport.complete {A R : Type} [CommRing A] [CommRing R] [IsCNL R] (x : A →+* R) {I : Ideal A} (le : I ≤ (maximalIdeal R).comap x) :
    IsAdicComplete (I.map x) R := complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _)
  ((Ideal.map_le_of_le_comap le).trans Ideal.le_radical)

theorem ResolutionSupport.exists_flat {A R : Type} [CommRing A] [IsNoetherianRing A] [IsCM A] [CommRing R] [IsCNL R] (x : A →+* R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsCM B) (y : A →+* B) (g : B →+* R), IsLocalHom g ∧ y.Flat ∧ x = g.comp y := by
  let P := (maximalIdeal R).comap x
  obtain ⟨B, _, _, y, cpl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCM B) (y : A →+* B), AdicCompletionLimits.IsLocalisedAdicCompletion P P.primeCompl y :=
    ⟨_, _, by infer_instance, _, AdicCompletionLimits.isCpl P P.primeCompl (Localization.AtPrime P)⟩
  obtain ⟨_, mx, -⟩ := cpl.isLocalRing le_rfl
  have := cpl.noetherian
  have : IsAdicComplete (maximalIdeal B) B := mx ▸ cpl.complete
  obtain ⟨g, hg⟩ := cpl.lift (y := x) ⟨ResolutionSupport.complete x le_rfl, fun a h => not_not.1 h⟩
  exact ⟨B, _, {}, ‹_›, y, g, ((local_hom_TFAE g).out 3 1).1 (by rw [← mx, Ideal.map_map, ← hg]; exact Ideal.map_comap_le), cpl.flat, hg⟩

theorem exists_flat_pt (p : ℕ) [Fact p.Prime] {O Γ R : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    [CommRing R] [IsCNL R] (x : Pt O Γ R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsCM B) (y : Pt O Γ B) (g : B →+* R), IsLocalHom g ∧ y.Flat ∧ x = y.map g := by
  have : IsPrincipalIdealRing O :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : IsCM O := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have := IsCM.iwasawa (A := O) (p := p) Γ
  exact ResolutionSupport.exists_flat x
end ArtinAllFields.Top
