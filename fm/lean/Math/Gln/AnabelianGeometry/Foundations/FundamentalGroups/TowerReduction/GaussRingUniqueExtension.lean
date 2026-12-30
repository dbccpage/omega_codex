import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem gaussRing_existsUnique_extension (hSO : RankOneOverPlace) (hU : TrivialInertiaIffUnramified) (hDir : TowerLayersDirected) :
    GaussRingUniqueExtension := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hGL R hRG
  obtain ⟨B, hB⟩ := exists_valuationSubring_comap_algebraMap_eq (M := twT A F AA l (ConstantAndGenericPlaces k L A F S)) G.A
  refine ⟨B, hB, fun B' hB' => ?_⟩
  obtain ⟨hset, -, -⟩ := hSO k L A hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 O z hO
  have hA : IsAlgClosed A := hb.2.2.1
  have hlA : (l : A) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k A (l : k) = 0 := by rw [map_natCast]; exact h
    exact (algebraMap k A).injective (by rw [this, map_zero])
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hl0
    have h2 : algebraMap (IsLocalRing.ResidueField O) L (l : IsLocalRing.ResidueField O) = 0 := by
      rw [h, map_zero]
    rw [map_natCast] at h2
    exact (algebraMap k L).injective (by rw [map_natCast, h2, map_zero])
  letI : Algebra A AA := ((algebraMap F AA).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F AA := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ext x
  obtain ⟨E, hfd, hgal, hdeg, hunr, hxE⟩ := hDir A F AA l ⟨hA, G.fun_F, hAA, halg, hl, hlA⟩
    (ConstantAndGenericPlaces k L A F S) {(x : AA)} (by simp)
  have hxE' : (x : AA) ∈ E := hxE _ (Finset.mem_singleton_self _)
  have hle : E ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    le_iSup_of_le (ι := {E : IntermediateField F AA // FiniteDimensional F E ∧ IsGalois F E ∧
      (∃ a : ℕ, Module.finrank F E = l ^ a) ∧ twUnramOff A F AA (ConstantAndGenericPlaces k L A F S) E})
      (f := fun E => E.1) ⟨E, hfd, hgal, hdeg, hunr⟩ le_rfl
  have hcu : IsUnramifiedOffPlaces (ConstantAndGenericPlaces k L A F S) E :=
    (hU A F AA l hA G.fun_F hl hlA (ConstantAndGenericPlaces k L A F S) E hfd hgal hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', -, -, -, huniq, -⟩ :=
    unramifiedTowerHasGoodReduction_holds A O F L (ConstantAndGenericPlaces k L A F S) l hset hl hlR R E hdeg hcu
  let ι : E →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) := (IntermediateField.inclusion hle).toRingHom
  have hres : ∀ B0 : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      B0.comap (algebraMap F _) = G.A → B0.comap ι = R'.Gr.A := by
    intro B0 hB0
    apply huniq
    rw [ValuationSubring.comap_comap, hRG]
    exact hB0
  have e := (hres B' hB').trans (hres B hB).symm
  have hx : ι ⟨x, hxE'⟩ = x := Subtype.ext rfl
  constructor
  · intro h
    have : (⟨x, hxE'⟩ : E) ∈ B'.comap ι := by show ι _ ∈ B'; rw [hx]; exact h
    rw [e] at this
    have h2 : ι ⟨x, hxE'⟩ ∈ B := this
    rwa [hx] at h2
  · intro h
    have : (⟨x, hxE'⟩ : E) ∈ B.comap ι := by show ι _ ∈ B; rw [hx]; exact h
    rw [← e] at this
    have h2 : ι ⟨x, hxE'⟩ ∈ B' := this
    rwa [hx] at h2

end G
end PadicSections
