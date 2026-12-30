import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SpecialFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ProjectiveLineComparisonLemmas
variable {Λ : Type} [CommRing Λ]

theorem isIso_spc_of_homeomorph {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] (e : T' ≃ₜ T) :
    IsIso (spc (e : C(T', T))) := by
  refine ⟨spc (e.symm : C(T, T')), ?_, ?_⟩
  · rw [spc_comp_spc, ← spc_id_eq_id]; congr 1; ext t; simp
  · rw [spc_comp_spc, ← spc_id_eq_id]; congr 1; ext t; simp

theorem acyclic_stc_of_homeomorph {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] (e : T' ≃ₜ T) (M : ModuleCat.{0} Λ)
    (h : (DerivedArrowOver.cst (specStructureMap T) M).Acyc) : (DerivedArrowOver.cst (specStructureMap T') M).Acyc := by
  have := isIso_spc_of_homeomorph e
  have h2 := (DerivedArrowOver.cst_acyc_iso (spc (e : C(T', T))) M).comp h (d := 0) (spc_comp_stc _) (by simp)
  rwa [DerivedArrowOver.cst_comp] at h2

theorem acyc_of_map {X Y : SmallScheme₂} {f : X ⟶ Y} (h : AcycMap Λ f) (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst f M).Acyc :=
  h.acyc (DerivedArrowOver.cst_isCartesianOfDegree M) (bounded_single₂ _)

theorem acyclic_of_isAbsolutelyIntegrallyClosed {n : ℕ} [Tor Λ n] {Y : SmallScheme₂} {L : Type} [Field L] {η : Sp L ⟶ Y} (h : IsAbsolutelyIntegrallyClosed η) (g : Y ⟶ Sp ℂ)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst g M).Acyc := by
  have : IsAlgClosed L := h.cl
  have h1 : (DerivedArrowOver.cst η M).Acyc := (h.isPush M).acyc
  have h2 : (DerivedArrowOver.cst (η ≫ g) M).Acyc := (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (DerivedArrowOver.cst_isCartesianOfDegree M)
  rw [← DerivedArrowOver.cst_comp M rfl] at h2
  exact DerivedArrowOver.Acyc.of_comp_left _ _ h2 h1

end ProjectiveLineComparisonLemmas
open ProjectiveLineComparisonLemmas

theorem comparisonProjectiveLine_of_gabber (n : ℕ) (Λ : Type) [CommRing Λ] [Tor Λ n] (hInt : StInt) (hRel : StRel Λ) (hC0 : ComparisonIntegralOverComplex Λ) (hPT : ComplexPointsArePlaces)
    (hTopo : PlaceSpaceAcyclic Λ n) : ComparisonProjectiveLine Λ n := by
  intro Q T _ _ ε hε
  have : IsQuasiCompactSeparated (Sp ℂ) := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated (SpecContinuousFunctions T) := IsQuasiCompactSeparated.of_isAffine
  have : IsQuasiCompactSeparated Q.P := IsQuasiCompactSeparated.of_hom Q.p
  refine gabber (n := n) ε ?_
  intro Y Z' L _ η ν _ a' ν' hη sq M
  obtain ⟨T', _, _, ε', φ, hε', hw, -⟩ := hInt T Q.P Y Q.p ε ν hε
  have key : (DerivedArrowOver.cst ε' M).Acyc := by
    obtain ⟨hfin, hinf⟩ := hPT Q Y L η ν hη
    rcases (Set.range ν).finite_or_infinite with hf | hf
    · obtain ⟨g, hg, e⟩ := hfin hf
      subst e
      exact acyc_of_map (hC0 Y _ T' ε' hε') M
    · obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hinf hf T' ε' hε'
      have h1 : (DerivedArrowOver.cst (specStructureMap T') M).Acyc := acyclic_stc_of_homeomorph e M (hTopo K hK M)
      rw [← DerivedArrowOver.cst_comp M hε'.ovr] at h1
      exact DerivedArrowOver.Acyc.of_comp_right _ _ h1 (acyclic_of_isAbsolutelyIntegrallyClosed (n := n) hη _ M)
  let r : SpecContinuousFunctions T' ⟶ Z' := sq.lift (spc φ) ε' hw
  have hr₁ : r ≫ ν' = spc φ := sq.lift_fst _ _ _
  have hr₂ : r ≫ a' = ε' := sq.lift_snd _ _ _
  have hr : AcycMap Λ r := by
    refine hRel T T' Y Q.P Z' Q.p ν ε ε' φ a' ν' r (universalPushforwardBaseChange_integral ν) hε hε' sq.flip hr₂ hr₁ ?_
    intro y F i q hq W _ _ e he
    have : IsIntegralHom q := MorphismProperty.of_isPullback hq inferInstance
    exact hC0 F q W e he
  have h3 := acyc_of_map hr M
  rw [← hr₂, ← DerivedArrowOver.cst_comp M rfl] at key
  exact DerivedArrowOver.Acyc.of_comp_left _ _ key h3
end UniformisedCohomology
