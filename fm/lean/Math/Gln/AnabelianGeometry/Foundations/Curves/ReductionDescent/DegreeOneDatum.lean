import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.ReductionDatum
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.InductionHypothesis

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem algebraMap_surjective_of_finrank_eq_one {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (h : Module.finrank F F' = 1) : Function.Surjective (algebraMap F F') := by
  intro w
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : F') one_ne_zero).1 h w
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩

def AlgEquivOfFinrankEqOne {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F']
    [Algebra E F'] [IsScalarTower E F F'] (h : Module.finrank F F' = 1) : F ≃ₐ[E] F' :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom E F F')
    ⟨(algebraMap F F').injective, algebraMap_surjective_of_finrank_eq_one h⟩

theorem algEquivOfFinrankEqOne_apply {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F]
    [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (h : Module.finrank F F' = 1) (x : F) :
    AlgEquivOfFinrankEqOne (E := E) h x = algebraMap F F' x := rfl

theorem placeMapAlgEquiv_of_finrank_eq_one {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F]
    [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (h : Module.finrank F F' = 1)
    (P' : HPlace E F') :
    (PlaceMapAlgEquiv (AlgEquivOfFinrankEqOne (E := E) h).symm P').1 =
      P'.1.comap (algebraMap F F') := by
  ext x
  rw [placeMapAlgEquiv_mem, ValuationSubring.mem_comap, AlgEquiv.symm_symm,
    algEquivOfFinrankEqOne_apply]

theorem mem_placesOverSet_iff_of_finrank_eq_one {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F]
    [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] (h : Module.finrank F F' = 1)
    (S : Set (HPlace E F)) (P' : HPlace E F') :
    P' ∈ PlacesOverSet S ↔ PlaceMapAlgEquiv (AlgEquivOfFinrankEqOne (E := E) h).symm P' ∈ S := by
  constructor
  · rintro ⟨P, hP, hc⟩
    have : PlaceMapAlgEquiv (AlgEquivOfFinrankEqOne (E := E) h).symm P' = P :=
      Subtype.ext ((placeMapAlgEquiv_of_finrank_eq_one h P').trans hc)
    rw [this]; exact hP
  · intro hP
    exact ⟨_, hP, (placeMapAlgEquiv_of_finrank_eq_one h P').symm⟩

def ReductionDatumOfDegreeOne {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S)
    {F' : Type} [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    (hF : Module.finrank F F' = 1) : GoodReductionWithPlaces E O F' Fb (PlacesOverSet S) where
  Gr := GoodReductionMapAlgEquiv R.Gr (AlgEquivOfFinrankEqOne hF)
  nd := noDefect_goodReductionMapAlgEquiv R.Gr _ R.nd
  h := degreeOnePlaceReductionUnique_mapAlgEquiv R.Gr _ R.h
  hd D' hD' := by
    rw [← symm_div (AlgEquivOfFinrankEqOne hF) D', goodReductionMapAlgEquiv_redDiv2 _ _ R.h]
    apply R.hd
    rw [← div0_iff (AlgEquivOfFinrankEqOne hF), symm_div]
    exact hD'
  hp D' hD' := by
    rw [← symm_div (AlgEquivOfFinrankEqOne hF) D', goodReductionMapAlgEquiv_redDiv2 _ _ R.h]
    apply R.hp
    rw [← divisorCongr_mem_Prin_iff (AlgEquivOfFinrankEqOne hF), symm_div]
    exact hD'
  fin := by
    refine (R.fin.image (PlaceCongr (AlgEquivOfFinrankEqOne hF))).subset ?_
    intro P' hP'
    exact ⟨_, (mem_placesOverSet_iff_of_finrank_eq_one hF S P').1 hP', placeMapAlgEquiv_apply_symm_apply _ P'⟩
  inj P' hP' Q' hQ' W hPW hQW := by
    have hP := (mem_placesOverSet_iff_of_finrank_eq_one hF S P').1 hP'
    have hQ := (mem_placesOverSet_iff_of_finrank_eq_one hF S Q').1 hQ'
    rw [← placeMapAlgEquiv_apply_symm_apply (AlgEquivOfFinrankEqOne hF) P',
      goodReductionMapAlgEquiv_redAt_iff] at hPW
    rw [← placeMapAlgEquiv_apply_symm_apply (AlgEquivOfFinrankEqOne hF) Q',
      goodReductionMapAlgEquiv_redAt_iff] at hQW
    have := R.inj _ hP _ hQ W hPW hQW
    rw [← placeMapAlgEquiv_apply_symm_apply (AlgEquivOfFinrankEqOne hF) P',
      ← placeMapAlgEquiv_apply_symm_apply (AlgEquivOfFinrankEqOne hF) Q', this]

end G
end PadicSections
