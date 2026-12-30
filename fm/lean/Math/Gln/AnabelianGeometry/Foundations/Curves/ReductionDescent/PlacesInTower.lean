import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.InductionHypothesis
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem comap_algebraMap_valuation_lt_one_iff {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (B : ValuationSubring F') (x : F) :
    (B.comap (algebraMap F F')).valuation x < 1 ↔ B.valuation (algebraMap F F' x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact PadicSections.H.comap_algebraMap_valuation_lt_one_iff₂ B hx

theorem isUnif_algebraMap_of_isUnif_algebraMap {E K F' : Type} [Field E] [Field K] [Field F'] [Algebra E K]
    [Algebra K F'] [Algebra E F'] (W : HPlace E F') (V : HPlace E K)
    (hV : V.1 = W.1.comap (algebraMap K F')) (t0 : K) (ht0 : IsUnif W (algebraMap K F' t0))
    (t : K) (ht : IsUnif V t) : IsUnif W (algebraMap K F' t) := by
  have ht1 := ht.1
  rw [hV] at ht1
  refine ⟨(comap_algebraMap_valuation_lt_one_iff W.1 t).1 ht1, fun a ha => ?_⟩
  have h1 := ht0.2 a ha
  have h2 : V.1.valuation t0 < 1 := by rw [hV]; exact (comap_algebraMap_valuation_lt_one_iff W.1 t0).2 ht0.1
  have h3 := ht.2 t0 h2
  have htne : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  rw [hV] at h3
  exact h1.trans ((PadicSections.H.comap_algebraMap_valuation_le_iff₂ W.1 htne).1 h3)

variable {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F']
  [Algebra E F'] [IsScalarTower E F F'] [FiniteDimensional F F']

instance intermediateField_isScalarTower_constants (K : IntermediateField F F') : IsScalarTower E K F' :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isIntegral_intermediateField_elem (K : IntermediateField F F') : ∀ x : K, IsIntegral F x :=
  fun x => Algebra.IsIntegral.isIntegral x

theorem isIntegral_over_intermediateField (K : IntermediateField F F') : ∀ x : F', IsIntegral K x :=
  fun x => Algebra.IsIntegral.isIntegral x

theorem isUnramifiedOffPlaces_of_intermediateField (S : Set (HPlace E F)) (hu : ∀ P : HPlace E F, ∃ t, IsUnif P t)
    (K : IntermediateField F F') (h : IsUnramifiedOffPlaces S F') :
    IsUnramifiedOffPlaces (K := E) (F := K) (PlacesOverSet (K := E) (F := F) (F' := K) S) F' := by
  intro W V hVS hV t ht
  let P : HPlace E F := PadicSections.H.YFixQuotA.res (isIntegral_intermediateField_elem K) V
  have hPV : P.1 = V.1.comap (algebraMap F K) := rfl
  have hPS : P ∉ S := fun hP => hVS ⟨P, hP, hPV.symm⟩
  have hPW : P.1 = W.1.comap (algebraMap F F') := by
    rw [hPV, hV, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨t0, ht0⟩ := hu P
  have h0 := h W P hPS hPW t0 ht0
  rw [IsScalarTower.algebraMap_apply F K F'] at h0
  exact isUnif_algebraMap_of_isUnif_algebraMap W V hV _ h0 t ht

theorem placesOverSet_intermediateField (S : Set (HPlace E F)) (K : IntermediateField F F') :
    PlacesOverSet (K := E) (F := K) (F' := F') (PlacesOverSet (K := E) (F := F) (F' := K) S) =
      PlacesOverSet (K := E) (F := F) (F' := F') S := by
  ext P'
  constructor
  · rintro ⟨V, ⟨P, hP, hVP⟩, hP'V⟩
    refine ⟨P, hP, ?_⟩
    rw [IsScalarTower.algebraMap_eq F K F', ← ValuationSubring.comap_comap, hP'V, hVP]
  · rintro ⟨P, hP, hP'P⟩
    refine ⟨PadicSections.H.YFixQuotA.res (isIntegral_over_intermediateField K) P', ⟨P, hP, ?_⟩, rfl⟩
    rw [← hP'P, IsScalarTower.algebraMap_eq F K F', ← ValuationSubring.comap_comap]
    rfl

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def ReductionDatumCongrSet {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S T : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S) (h : S = T) : GoodReductionWithPlaces E O F Fb T where
  Gr := R.Gr
  nd := R.nd
  h := R.h
  hd := R.hd
  hp := R.hp
  fin := h ▸ R.fin
  inj := h ▸ R.inj

theorem reductionDatumCongrSet_redSet {E : Type} [Field E] {O : ValuationSubring E} {F : Type}
    [Field F] [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S T : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S) (h : S = T) :
    (ReductionDatumCongrSet R h).redSet = R.redSet := by
  subst h; rfl

end G
end PadicSections
