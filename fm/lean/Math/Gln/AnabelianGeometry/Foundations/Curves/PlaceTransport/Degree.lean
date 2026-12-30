import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.Places

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N N' : Type} [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N']
  {thK : k ≃+* k} {th : N ≃+* N'}
  (hth : ∀ c, th (algebraMap k N c) = algebraMap k N' (thK c))

include hth

def placeRingSemilinearMap (V : HPlace k N) :
    V.ring →ₛₗ[thK.toRingHom] (semilinearPlaceMap thK th hth V).ring where
  toFun a := ⟨th a.1, by
    change th a.1 ∈ (semilinearPlaceMap thK th hth V).1
    rw [semilinearPlaceMap_mem hth, RingEquiv.symm_apply_apply]; exact a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp [Algebra.smul_def, hth])

def placeRingSemilinearInv (V : HPlace k N) :
    (semilinearPlaceMap thK th hth V).ring →ₛₗ[thK.symm.toRingHom] V.ring where
  toFun a := ⟨th.symm a.1, by
    have := a.2
    change a.1 ∈ (semilinearPlaceMap thK th hth V).1 at this
    rw [semilinearPlaceMap_mem hth] at this
    exact this⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp [Algebra.smul_def, semilinearPlaceMap_symm hth])

theorem max_comap_le_comap_placeRingSemilinearMap (V : HPlace k N) :
    (V.max).comap V.ring.subtype ≤ ((semilinearPlaceMap thK th hth V).max.comap
      (semilinearPlaceMap thK th hth V).ring.subtype).comap (placeRingSemilinearMap hth V) := by
  intro a ha
  change V.1.valuation a.1 < 1 at ha
  change (semilinearPlaceMap thK th hth V).1.valuation (th a.1) < 1
  have : (semilinearPlaceMap thK th hth V).1.valuation (th a.1) < (semilinearPlaceMap thK th hth V).1.valuation 1 := by
    rw [semilinearPlaceMap_lt_iff hth]; simpa using ha
  simpa using this

theorem max_comap_le_comap_placeRingSemilinearInv (V : HPlace k N) :
    ((semilinearPlaceMap thK th hth V).max).comap (semilinearPlaceMap thK th hth V).ring.subtype ≤
      ((V.max).comap V.ring.subtype).comap (placeRingSemilinearInv hth V) := by
  intro a ha
  change (semilinearPlaceMap thK th hth V).1.valuation a.1 < 1 at ha
  change V.1.valuation (th.symm a.1) < 1
  have : (semilinearPlaceMap thK th hth V).1.valuation a.1 < (semilinearPlaceMap thK th hth V).1.valuation 1 := by
    simpa using ha
  rw [semilinearPlaceMap_lt_iff hth] at this
  simpa using this

theorem placeRingSemilinearInv_map (V : HPlace k N) (a : V.ring) : placeRingSemilinearInv hth V (placeRingSemilinearMap hth V a) = a :=
  Subtype.ext (th.symm_apply_apply a.1)

theorem placeRingSemilinearMap_inv (V : HPlace k N) (a : (semilinearPlaceMap thK th hth V).ring) :
    placeRingSemilinearMap hth V (placeRingSemilinearInv hth V a) = a :=
  Subtype.ext (th.apply_symm_apply a.1)

theorem semilinearPlaceMap_deg (V : HPlace k N) : (semilinearPlaceMap thK th hth V).deg = V.deg := by
  let F := Submodule.mapQ _ _ (placeRingSemilinearMap hth V) (max_comap_le_comap_placeRingSemilinearMap hth V)
  let G := Submodule.mapQ _ _ (placeRingSemilinearInv hth V) (max_comap_le_comap_placeRingSemilinearInv hth V)
  let j : (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((semilinearPlaceMap thK th hth V).ring ⧸ (semilinearPlaceMap thK th hth V).max.comap
        (semilinearPlaceMap thK th hth V).ring.subtype) :=
    { toFun := F, invFun := G
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H a =>
          simp only [F, G, Submodule.mapQ_apply]
          rw [placeRingSemilinearInv_map]
      right_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H a =>
          simp only [F, G, Submodule.mapQ_apply]
          rw [placeRingSemilinearMap_inv]
      map_add' := map_add F }
  have hr := rank_eq_of_equiv_equiv (R := k) (R' := k) thK j thK.bijective
    (fun r m => map_smulₛₗ F r m)
  unfold HPlace.deg Module.finrank
  rw [hr]

end MarkedCurveModel
end G
end PadicSections
