import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.PlaceValues
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueInclusion
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_hasValueAtPoint_of_mem {k₁ F : Type} [Field k₁] [IsAlgClosed k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (W : ValuationSubring F) {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (res : W →+* Fb) (hsurj : Function.Surjective res)
    (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
      res ⟨_, h⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (hfun : IsFunField (IsLocalRing.ResidueField O) Fb)
    (u : ValuationSubring F) (hu : u < W) (hO : u.comap (algebraMap k₁ F) = O) (x : F) (hx : x ∈ u) :
    ∃ c : k₁, c ∈ O ∧ hasValueAtPoint u x c := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := grdDataExGlueA_algClosed O
  set P := reductionPlaceOfPoint O W res hsurj hker hcomp u hu hO with hP
  have hxW : x ∈ W := hu.le hx
  have hmem : res ⟨x, hxW⟩ ∈ P.1 :=
    (reductionImageValuationRing_mem W res hsurj hker u hu.le ⟨x, hxW⟩).2 hx
  have hdeg : P.deg = 1 := HR.place_deg_eq_one hfun P
  obtain ⟨cb, hcb⟩ := exists_const_valuation_sub_lt_one₂ P hdeg (res ⟨x, hxW⟩) ((P.1.valuation_le_one_iff _).2 hmem)
  obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective cb
  refine ⟨(c0 : k₁), c0.2, ?_⟩
  exact (reduction_valuation_sub_lt_one_iff_hasValueAtPoint O W res hsurj hker hcomp u hu hO x c0).1 ⟨hxW, hcb⟩

theorem exists_value_at_point {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ}
    (O : ValuationSubring k₁) (z : F) (hS : GrdSet (k₁ := k₁) p z) (u : ValuationSubring F)
    (hu : u ∈ pointsBelowGaussRings O z) (x : F) (hx : x ∈ u) : ∃ c : k₁, c ∈ O ∧ hasValueAtPoint u x c := by
  have : IsAlgClosed k₁ := hS.1
  obtain ⟨hO, W, hW, huW⟩ := hu
  obtain ⟨ι, _, Wv, Fb, _, _, res, hD, -⟩ := GrdDataEx_holds k₁ F p O z hS
  obtain ⟨i, rfl⟩ := hD.2.2.1 W hW
  obtain ⟨hsurj, hker, hcomp, hfun⟩ := hD.2.2.2 i
  exact exists_hasValueAtPoint_of_mem O (Wv i) (res i) hsurj hker hcomp hfun u huW hO x hx

end G
end PadicSections
