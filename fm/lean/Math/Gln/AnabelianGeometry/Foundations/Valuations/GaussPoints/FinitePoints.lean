import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.PlaceValues
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueInclusion
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem finite_points_valuation_lt_one₂ {k₁ F : Type} [Field k₁] [IsAlgClosed k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (W : ValuationSubring F) {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (res : W →+* Fb) (hsurj : Function.Surjective res)
    (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
      res ⟨_, h⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (hfun : IsFunField (IsLocalRing.ResidueField O) Fb) (y : F) (hy : W.valuation y = 1) :
    {u : ValuationSubring F | u < W ∧ u.comap (algebraMap k₁ F) = O ∧ u.valuation y < 1}.Finite := by
  classical
  have : IsAlgClosed (IsLocalRing.ResidueField O) := grdDataExGlueA_algClosed O
  have hyW : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
  have hry : res ⟨y, hyW⟩ ≠ 0 := by
    intro h; have := (hker _).1 h; rw [hy] at this; exact lt_irrefl _ this
  let f : ValuationSubring F → Option (HPlace (IsLocalRing.ResidueField O) Fb) := fun u =>
    if h : u < W ∧ u.comap (algebraMap k₁ F) = O then
      some (reductionPlaceOfPoint O W res hsurj hker hcomp u h.1 h.2) else none
  have hfin : {P : HPlace (IsLocalRing.ResidueField O) Fb | P.1.valuation (res ⟨y, hyW⟩) < 1}.Finite :=
    OOpMvB_fin_zero hfun hry
  apply Set.Finite.of_finite_image (f := f)
  · apply ((hfin.image some).union (Set.finite_singleton none)).subset
    rintro _ ⟨u, ⟨hu, hO, hlt⟩, rfl⟩
    left
    refine ⟨reductionPlaceOfPoint O W res hsurj hker hcomp u hu hO, ?_, ?_⟩
    · show (reductionImageValuationRing W res hsurj hker u hu.le).valuation (res ⟨y, hyW⟩) < 1
      exact (reductionImageValuationRing_lt W res hsurj hker u hu.le ⟨y, hyW⟩).2 hlt
    · simp only [f, dif_pos (And.intro hu hO)]
  · rintro u ⟨hu, hO, -⟩ u' ⟨hu', hO', -⟩ he
    simp only [f, dif_pos (And.intro hu hO), dif_pos (And.intro hu' hO'), Option.some.injEq] at he
    have hV : reductionImageValuationRing W res hsurj hker u hu.le =
        reductionImageValuationRing W res hsurj hker u' hu'.le := congrArg Subtype.val he
    ext a
    constructor
    · intro ha
      have h1 := (reductionImageValuationRing_mem W res hsurj hker u hu.le ⟨a, hu.le ha⟩).2 ha
      rw [hV] at h1
      exact (reductionImageValuationRing_mem W res hsurj hker u' hu'.le ⟨a, hu.le ha⟩).1 h1
    · intro ha
      have h1 := (reductionImageValuationRing_mem W res hsurj hker u' hu'.le ⟨a, hu'.le ha⟩).2 ha
      rw [← hV] at h1
      exact (reductionImageValuationRing_mem W res hsurj hker u hu.le ⟨a, hu'.le ha⟩).1 h1

theorem finite_points_valuation_lt_one {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ}
    (O : ValuationSubring k₁) (z : F) (hS : GrdSet (k₁ := k₁) p z) (y : F)
    (hy : ∀ W, GrdGauss O z W → W.valuation y = 1) :
    {u | u ∈ pointsBelowGaussRings O z ∧ u.valuation y < 1}.Finite := by
  have : IsAlgClosed k₁ := hS.1
  obtain ⟨ι, _, Wv, Fb, _, _, res, hD, -⟩ := GrdDataEx_holds k₁ F p O z hS
  apply (Set.finite_iUnion (fun i => finite_points_valuation_lt_one₂ O (Wv i) (res i) (hD.2.2.2 i).1
    (hD.2.2.2 i).2.1 (hD.2.2.2 i).2.2.1 (hD.2.2.2 i).2.2.2 y (hy _ (hD.2.1 i)))).subset
  rintro u ⟨⟨hO, W, hW, huW⟩, hlt⟩
  obtain ⟨i, rfl⟩ := hD.2.2.1 W hW
  exact Set.mem_iUnion.2 ⟨i, huW, hO, hlt⟩

end G
end PadicSections
