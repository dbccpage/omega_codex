import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.LocalInequalityStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.PointOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Smoothness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ResidueFieldAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionExists

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem divisor_reduction_eq_of_gaussNorm_one (hLoc : ReducedOrderSumInequality.{u}) (hU : PlaceReductionUnique₂.{u}) (Om : Type u) [Field Om]
    [IsAlgClosed Om] (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) (F : Type u) [Field F]
    [Algebra Om F] (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
    (hgood : HasHyperellipticGoodReduction O fO g) (p q : O[X]) (hu : ∃ i, IsUnit (p.coeff i) ∨ IsUnit (q.coeff i))
    (D : PadicSections.B.HDiv Om F) (Db : PadicSections.B.HDiv (IsLocalRing.ResidueField O) Fb)
    (hD : PadicSections.B.IsDivOf Om F (aeval C.x (p.map (algebraMap O Om)) +
        aeval C.x (q.map (algebraMap O Om)) * C.y) D)
    (hDb : PadicSections.B.IsDivOf (IsLocalRing.ResidueField O) Fb (aeval Cb.x (p.map (IsLocalRing.residue O)) +
        aeval Cb.x (q.map (IsLocalRing.residue O)) * Cb.y) Db)
    (hdeg : PadicSections.B.HDiv.deg D = 0) (hdegb : PadicSections.B.HDiv.deg Db = 0)
    (W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb) (s : Finset (PadicSections.B.HPlace Om F))
    (hs1 : ∀ V ∈ s, KRedPt C Cb g V W) (hs2 : ∀ V, V ∈ D.support → KRedPt C Cb g V W → V ∈ s) :
    ∑ V ∈ s, D V = Db W := by
  classical
  have := residueFieldIsAlgClosed_holds₂ Om O
  obtain ⟨hsm, hsmb⟩ := goodReductionSmooth_holds Om O fO g hgood
  have h1 := hyperellipticPlaceDegreeOne_holds Om F _ g C hsm
  have h1b := hyperellipticPlaceDegreeOne_holds _ Fb _ g Cb hsmb
  let w : PadicSections.B.HPlace Om F → PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb := fun V =>
    (placeReductionExists_holds Om O fO g F Fb C Cb hgood V).choose
  have hw : ∀ V W', KRedPt C Cb g V W' ↔ w V = W' := fun V W' =>
    ⟨fun h => hU Om O fO g F Fb C Cb hgood V (w V) W'
        (placeReductionExists_holds Om O fO g F Fb C Cb hgood V).choose_spec h,
      fun h => h ▸ (placeReductionExists_holds Om O fO g F Fb C Cb hgood V).choose_spec⟩
  let S : PadicSections.B.HDiv (IsLocalRing.ResidueField O) Fb := Finsupp.mapDomain w D
  have hS : ∀ W' (t : Finset (PadicSections.B.HPlace Om F)),
      (∀ V, V ∈ t ↔ V ∈ D.support ∧ KRedPt C Cb g V W') → S W' = ∑ V ∈ t, D V := by
    intro W' t ht
    have et : t = D.support.filter (fun V => w V = W') := by
      ext V; rw [ht, Finset.mem_filter, hw]
    rw [et, Finset.sum_filter]
    simp only [S, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply]
    rfl
  have hle : ∀ W', S W' ≤ Db W' := by
    intro W'
    rw [hS W' (D.support.filter (fun V => KRedPt C Cb g V W')) (fun V => Finset.mem_filter)]
    exact hLoc Om O fO g F Fb C Cb hgood p q hu D Db hD hDb W' _ (fun V => Finset.mem_filter)
  have hSs : (S.sum fun _ n => n) = 0 := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), ← divisor_deg_eq_sum_of_deg_one₂ h1 D]
    exact hdeg
  have hE : Db - S = 0 := by
    apply divisor_eq_zero_of_nonneg_of_sum_eq_zero
    · intro W'
      rw [Finsupp.sub_apply]
      exact sub_nonneg.2 (hle W')
    · rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), hSs, ← divisor_deg_eq_sum_of_deg_one₂ h1b Db, hdegb]
      simp
  have eW : Db W = S W := by
    have := congrArg (fun E : PadicSections.B.HDiv (IsLocalRing.ResidueField O) Fb => E W) hE
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    linarith
  have esub : ∑ V ∈ D.support.filter (fun V => KRedPt C Cb g V W), D V = ∑ V ∈ s, D V := by
    apply Finset.sum_subset
    · intro V hV
      rw [Finset.mem_filter] at hV
      exact hs2 V hV.1 hV.2
    · intro V hV hV'
      by_contra hne
      exact hV' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hs1 V hV⟩)
  rw [← esub, eW, hS W _ (fun V => Finset.mem_filter)]

end K
end PadicSections

end
