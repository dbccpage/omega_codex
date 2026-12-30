import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.SmoothnessStatements
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.WeakLinearity
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.DiscCoordinateInjective
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.ReductionKernel.BasePoints

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

theorem reductionKernel_torsionFree_of_discCoord_injective (hEx : PadicSections.K.S1Exist.{u}) (hZ : S1LinZ.{u}) (hDZ : S1DelZ.{u})
    (hBE : PadicSections.K.CurvePointHasPlace.{u}) (hS : PadicSections.K.GoodReductionSmooth.{u}) : PadicSections.K.ReductionInjectiveOnTorsion.{u} := by
  intro Om _ _ _ O fO g F _ _ Fb _ _ C Cb red hG hred n hn a hra hna
  obtain ⟨R, hR⟩ := exists_isGenericBasePoints hBE hS O fO g C hG
  obtain ⟨r, hr1, P, e, rfl, he⟩ := hEx Om O fO g F Fb C Cb red hG hred R hR a hra
  have hK : PadicSections.K.DivisorClass₂ (((n : ℕ) : ℤ) • ∑ i, (Finsupp.single (P i) 1 - Finsupp.single (R i) 1) +
      ∑ j : Fin 0, (![] : Fin 0 → ℤ) j • (Finsupp.single ((![] : Fin 0 → PadicSections.B.HPlace Om F) j) 1 -
        Finsupp.single ((![] : Fin 0 → PadicSections.B.HPlace Om F) j) 1)) = 0 := by
    rw [Fin.sum_univ_zero, add_zero, natCast_zsmul]
    unfold PadicSections.K.DivisorClass₂ at hna ⊢
    rw [QuotientAddGroup.mk_nsmul]
    exact hna
  have hall : ∀ i, e i = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨i1, hi1⟩ := hne
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (e i))
      ⟨i1, Finset.mem_univ _⟩
    have he0 : e i0 ≠ 0 := by
      intro h0
      have h1 := hi0 i1 (Finset.mem_univ _)
      rw [h0, map_zero] at h1
      exact hi1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
    have hlt : O.valuation (e i0) < 1 := lt_of_le_of_lt (he i0).2 hr1
    have hu : IsUnit (((n : ℕ) : ℤ) : O) := by simpa using hn
    have h2 := hZ Om O fO g F Fb C Cb hG R hR P e ((n : ℕ) : ℤ) hu 0 ![] ![] ![] ![] (e i0) he0 hlt
      (fun i => (he i).1) (fun i => hi0 i (Finset.mem_univ _)) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) hK i0
    exact lt_irrefl _ h2
  have hPR : P = R := funext fun i => hDZ Om O fO g F C hG (P i) (R i) (hall i ▸ (he i).1)
  subst hPR
  simp [PadicSections.K.DivisorClass₂]

theorem reductionKernel_torsionFree_of_placeUnique (hEx : PadicSections.K.S1Exist.{u}) (hZ : S1LinZ.{u}) (hBU : PadicSections.K.CurvePointPlaceUnique.{u})
    (hBE : PadicSections.K.CurvePointHasPlace.{u}) (hS : PadicSections.K.GoodReductionSmooth.{u}) : PadicSections.K.ReductionInjectiveOnTorsion.{u} :=
  reductionKernel_torsionFree_of_discCoord_injective hEx hZ (S1DelZ_of hBU hS) hBE hS

end J
end PadicSections

end
