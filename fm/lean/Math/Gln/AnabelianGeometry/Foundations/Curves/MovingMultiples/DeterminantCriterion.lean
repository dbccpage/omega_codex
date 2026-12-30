import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.PoleAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem one_le_EP_apply_self {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (Q : Fin C.g → C.CurvePlace₂) (j : Fin C.g) : 1 ≤ C.PlaceSumDivisor₂ Q (Q j) := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  have h := Finset.single_le_sum (f := fun i => (Finsupp.single (Q i) (1 : ℤ)) (Q j))
    (fun i _ => by simp only [Finsupp.single_apply]; split_ifs <;> norm_num) (Finset.mem_univ j)
  simpa using h

theorem zero_le_EP {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (Q : Fin C.g → C.CurvePlace₂) : 0 ≤ C.PlaceSumDivisor₂ Q := by
  unfold Cv.PlaceSumDivisor₂
  exact Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one

theorem ell_eq_zero_of_det_placeValue_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hC : C.IsCurveModel) (N : ℤ) (f : Fin C.g → C.F)
    (hsp : Submodule.span Ω (Set.range f) = B.LSp (C.nInf N))
    (hreg : ∀ a, ∀ V : C.CurvePlace₂, V ≠ C.inf → f a ∈ V.1) (Q : Fin C.g → C.CurvePlace₂) (hQ : ∀ j, Q j ≠ C.inf)
    (hdet : (Matrix.of fun j a => C.vl (Q j) (f a)).det ≠ 0) :
    C.ℓ (C.nInf N - C.PlaceSumDivisor₂ Q) = 0 := by
  have hF := hC.1
  have hfd := (hC.2.1.1 (C.nInf N - C.PlaceSumDivisor₂ Q)).1
  unfold Cv.ℓ
  rw [Submodule.finrank_eq_zero, eq_bot_iff]
  intro h hh
  rw [Submodule.mem_bot]
  have hh' : h ∈ B.LSp (C.nInf N) :=
    Cv.riemannRochSpace_LSp_mono (sub_le_self _ (zero_le_EP C Q)) hh
  rw [← hsp, Submodule.mem_span_range_iff_exists_fun] at hh'
  obtain ⟨c, rfl⟩ := hh'
  have hz : ∀ j, C.vl (Q j) (∑ a, c a • f a) = 0 := by
    intro j
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF inferInstance (Q j)
    rw [map_zero, sub_zero]
    obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 (Q j)
    have h1 := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hh) (Q j) π hπ
    have hD : (C.nInf N - C.PlaceSumDivisor₂ Q) (Q j) ≤ -1 := by
      rw [Finsupp.sub_apply, nInf_apply_of_ne C N (hQ j)]
      have := one_le_EP_apply_self C Q j
      omega
    have h0 : 0 < (Q j).1.valuation π := zero_lt_iff.mpr (B.Voc_unif_ne_zero (Q j) hπ)
    have h2 : (Q j).1.valuation π ^ (-((C.nInf N - C.PlaceSumDivisor₂ Q) (Q j))) ≤ (Q j).1.valuation π ^ (1 : ℤ) :=
      (zpow_le_zpow_iff_right_of_lt_one₀ h0 hπ.1).2 (by omega)
    rw [zpow_one] at h2
    exact lt_of_le_of_lt (h1.trans h2) hπ.1
  have hmv : (Matrix.of fun j a => C.vl (Q j) (f a)).mulVec c = 0 := by
    funext j
    have := hz j
    rw [(mem_and_placeValue_sum_smul C hF (Q j) c f (fun a => hreg a (Q j) (hQ j))).2] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  simp [hc]

end PadicSections.G.ThetaVarieties
