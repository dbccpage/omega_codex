import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem const_eq_zero_of_valuation_lt_one₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {c : Ω} (h : V.1.valuation (algebraMap Ω C.F c) < 1) : c = 0 := by
  by_contra hc
  have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h4 : 1 ≤ V.1.valuation (algebraMap Ω C.F c) := by
    calc (1 : _) = V.1.valuation (algebraMap Ω C.F c) * V.1.valuation (algebraMap Ω C.F c⁻¹) :=
          h3.symm
      _ ≤ V.1.valuation (algebraMap Ω C.F c) * 1 := by gcongr
      _ = V.1.valuation (algebraMap Ω C.F c) := mul_one _
  exact absurd h (not_lt.2 h4)

theorem exists_isUnif_sub_placeValue {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (N : ℕ) (hN : 2 * C.g + 1 ≤ N) {n : ℕ} (s : Fin n → C.F)
    (hs : ∀ i, s i ∈ B.LSp (C.nInf N))
    (hsp : ∀ W : Submodule Ω C.F, (∀ i, s i ∈ W) → B.LSp (C.nInf N) ≤ W)
    (V : C.CurvePlace₂) (hV : V ≠ C.inf) :
    ∃ i, B.IsUnif V (s i - algebraMap Ω C.F (C.vl V (s i))) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  obtain ⟨τ, hτ⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  have hcC := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hτ0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
  have hnV : C.nInf (N : ℤ) V = 0 := by simp [Cv.nInf, Ne.symm hV]
  have hsV : ∀ i, s i ∈ V.1 := by
    intro i
    have := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 (hs i) V τ hτ
    rw [hnV, neg_zero, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this
  by_contra hcon
  push Not at hcon
  let W : Submodule Ω C.F :=
    { carrier := {f | ∃ c : Ω, V.1.valuation (f - algebraMap Ω C.F c) ≤ V.1.valuation τ ^ (2 : ℤ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c + c', ?_⟩
        have e : a + b - algebraMap Ω C.F (c + c') =
            (a - algebraMap Ω C.F c) + (b - algebraMap Ω C.F c') := by rw [map_add]; ring
        rw [e]
        exact (Valuation.map_add _ _ _).trans (max_le hc hc')
      smul_mem' := by
        rintro ω f ⟨c, hc⟩
        refine ⟨ω * c, ?_⟩
        have e : ω • f - algebraMap Ω C.F (ω * c) =
            algebraMap Ω C.F ω * (f - algebraMap Ω C.F c) := by
          rw [Algebra.smul_def, map_mul]; ring
        rw [e, map_mul]
        exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 ω))).trans hc }
  have hsW : ∀ i, s i ∈ W := by
    intro i
    refine ⟨C.vl V (s i), ?_⟩
    set d := s i - algebraMap Ω C.F (C.vl V (s i))
    have h1 : V.1.valuation d < 1 := Cv.valuation_sub_placeValue_lt_one₅ hcC hτ (hsV i)
    by_cases hd0 : d = 0
    · rw [hd0, map_zero]; exact zero_le
    obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF d hd0
    have hEv := hE V τ hτ
    have hE1 : 0 < E V := by
      by_contra h'
      push Not at h'
      have : V.1.valuation τ ^ (0 : ℤ) ≤ V.1.valuation τ ^ (E V) :=
        (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hτ _ _).2 h'
      rw [zpow_zero, ← hEv] at this
      exact absurd h1 (not_lt.2 this)
    have hE2 : E V ≠ 1 := by
      intro h'
      apply hcon i
      refine ⟨h1, fun a ha => ?_⟩
      rw [hEv, h', zpow_one]
      exact hτ.2 a ha
    rw [hEv]
    exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hτ _ _).2 (by omega)
  have hle := hsp W hsW
  set A := C.nInf N - C.pnt V
  have hdegA : B.HDiv.deg A = N - 1 := by
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub, PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC, PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC]
  have hOT : C.IsSpannedOverSubfield ⊤ (B.LSp A) := by
    unfold Cv.IsSpannedOverSubfield
    rw [hC.2.2.2.2.1]
    simp
  obtain ⟨f, -, hfA, hfA'⟩ := exists_mem_lSp_not_mem_lSp_sub_pnt hp hU hC ⊤ A (by rw [hdegA]; omega) hOT V
  obtain ⟨-, hfv⟩ := valuation_eq_zpow_of_mem_lSp_of_not_mem hF hfA hfA' hτ
  have hAV : A V = -1 := by
    simp only [A, Finsupp.sub_apply, hnV, PadicSections.G.Mv.SubspaceAvoidance.pointDivisor_apply, if_true]; ring
  rw [hAV, neg_neg] at hfv
  have hfN : f ∈ B.LSp (C.nInf N) := by
    refine PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 (fun V' t ht => ?_)
    refine (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hfA V' t ht).trans ?_
    refine (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht _ _).2 ?_
    simp only [A, Finsupp.sub_apply, PadicSections.G.Mv.SubspaceAvoidance.pointDivisor_apply]
    split_ifs <;> omega
  obtain ⟨c, hc⟩ := hle hfN
  have hcv : V.1.valuation (algebraMap Ω C.F c) < 1 := by
    have e : algebraMap Ω C.F c = f - (f - algebraMap Ω C.F c) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [hfv, zpow_one]; exact hτ.1
    · refine lt_of_le_of_lt hc ?_
      rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add₀ hτ0, zpow_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hτ.1 hτ.1.le
  rw [const_eq_zero_of_valuation_lt_one₂ hcv, map_zero, sub_zero, hfv] at hc
  have := (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hτ _ _).1 hc
  omega

end PadicSections.G.Mv
