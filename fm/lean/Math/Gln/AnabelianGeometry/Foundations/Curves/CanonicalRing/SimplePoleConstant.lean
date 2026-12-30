import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.InductionStep
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem one_mem_riemannRochSpace_of_nonneg (D : C.Dv) (hD : 0 ≤ D) : (1 : C.F) ∈ B.LSp D := by
  refine Submodule.subset_span (fun W τ hτ => ?_)
  have g0 := valuation_unif_pos hτ
  rw [map_one, ← zpow_zero (W.1.valuation τ), zpow_le_zpow_iff_right_of_lt_one₀ g0 hτ.1]
  have := hD W
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem const_of_simple_pole [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) (hg : B.IsGenus Ω C.F (C.g : ℤ))
    (hN : IsNonHyperellipticGenusGeThree C) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ B.LSp (Finsupp.single V (1 : ℤ))) :
    ∃ c : Ω, f = algebraMap Ω C.F c := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  set E : C.Dv := Finsupp.single V (2 : ℤ) with hEd
  have hE : B.HDiv.deg E = 2 := by
    rw [hEd, PadicSections.G.RiemannRochInterpolation.deg_single, hdeg V]; simp
  have hle : B.LSp (Finsupp.single V (1 : ℤ)) ≤ B.LSp E :=
    PadicSections.G.RiemannRochInterpolation.riemannRochSpace_mono (fun W => by
      simp only [hEd, Finsupp.single_apply]; split_ifs <;> omega)
  haveI := (hg.1 E).1
  have h1 : C.ℓ E ≤ 1 := hN.2 E hE
  have h1mem : (1 : C.F) ∈ B.LSp E :=
    one_mem_riemannRochSpace_of_nonneg E (fun W => by simp only [hEd, Finsupp.single_apply]; split_ifs <;> simp)
  by_contra hc
  push Not at hc
  have hli : LinearIndependent Ω ![(1 : C.F), f] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      refine ⟨?_, rfl⟩
      by_contra hs
      exact one_ne_zero ((smul_eq_zero.1 hst).resolve_left hs)
    · exfalso
      apply hc (-(s / t))
      have e : f = t⁻¹ • (t • f) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [e, eq_neg_of_add_eq_zero_right hst, smul_neg, smul_smul, Algebra.algebraMap_eq_smul_one]
      rw [neg_smul, inv_mul_eq_div]
  have hsp : Submodule.span Ω (Set.range ![(1 : C.F), f]) ≤ B.LSp E := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1mem
    · exact hle hf
  have h2 := Submodule.finrank_mono hsp
  rw [finrank_span_eq_card hli] at h2
  simp only [Fintype.card_fin] at h2
  unfold Cv.ℓ at h1
  omega

end PadicSections.G.Mv
