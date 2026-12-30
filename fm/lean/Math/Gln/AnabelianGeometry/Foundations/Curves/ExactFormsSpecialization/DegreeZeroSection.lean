import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.ColumnSpaceKernel
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem coeff_one_add_sum_neg_pow_smul {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {ι : Type} [Fintype ι] (τ : C.F) (hτ : Δ.dr τ ≠ 0) (l : ι → C.F)
    (c : ι → Ω) (j : Fin p) :
    FrobeniusBasisCoeff p τ (1 + ∑ m, ((-c m) ^ p) • l m) j =
      (if (j : ℕ) = 0 then τ else 0) + ∑ m, algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p τ (l m) j := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hspec : ∀ f : C.F, τ ^ p * f = ∑ i, FrobeniusBasisCoeff p τ f i ^ p * τ ^ (i : ℕ) := by
    intro f
    have hex : ∃ a : Fin p → C.F, τ ^ p * f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
      (hDe2.2.1 τ hτ (τ ^ p * f)).exists
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  set h := 1 + ∑ m, ((-c m) ^ p) • l m
  set a : Fin p → C.F := fun i => (if (i : ℕ) = 0 then τ else 0) +
    ∑ m, algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p τ (l m) i with ha
  have hap : ∀ i : Fin p, a i ^ p = (if (i : ℕ) = 0 then τ ^ p else 0) +
      ∑ m, algebraMap Ω C.F ((-c m) ^ p) * FrobeniusBasisCoeff p τ (l m) i ^ p := by
    intro i
    simp only [a]
    rw [add_pow_char, sum_pow_char]
    congr 1
    · split_ifs
      · rfl
      · exact zero_pow hp.ne_zero
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← map_pow]
  have hdec : τ ^ p * h = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
    simp_rw [hap, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have h0 : ∑ i : Fin p, (if (i : ℕ) = 0 then τ ^ p else 0) * τ ^ (i : ℕ) = τ ^ p := by
      rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
      · simp
    rw [h0, Finset.sum_comm]
    have h1 : ∀ m, ∑ i : Fin p, algebraMap Ω C.F ((-c m) ^ p) * FrobeniusBasisCoeff p τ (l m) i ^ p *
        τ ^ (i : ℕ) = algebraMap Ω C.F ((-c m) ^ p) * (τ ^ p * l m) := by
      intro m
      rw [hspec (l m), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    simp only [h, mul_add, mul_one, Finset.mul_sum, Algebra.smul_def]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have huniq := (hDe2.2.1 τ hτ (τ ^ p * h)).unique (hspec h) hdec
  rw [huniq]

theorem isDivOf_neg_of_deg_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (D : C.Dv) (hD : B.HDiv.deg D = 0) (f : C.F) (hf : f ∈ B.LSp D) (hf0 : f ≠ 0) :
    B.IsDivOf Ω C.F f (-D) := by
  obtain ⟨Df, hDf⟩ := CapCntZ.div_exists hC.1 hf0
  have hdeg0 := PadicSections.G.ThetaVarieties.LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf0 hDf
  rw [mem_riemannRochSpace_iff₂] at hf
  have hge : ∀ V, -(D V) ≤ Df V := by
    intro V
    obtain ⟨t, ht⟩ := (⟨_, isUnif_chosen_uniformizer hC.1 V⟩ : ∃ t, B.IsUnif V t)
    have h1 := hf V t ht
    rw [hDf V t ht] at h1
    exact (valuation_unif_zpow_le_iff₄ ht _ _).1 h1
  set E := Df + D with hE
  have hE0 : ∀ V, 0 ≤ E V := fun V => by
    have := hge V; simp only [hE, Finsupp.add_apply]; omega
  have hdegE : B.HDiv.deg E = 0 := by
    have : B.degHom Ω C.F E = B.degHom Ω C.F Df + B.degHom Ω C.F D := map_add _ _ _
    change B.degHom Ω C.F E = 0
    rw [this]; change B.HDiv.deg Df + B.HDiv.deg D = 0; rw [hdeg0, hD, add_zero]
  have hvdeg : ∀ V : C.CurvePlace₂, (V.deg : ℤ) = 1 := by
    intro V
    have := PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
    unfold Cv.pnt B.HDiv.deg at this
    rw [Finsupp.sum_single_index (by simp)] at this
    linarith
  have hEz : E = 0 := by
    unfold B.HDiv.deg at hdegE
    have hsum : E.sum (fun V n => n * (V.deg : ℤ)) = E.sum (fun _ n => n) := by
      apply Finsupp.sum_congr; intro V _; rw [hvdeg, mul_one]
    rw [hsum, Finsupp.sum] at hdegE
    ext V
    by_cases hV : V ∈ E.support
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hE0 W)).mp hdegE V hV
      simpa using this
    · simpa using hV
  have hDf' : Df = -D := by
    have := congrArg (fun X => X - D) hEz
    simpa [hE] using this
  rw [← hDf']; exact hDf

end PadicSections.G
