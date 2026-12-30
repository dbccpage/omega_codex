import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Clauses
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.RiemannRochProducts
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace CoefficientProduct

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem laurentCoeff_prod (V : C.CurvePlace₂) (t : C.F)
    (hLd : ∀ (f f' : C.F) (m m' : ℤ), V.1.valuation f ≤ V.1.valuation t ^ (-m) →
      V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
      C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f' ∧ C.cf V t m f = C.vl V (f * t ^ m))
    (ht : B.IsUnif V t) {n : ℕ} (m : Fin n → ℤ) (h : Fin n → C.F)
    (hv : ∀ j, V.1.valuation (h j) ≤ V.1.valuation t ^ (-(m j))) :
    V.1.valuation (∏ j, h j) ≤ V.1.valuation t ^ (-(∑ j, m j)) ∧
      C.cf V t (∑ j, m j) (∏ j, h j) = ∏ j, C.cf V t (m j) (h j) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    have h1 := (hLd 1 1 0 0 (by simp) (by simp)).2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, zpow_zero, mul_one] at h1 ⊢
    rw [h1, RiemannRochSpaceProducts.placeValue_one₇]
  | succ k ih =>
    obtain ⟨ihb, ihc⟩ := ih (fun j => m j.succ) (fun j => h j.succ) (fun j => hv j.succ)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    refine ⟨?_, ?_⟩
    · rw [map_mul, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
      exact mul_le_mul' (hv 0) ihb
    · rw [(hLd _ _ _ _ (hv 0) ihb).1, ihc]

def zj (C : Cv K Ω) (T : ThetaVarietyData K Ω) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) {n : ℕ} (Y : T.M)
    (Bs : Fin n → T.M) (j : Fin n) : C.Dv :=
  C.κ + (i Y : C.Dv) + C.pnt C.inf + (i (Bs j) : C.Dv)

theorem sum_restrictionDivisor_eq (C : Cv K Ω) (T : ThetaVarietyData K Ω) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) {n : ℕ} (A Y : T.M)
    (Bs : Fin n → T.M) (hsum : ∑ j, Bs j = A) :
    ∑ j, zj C T i Y Bs j = Clauses₂.zZ C T i n A Y := by
  unfold zj Clauses₂.zZ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hsum,
    map_sum, AddSubmonoidClass.coe_finsetSum]

end CoefficientProduct

end PadicSections.G.ThetaVarieties
