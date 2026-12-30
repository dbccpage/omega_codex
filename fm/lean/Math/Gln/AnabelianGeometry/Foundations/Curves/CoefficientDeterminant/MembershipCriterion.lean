import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_eq_of_isUnif_of_isUnif₃ {V : C.CurvePlace₂} {t t' : C.F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem curveDivisor_inL_of_mem_riemannRochSpace {D : C.Dv} {f : C.F} (hf : f ∈ B.LSp D) : B.InL D f := by
  induction hf using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    intro V t ht
    rw [map_zero]
    exact zero_le
  | add x y _ _ hx hy =>
    intro V t ht
    exact (Valuation.map_add _ _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul a x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have h1 : V.1.valuation (algebraMap Ω C.F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
    exact (mul_le_of_le_one_left' h1).trans (hx V t ht)

theorem laurentCoeff_zero (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) :
    C.cf V t j 0 = 0 := by
  have h := (hc V t ht).2.1 j 1 0 0
  simp only [one_smul, add_zero, one_mul] at h
  simpa using h

theorem laurentCoeff_sum_smul₂ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ)
    {ι : Type} (s : Finset ι) (a : ι → Ω) (f : ι → C.F) :
    C.cf V t j (∑ i ∈ s, a i • f i) = ∑ i ∈ s, a i * C.cf V t j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [laurentCoeff_zero hc ht]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, (hc V t ht).2.1, ih]

theorem forall_coeff_eq_zero_iff_mem_riemannRochSpace (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {A B' : C.Dv} {f : C.F}
    (hf : f ∈ B.LSp B') :
    (∀ x : C.I A B', C.cf x.1.1 (Φ.t x.1.1) x.1.2 f = 0) ↔ f ∈ B.LSp A := by
  constructor
  · intro h
    apply Submodule.subset_span
    intro V t ht
    rw [← valuation_eq_of_isUnif_of_isUnif₃ (Φ.ht V) ht]
    refine ((hc V (Φ.t V) (Φ.ht V)).2.2.1 f (A V)).2 ?_
    intro j hj
    by_cases hjB : j ≤ B' V
    · exact h ⟨(V, j), hj, hjB⟩
    · have hB := curveDivisor_inL_of_mem_riemannRochSpace hf V (Φ.t V) (Φ.ht V)
      exact ((hc V (Φ.t V) (Φ.ht V)).2.2.1 f (B' V)).1 hB j (lt_of_not_ge hjB)
  · intro h x
    have hA := curveDivisor_inL_of_mem_riemannRochSpace h x.1.1 (Φ.t x.1.1) (Φ.ht x.1.1)
    exact ((hc _ _ (Φ.ht x.1.1)).2.2.1 f (A x.1.1)).1 hA x.1.2 x.2.1

theorem riemannRochSpace_LSp_mono {A B' : C.Dv} (hAB : A ≤ B') : B.LSp A ≤ B.LSp B' := by
  apply Submodule.span_le.2
  intro f hf
  apply Submodule.subset_span
  intro V t ht
  refine (hf V t ht).trans ?_
  have h0 : 0 < V.1.valuation t := zero_lt_iff.mpr (B.Voc_unif_ne_zero V ht)
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).2 (neg_le_neg (hAB V))

end Cv

end PadicSections.G.ThetaVarieties
