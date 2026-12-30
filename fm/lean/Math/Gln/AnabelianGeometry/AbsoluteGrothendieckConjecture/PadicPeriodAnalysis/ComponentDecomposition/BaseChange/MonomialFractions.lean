import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.MonomialClosure

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def monomialNormFormulaOn (S : W4Base p Cp G) (A : Set Cp) : Prop :=
  ∀ P : MvPolynomial (Fin S.d) Cp, (∀ I, P.coeff I ∈ A) →
    ‖MvPolynomial.eval (fun i => S.ta i.succ) P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i)

theorem monomialNormFormulaOn_frac (S : W4Base p Cp G) (X : Set Cp)
    (h : monomialNormFormulaOn S (Subring.closure X)) : TaMonomialOverSubfield S (Subfield.closure X) := by
  classical
  intro P hP
  have hfr : ∀ I, ∃ x ∈ Subring.closure X, ∃ z ∈ Subring.closure X, z ≠ 0 ∧ P.coeff I = x / z := by
    intro I
    obtain ⟨x, hx, z, hz, hxz⟩ := Subfield.mem_closure_iff.1 (hP I)
    by_cases h0 : z = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by (first | (unfold MvPolynomial.coeff at *; (rw [← hxz, h0, div_zero, zero_div])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [← hxz, h0, div_zero, zero_div])) | ((first | rewrite [← hxz] | (unfold MvPolynomial.coeff; rewrite [← hxz]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← hxz]) | (have hh_ := hxz; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @hxz; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← hxz] | simp only [← hxz] | skip); (first | rewrite [h0] | (unfold MvPolynomial.coeff; rewrite [h0]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [h0]) | (have hh_ := h0; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @h0; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [h0] | simp only [h0] | skip); (first | rewrite [div_zero] | (unfold MvPolynomial.coeff; rewrite [div_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [div_zero]) | (have hh_ := div_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @div_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [div_zero] | simp only [div_zero] | skip); (first | rewrite [zero_div] | (unfold MvPolynomial.coeff; rewrite [zero_div]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [zero_div]) | (have hh_ := zero_div; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @zero_div; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [zero_div] | simp only [zero_div] | skip); (try with_reducible rfl)))⟩
    · exact ⟨x, hx, z, hz, h0, hxz.symm⟩
  choose x hx z hz hz0 hxz using hfr
  set Q : Cp := ∏ I ∈ P.support, z I with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hz0 I
  set P' := MvPolynomial.C Q * P with hP'
  have hcoeff : ∀ I, P'.coeff I = Q * P.coeff I := fun I => CompatibilityTheory.MvPolynomial.coeff_C_mul I Q P
  have hP'X : ∀ I, P'.coeff I ∈ Subring.closure X := by
    intro I
    rw [hcoeff]
    by_cases hI : I ∈ P.support
    · have : Q * P.coeff I = x I * ∏ J ∈ P.support.erase I, z J := by
        rw [hxz I, hQ, ← Finset.mul_prod_erase P.support z hI]
        field_simp [hz0 I]
      rw [this]
      exact mul_mem (hx I) (prod_mem fun J _ => hz J)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, mul_zero]; exact zero_mem _
  have h1 := h P' hP'X
  rw [hP', map_mul, MvPolynomial.eval_C, norm_mul] at h1
  have h2 : (⨆ I, ‖(MvPolynomial.C Q * P).coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i)) =
      ‖Q‖ * ⨆ I, ‖P.coeff I‖ * ∏ i, ‖S.ta i.succ‖ ^ (I i) := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg Q)]
    refine iSup_congr fun I => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, norm_mul, mul_assoc]
  rw [h2] at h1
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hQ0) h1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
