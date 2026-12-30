import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PoleCount

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem one_mem_ideal_inv_of_no_common_pole {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcp : ∀ Q : HPlace K F, ¬(a ∉ Q.1 ∧ b ∉ Q.1)) :
    ∃ q : K[X][X], aevalAeval (R := K) b⁻¹ a⁻¹ q = 0 ∧
      constantCoeff (constantCoeff q) = 1 := by
  set S := (aevalAeval (R := K) b⁻¹ a⁻¹).range with hSdef
  set A : Subring F := S.toSubring with hAdef
  have hu : a⁻¹ ∈ A := ⟨X, by simp⟩
  have hv : b⁻¹ ∈ A := ⟨C X, by simp⟩
  by_cases hI : Ideal.span {(⟨a⁻¹, hu⟩ : A), ⟨b⁻¹, hv⟩} = ⊤
  · have h1 : (1 : A) ∈ Ideal.span {(⟨a⁻¹, hu⟩ : A), ⟨b⁻¹, hv⟩} := by rw [hI]; trivial
    obtain ⟨s1, s2, hs⟩ := Ideal.mem_span_pair.1 h1
    obtain ⟨P1, hP1⟩ := s1.2
    obtain ⟨P2, hP2⟩ := s2.2
    refine ⟨1 - P1 * X - P2 * C X, ?_, by
      simp only [map_sub, map_one, map_mul, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, mul_zero, sub_zero]⟩
    have hs' := congrArg (fun z : A => (z : F)) hs
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hs'
    have e1 : aevalAeval (R := K) b⁻¹ a⁻¹ P1 = s1 := hP1
    have e2 : aevalAeval (R := K) b⁻¹ a⁻¹ P2 = s2 := hP2
    rw [map_sub, map_sub, map_one, map_mul, map_mul, e1, e2, aevalAeval_X, aevalAeval_Y]
    linear_combination -hs'
  · exfalso
    obtain ⟨V, hAV, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have key : ∀ (z : F) (hz : z ∈ A), z ≠ 0 →
        (⟨z, hz⟩ : A) ∈ Ideal.span {(⟨a⁻¹, hu⟩ : A), ⟨b⁻¹, hv⟩} → z⁻¹ ∉ V := by
      intro z hz hz0 hm
      have := hsub ⟨_, hm, rfl⟩
      exact (V.mem_nonunits_iff_or.1 this).resolve_left hz0
    have hna : a ∉ V := by
      have := key a⁻¹ hu (inv_ne_zero ha) (Ideal.subset_span (by simp))
      rwa [inv_inv] at this
    have hnb : b ∉ V := by
      have := key b⁻¹ hv (inv_ne_zero hb) (Ideal.subset_span (by simp))
      rwa [inv_inv] at this
    let Q : HPlace K F := ⟨V, fun c => hAV (S.algebraMap_mem c), fun h => hna (h ▸ trivial)⟩
    exact hcp Q ⟨hna, hnb⟩

end UltralimitFunctionField
end G
end PadicSections
