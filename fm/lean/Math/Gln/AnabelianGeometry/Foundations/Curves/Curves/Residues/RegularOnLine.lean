import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace

namespace PadicSections
namespace V

open Polynomial

section Alg

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_eq_aeval_of_regular_on_line [IsAlgClosed k] (x R : F)
    (hR : ∀ a : k, ∃ A B : k[X], B.eval a ≠ 0 ∧ aeval x B * R = aeval x A) :
    ∃ P : k[X], R = aeval x P := by
  let I : Ideal k[X] :=
    { carrier := {B | ∃ A : k[X], aeval x B * R = aeval x A}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro B1 B2 ⟨A1, h1⟩ ⟨A2, h2⟩
        exact ⟨A1 + A2, by simp only [map_add, add_mul, h1, h2]⟩
      smul_mem' := by
        rintro C B ⟨A, h⟩
        exact ⟨C * A, by simp only [smul_eq_mul, map_mul, mul_assoc, h]⟩ }
  have hmem : ∀ B, B ∈ I ↔ ∃ A : k[X], aeval x B * R = aeval x A := fun B => Iff.rfl
  set G := Submodule.IsPrincipal.generator I with hGdef
  have hG : G ∈ I := Submodule.IsPrincipal.generator_mem I
  have hdvd : ∀ B ∈ I, G ∣ B := fun B hB => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hB
  have hnz : ∀ a : k, G.eval a ≠ 0 := by
    intro a ha
    obtain ⟨A, B, hBa, hB⟩ := hR a
    obtain ⟨C, rfl⟩ := hdvd B ((hmem B).2 ⟨A, hB⟩)
    exact hBa (by simp [eval_mul, ha])
  have hdeg : G.degree = 0 := by
    by_contra hd
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root G hd
    exact hnz a ha
  have hGC : G = C (G.coeff 0) := eq_C_of_degree_eq_zero hdeg
  have hc : G.coeff 0 ≠ 0 := by
    intro h0
    apply hnz 0
    rw [hGC, h0]; simp
  obtain ⟨A, hA⟩ := (hmem G).1 hG
  refine ⟨C (G.coeff 0)⁻¹ * A, ?_⟩
  rw [map_mul, ← hA, hGC, ← mul_assoc, ← map_mul, coeff_C_zero, ← C_mul, inv_mul_cancel₀ hc]
  simp

theorem polynomial_eq_zero_of_regular_at_infinity (x : F) (hx : x ≠ 0) (hy : Function.Injective (aeval (R := k) x⁻¹))
    (P p q : k[X]) (hq : q.eval 0 ≠ 0)
    (h : aeval x⁻¹ q * (-(x * aeval x P)) = aeval x⁻¹ p) : P = 0 := by
  by_contra hP
  let _ : Invertible x := invertibleOfNonzero hx
  set d := P.natDegree
  have hr : aeval x⁻¹ (reflect d P) * x ^ d = aeval x P := by
    have := eval₂_reflect_mul_pow (algebraMap k F) x d P le_rfl
    rw [invOf_eq_inv] at this
    simpa [aeval_def] using this
  have key : aeval x⁻¹ (q * -(reflect d P)) = aeval x⁻¹ (p * X ^ (d + 1)) := by
    rw [map_mul, map_mul, map_neg, map_pow, aeval_X, ← h, ← hr]
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    calc aeval x⁻¹ q * -aeval x⁻¹ (reflect d P)
        = aeval x⁻¹ q * -aeval x⁻¹ (reflect d P) * (x * x⁻¹) ^ (d + 1) := by rw [hxx, one_pow, mul_one]
      _ = aeval x⁻¹ q * -(x * (aeval x⁻¹ (reflect d P) * x ^ d)) * x⁻¹ ^ (d + 1) := by ring
  have hre : eval 0 (reflect d P) = P.coeff d := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le d), Nat.sub_zero]
  have key2 := congrArg (eval 0) (hy key)
  rw [eval_mul, eval_mul, eval_neg, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero d), mul_zero,
    hre] at key2
  have hl : P.coeff d ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hP
    exact this
  exact mul_ne_zero hq (neg_ne_zero.2 hl) key2

theorem aeval_injective_of_differential_ne_zero (hF : B.IsFunField k F) (z : F) (hz : O.dd (k := k) z ≠ 0) :
    Function.Injective (aeval (R := k) z) := by
  rw [← transcendental_iff_injective]
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 z halg
  exact hz (by simp [O.dd])

theorem trace_eq_of_adjoin_eq (x1 x2 h : F)
    (he : IntermediateField.adjoin k {x1} = IntermediateField.adjoin k {x2}) :
    TraceToAdjoin (k := k) x1 h = TraceToAdjoin (k := k) x2 h := by
  unfold TraceToAdjoin
  generalize IntermediateField.adjoin k {x1} = E1 at he ⊢
  subst he
  rfl

theorem trace_mul_of_mem_adjoin (x c h : F) (hc : c ∈ IntermediateField.adjoin k {x}) :
    TraceToAdjoin (k := k) x (c * h) = c * TraceToAdjoin (k := k) x h := by
  unfold TraceToAdjoin
  have e : c * h = (⟨c, hc⟩ : IntermediateField.adjoin k {x}) • h := by
    rw [Algebra.smul_def]; rfl
  rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul]

theorem adjoin_sub_algebraMap_eq (x : F) (a : k) :
    IntermediateField.adjoin k {x - algebraMap k F a} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h1 := IntermediateField.mem_adjoin_simple_self k (x - algebraMap k F a)
    have h2 := add_mem h1 (IntermediateField.algebraMap_mem (IntermediateField.adjoin k {x - algebraMap k F a}) a)
    simpa using h2

theorem adjoin_singleton_inv_eq₃ (x : F) :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h1 := inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)
    simpa using h1

end Alg

end V
end PadicSections
