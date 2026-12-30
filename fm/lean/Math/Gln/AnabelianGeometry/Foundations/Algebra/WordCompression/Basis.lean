import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Annihilator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem exists_eq_smul_add_smul_of_mem_spanXXSq {R : Type} [CommRing R] (c : R) (hc1 : IsUnit (c - 1)) (y : R[X])
    (hy : y ∈ SpanXXSq R) : ∃ f0 f1 : R, y = f0 • (Polynomial.X * (Polynomial.X - C c)) +
      f1 • (Polynomial.X * (Polynomial.X - C 1)) := by
  obtain ⟨α, β, rfl⟩ := mem_spanXXSq_iff.1 hy
  have hu : IsUnit (1 - c) := by
    have : 1 - c = -(c - 1) := by ring
    rw [this]; exact hc1.neg
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨(α + β) * v, β - (α + β) * v, ?_⟩
  have key : C ((α + β) * v) * (1 - C c) = C α + C β := by
    rw [← map_one C, ← map_sub, ← map_mul, ← map_add]
    congr 1
    rw [mul_assoc, mul_comm v, hv, mul_one]
  rw [smul_eq_C_mul, smul_eq_C_mul, map_sub C β, map_one]
  linear_combination (-Polynomial.X) * key

theorem X_mul_X_sub_C_linearIndependent_pair {R : Type} [CommRing R] (c : R) (hcu : IsUnit c) (hc1 : IsUnit (c - 1)) (f0 f1 : R)
    (h : f0 • (Polynomial.X * (Polynomial.X - C c)) + f1 • (Polynomial.X * (Polynomial.X - C 1)) = (0 : R[X])) :
    f0 = 0 ∧ f1 = 0 := by
  have h1 := congrArg (eval 1) h
  have hc := congrArg (eval c) h
  simp only [eval_add, eval_smul, eval_mul, eval_X, eval_sub, eval_C, eval_zero, smul_eq_mul] at h1 hc
  have hu : IsUnit (1 - c) := by
    have : 1 - c = -(c - 1) := by ring
    rw [this]; exact hc1.neg
  constructor
  · have : f0 * (1 - c) = 0 := by linear_combination h1
    exact (hu.mul_left_eq_zero).mp this
  · have : f1 * (c * (c - 1)) = 0 := by linear_combination hc
    exact ((hcu.mul hc1).mul_left_eq_zero).mp this

variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X)) (hu : u ≠ [])
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
  (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))

include hX hA hu hE hS1 in
theorem basis_wordImageLattice_of_reduction (v : Fin 2 → WordImageLattice X om j u)
    (hv0 : PsiIterate X om j (v 0) = Polynomial.X * (Polynomial.X - C (cK X om 1)))
    (hv1 : PsiIterate X om j (v 1) = Polynomial.X * (Polynomial.X - C 1)) :
    LinearIndependent (BaseWittLevelRing X om (j + 1)) v ∧ Submodule.span (BaseWittLevelRing X om (j + 1)) (Set.range v) = ⊤ := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  set π := WordImageProjection X om hA j u hu hE hS1
  apply linearIndependent_and_span_of_reduction ((p : ℕ) : BaseWittLevelRing X om (j + 1)) (j + 1) (prime_pow_kappa_eq_zero_Wv X om (j + 1))
    (QuotPowReduction (W0 X om) (p : W0 X om) j) (quotPowReduction_surjective X om j) (quotPowReduction_natCast_prime X om j)
    (exists_eq_prime_mul_of_quotPowReduction_eq_zero X om j) π
  · intro r x
    apply Subtype.ext
    show PsiIterate X om j (r • (x : (BaseWittLevelRing X om (j + 1))[X])) = _
    rw [psiIterate_smul X om hA j]; rfl
  · intro x hx
    have h0 : PsiIterate X om j x = 0 := by
      have := congrArg Subtype.val hx; exact this
    obtain ⟨y, hy, hxy⟩ := (down_ker X om hA j u hu hE _ x.2).1 h0
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  · exact exists_eq_prime_pow_smul_wordImageLattice X om hA j u hE
  · intro y
    obtain ⟨f0, f1, hf⟩ := exists_eq_smul_add_smul_of_mem_spanXXSq _ h.c1u _ y.2
    refine ⟨![f0, f1], ?_⟩
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    simp only [Submodule.coe_add, Submodule.coe_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [wordImageProjection_apply, wordImageProjection_apply, hv0, hv1]
    exact hf
  · intro f hf
    have hf' : f 0 • (Polynomial.X * (Polynomial.X - C (cK X om 1))) +
        f 1 • (Polynomial.X * (Polynomial.X - C 1)) = (0 : (BaseWittLevelRing X om 1)[X]) := by
      have := congrArg Subtype.val hf
      rw [Fin.sum_univ_two] at this
      simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] at this
      rw [wordImageProjection_apply, wordImageProjection_apply, hv0, hv1] at this
      exact this
    obtain ⟨e0, e1⟩ := X_mul_X_sub_C_linearIndependent_pair _ h.cu h.c1u _ _ hf'
    intro i; fin_cases i
    · exact e0
    · exact e1

end Hzk
end G
end PadicSections
