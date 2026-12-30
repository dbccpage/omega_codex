import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.WordImage
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.BasisLifting
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.QuotientRingAnnihilators
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.CoefficientwiseDivision
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.CoefficientRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X)) (hu : u ≠ [])
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
  (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))

theorem psiIterate_add (x y : (BaseWittLevelRing X om (j + 1))[X]) :
    PsiIterate X om j (x + y) = PsiIterate X om j x + PsiIterate X om j y := by
  rw [← psiIterate_eq, ← psiIterate_eq, ← psiIterate_eq]
  exact iteratePsiToLevelOne_add (TargetPolynomialModel X om) j x y

include hA in
theorem psiIterate_smul (r : BaseWittLevelRing X om (j + 1)) (x : (BaseWittLevelRing X om (j + 1))[X]) :
    PsiIterate X om j (r • x) = QuotPowReduction (W0 X om) (p : W0 X om) j r • PsiIterate X om j x := by
  rw [← psiIterate_eq, ← psiIterate_eq]
  exact iteratePsiToLevelOne_smul (TargetPolynomialModel X om) hA j r x

def WordImageProjection : WordImageLattice X om j u →+ SpanXXSq (BaseWittLevelRing X om 1) :=
  AddMonoidHom.mk' (fun x => ⟨PsiIterate X om j x, psiIterate_mem_spanXXSq X om hA j u hu hE hS1 x x.2⟩)
    (fun x y => Subtype.ext (psiIterate_add X om j x y))

theorem wordImageProjection_apply (x : WordImageLattice X om j u) :
    (WordImageProjection X om hA j u hu hE hS1 x : (BaseWittLevelRing X om 1)[X]) = PsiIterate X om j x := rfl

theorem exists_eq_prime_mul_of_quotPowReduction_eq_zero (r : BaseWittLevelRing X om (j + 1)) (hr : QuotPowReduction (W0 X om) (p : W0 X om) j r = 0) :
    ∃ s, r = ((p : ℕ) : BaseWittLevelRing X om (j + 1)) * s := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [quotPowReduction_mk, Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at hr
  obtain ⟨b, rfl⟩ := hr
  exact ⟨Ideal.Quotient.mk _ b, by rw [map_mul, map_natCast]⟩

theorem quotPowReduction_natCast_prime : QuotPowReduction (W0 X om) (p : W0 X om) j ((p : ℕ) : BaseWittLevelRing X om (j + 1)) = 0 := by
  rw [map_natCast]; exact natCast_prime_baseWittLevelRing_one X om

theorem quotPowReduction_surjective : Function.Surjective (QuotPowReduction (W0 X om) (p : W0 X om) j) := by
  intro r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem natCast_p_ne_zero_witt : (p : W0 X om) ≠ 0 := by
  intro h
  have : ((p : W0 X om) : PadicAlgCl p) = 0 := by rw [h]; rfl
  rw [Subring.coe_natCast] at this
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this

theorem exists_eq_prime_pow_mul_of_prime_pow_mul_eq_zero (i k : ℕ) (hi : i ≤ k) (r : BaseWittLevelRing X om k) (hr : ((p : ℕ) : BaseWittLevelRing X om k) ^ i * r = 0) :
    ∃ s, r = ((p : ℕ) : BaseWittLevelRing X om k) ^ (k - i) * s := by
  have e : ∀ m, ((p : ℕ) : BaseWittLevelRing X om k) ^ m = Ideal.Quotient.mk _ ((p : W0 X om) ^ m) := by
    intro m; rw [map_pow, map_natCast]
  rw [e] at hr ⊢
  exact exists_eq_pow_sub_mul_of_pow_mul_eq_zero (natCast_p_ne_zero_witt X om) k i hi r hr

include hA hE in
theorem exists_eq_prime_pow_smul_wordImageLattice (i : ℕ) (hi : i ≤ j + 1) (m : WordImageLattice X om j u)
    (hm : ((p : ℕ) : BaseWittLevelRing X om (j + 1)) ^ i • m = 0) :
    ∃ m' : WordImageLattice X om j u, m = ((p : ℕ) : BaseWittLevelRing X om (j + 1)) ^ (j + 1 - i) • m' := by
  have hm1 : ((p : ℕ) : BaseWittLevelRing X om (j + 1)) ^ i • (m : (BaseWittLevelRing X om (j + 1))[X]) = 0 := by
    have := congrArg Subtype.val hm; simpa using this
  obtain ⟨g, hg, hsupp⟩ := exists_eq_smul_support_subset_of_smul_eq_zero _ _ (exists_eq_prime_pow_mul_of_prime_pow_mul_eq_zero X om i (j + 1) hi) _ hm1
  have hmL := mem_lattice_of_mem_wordImageLattice X om hA j u _ m.2
  have hgL : g ∈ (TargetPolynomialModel X om).L (j + 1) := by
    show g ∈ Polynomial.degreeLT _ _
    have hmL' : (m : (BaseWittLevelRing X om (j + 1))[X]) ∈ Polynomial.degreeLT _ (3 * qq X ^ (j + 1 - 1) + 1) := hmL
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hmL' ⊢
    intro n hn
    by_contra h0
    have := hsupp (Polynomial.mem_support_iff.mpr h0)
    exact (Polynomial.mem_support_iff.mp this) (hmL' n hn)
  refine ⟨⟨PolyWordOperator X om (j + 1) u g, ⟨g, hgL, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  rw [Submodule.coe_smul]
  show (m : (BaseWittLevelRing X om (j + 1))[X]) = _ • PolyWordOperator X om (j + 1) u g
  rw [← map_smul, ← hg, polyWordOperator_eq_self_of_mem_wordImageLattice X om j u hE _ m.2]

end Hzk
end G
end PadicSections
