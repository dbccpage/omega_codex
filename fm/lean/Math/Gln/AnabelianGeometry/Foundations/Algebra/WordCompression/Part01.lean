import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Annihilator
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.KernelLine

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X)) (hu : u ≠ [])
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
  (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))

include hX in
theorem nontrivial_Wv_succ : Nontrivial (BaseWittLevelRing X om (j + 1)) := by
  haveI := nontrivial_Wv_one X hX om
  exact (QuotPowReduction (W0 X om) (p : W0 X om) j).domain_nontrivial

include hX hA hu hE hS1 in
theorem exists_smul_of_X_sub_C_pow_dvd_wordImageLattice (t : W0 X om) (ht : t ^ qq X = t)
    (hw : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t : BaseWittLevelRing X om 1))
    (hinv : ∀ Q : (BaseWittLevelRing X om (j + 1))[X], ∃ Q', PolyWordOperator X om (j + 1) u
      ((Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) * Q) =
        (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) * Q')
    (x : WordImageLattice X om j u)
    (hxg : ∃ Q, (x : (BaseWittLevelRing X om (j + 1))[X]) =
      (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) * Q)
    (hxd : PsiIterate X om j x = Polynomial.X * (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t))) :
    ∀ y : WordImageLattice X om j u, (∃ Q, (y : (BaseWittLevelRing X om (j + 1))[X]) =
      (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) * Q) →
      ∃ r : BaseWittLevelRing X om (j + 1), y = r • x := by
  haveI := nontrivial_Wv_succ X hX om j
  set g := (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)) ^ (qq X ^ j) with hgdef
  have hg : g.Monic := (monic_X_sub_C _).pow _
  let θ : WordImageLattice X om j u →ₗ[BaseWittLevelRing X om (j + 1)] (BaseWittLevelRing X om (j + 1))[X] := (modByMonicHom g).comp (WordImageLattice X om j u).subtype
  have hmodL : ∀ q : (BaseWittLevelRing X om (j + 1))[X], q %ₘ g ∈ (TargetPolynomialModel X om).L (j + 1) := by
    intro q
    show q %ₘ g ∈ Polynomial.degreeLT _ _
    rw [Polynomial.mem_degreeLT]
    refine (degree_modByMonic_lt q hg).trans_le ?_
    have hdg : g.degree ≤ ((qq X ^ j : ℕ) : WithBot ℕ) := by
      rw [hgdef]
      refine (degree_pow_le _ _).trans ?_
      calc (qq X ^ j) • (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ (j + 1)}) t)).degree ≤ (qq X ^ j) • (1 : WithBot ℕ) :=
            nsmul_le_nsmul_right (degree_X_sub_C_le _) _
        _ = ((qq X ^ j : ℕ) : WithBot ℕ) := by simp
    refine hdg.trans ?_
    have : qq X ^ j ≤ 3 * qq X ^ (j + 1 - 1) + 1 := by rw [Nat.add_sub_cancel]; omega
    exact_mod_cast this
  let σ : (BaseWittLevelRing X om (j + 1))[X] →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j u :=
    LinearMap.codRestrict (WordImageLattice X om j u) ((PolyWordOperator X om (j + 1) u).comp (modByMonicHom g)) (fun q => ⟨q %ₘ g, hmodL q, rfl⟩)
  have hmm : ∀ q : (BaseWittLevelRing X om (j + 1))[X], (q %ₘ g) %ₘ g = q %ₘ g :=
    fun q => (modByMonic_eq_self_iff hg).mpr (degree_modByMonic_lt q hg)
  have hσ : ∀ m, θ (σ (θ m)) = θ m := by
    intro m
    show (PolyWordOperator X om (j + 1) u ((m : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g %ₘ g)) %ₘ g = (m : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g
    rw [hmm]
    obtain ⟨Q', hQ'⟩ := hinv ((m : (BaseWittLevelRing X om (j + 1))[X]) /ₘ g)
    have h1 : PolyWordOperator X om (j + 1) u (m : (BaseWittLevelRing X om (j + 1))[X]) = PolyWordOperator X om (j + 1) u ((m : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g) + g * Q' := by
      conv_lhs => rw [← modByMonic_add_div (m : (BaseWittLevelRing X om (j + 1))[X]) g]
      rw [map_add, hQ']
    have h2 := polyWordOperator_eq_self_of_mem_wordImageLattice X om j u hE _ m.2
    have h3 : (g * Q') %ₘ g = 0 := (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_right _ _)
    have h4 := (modByMonicHom g).map_add (PolyWordOperator X om (j + 1) u ((m : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g)) (g * Q')
    simp only [modByMonicHom_apply] at h4
    rw [← h1, h2, h3, add_zero] at h4
    exact h4.symm
  have hQ : ∀ q : (BaseWittLevelRing X om (j + 1))[X], ((p : ℕ) : BaseWittLevelRing X om (j + 1)) • q = 0 →
      ∃ q', q = ((p : ℕ) : BaseWittLevelRing X om (j + 1)) ^ (j + 1 - 1) • q' := by
    intro q hq
    have := exists_eq_smul_support_subset_of_smul_eq_zero _ _ (exists_eq_prime_pow_mul_of_prime_pow_mul_eq_zero X om 1 (j + 1) (by omega)) q (by rw [pow_one]; exact hq)
    obtain ⟨q', h, -⟩ := this
    exact ⟨q', h⟩
  set π := WordImageProjection X om hA j u hu hE hS1
  have key := ker_eq_line_of_reduction_line ((p : ℕ) : BaseWittLevelRing X om (j + 1)) (j + 1) (by omega) (prime_pow_kappa_eq_zero_Wv X om (j + 1)) θ σ hσ hQ
    (QuotPowReduction (W0 X om) (p : W0 X om) j) (quotPowReduction_surjective X om j) π
    (by
      intro r z
      apply Subtype.ext
      show PsiIterate X om j (r • (z : (BaseWittLevelRing X om (j + 1))[X])) = _
      rw [psiIterate_smul X om hA j]; rfl)
    (by
      intro z hz
      have h0 : PsiIterate X om j z = 0 := congrArg Subtype.val hz
      obtain ⟨y, hy, hzy⟩ := (down_ker X om hA j u hu hE _ z.2).1 h0
      exact ⟨⟨y, hy⟩, Subtype.ext hzy⟩)
    x
    (by
      obtain ⟨Q, hQx⟩ := hxg
      show (x : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g = 0
      rw [modByMonic_eq_zero_iff_dvd hg, hQx]; exact dvd_mul_right _ _)
    (by
      intro y hy
      have hy' : (y : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g = 0 := hy
      rw [modByMonic_eq_zero_iff_dvd hg] at hy'
      obtain ⟨Q, hQy⟩ := hy'
      have hd : PsiIterate X om j y = (Polynomial.X - C (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t)) *
          PsiIterate X om j Q := by
        rw [hQy]; exact psiIterate_X_sub_C_pow_mul X hX om t ht j Q
      have hmem := psiIterate_mem_spanXXSq X om hA j u hu hE hS1 _ y.2
      have hev : eval (Ideal.Quotient.mk (Ideal.span {(p : W0 X om) ^ 1}) t) (PsiIterate X om j y) = 0 := by
        rw [hd]; simp
      obtain ⟨r, hr⟩ := exists_eq_C_mul_of_mem_spanXXSq_of_eval_eq_zero hw hmem hev
      refine ⟨r, Subtype.ext ?_⟩
      show PsiIterate X om j y = r • PsiIterate X om j x
      rw [hr, hxd, smul_eq_C_mul])
  intro y hy
  apply key y
  obtain ⟨Q, hQy⟩ := hy
  show (y : (BaseWittLevelRing X om (j + 1))[X]) %ₘ g = 0
  rw [modByMonic_eq_zero_iff_dvd hg, hQy]; exact dvd_mul_right _ _

end Hzk
end G
end PadicSections
