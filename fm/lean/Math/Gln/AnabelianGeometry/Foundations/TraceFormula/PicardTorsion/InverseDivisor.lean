import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PullbackDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation

noncomputable section

namespace PadicSections
namespace G
namespace CyclicCoverNormApplication

open B V K UnramifiedGaloisCover

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_const_div {a : k} (ha : a ≠ 0) {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F (algebraMap k F a / f) (-D) := by
  intro V t ht
  have hc : V.1.valuation (algebraMap k F a) = 1 := by
    have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
    have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 a⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hne : V.1.valuation (algebraMap k F a) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 ha
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)
  rw [map_div₀, hc, hf V t ht, Finsupp.neg_apply, zpow_neg, one_div]

theorem cyclicCoverNormDivisor_of_norm_of_hilbert90 (hN : UnramifiedCoverNorm.NormOrNormalizerStatement) (hDN : DivisorOfNorm) (hH : DivisorHilbert90) : UnramifiedCoverNorm.CyclicCoverNormDivisor := by
  intro k F F' _ _ _ _ _ _ _ _ hk hF hF' c l e hl hlk hrk τ hτ D' f' hf' hfD
  obtain ⟨a, h0, ha, hh0, hfa⟩ := hN k F F' hk hF hF' c l e hl hlk hrk ⟨τ, hτ⟩ f' hf'
  obtain ⟨-, -, hdiv', -, -, -, -⟩ := CBaseT_base k F' hF'
  obtain ⟨-, hunif, -, -, -, -, -⟩ := CBaseT_base k F hF
  set h := h0⁻¹ with hh
  have hne : h ≠ 0 := inv_ne_zero hh0
  have hnm : ConjugateProduct F h = (ConjugateProduct F h0)⁻¹ := by
    simp only [ConjugateProduct, hh, map_inv₀]
    exact finprod_inv_distrib _
  have hnm0 : ConjugateProduct F h0 ≠ 0 := by
    intro h0'
    rw [h0', mul_zero] at hfa
    exact hf' ((map_eq_zero_iff _ (algebraMap F F').injective).1 hfa)
  have hval : algebraMap F F' f' * ConjugateProduct F h = algebraMap k F' a := by
    rw [hnm, hfa, mul_assoc, mul_inv_cancel₀ hnm0, mul_one]
  obtain ⟨Eh, hEh⟩ := hdiv' h hne
  have hm : algebraMap F F' (algebraMap k F a / f') = ConjugateProduct F h := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← hval, mul_div_cancel_left₀ _
      ((map_ne_zero _).2 hf')]
  have hpush := hDN k F F' hF hF' c h Eh _ hne hEh hm
  have hpush' : c.push Eh = -((l ^ e) • D') :=
    isDivOf_unique_of_uniformizers₂ hunif hpush (isDivOf_const_div ha hfD)
  have hzero : c.push (c.pull D' + Eh) = 0 := by
    rw [map_add, CoverDegreePullback.push_pull, hpush', hrk, add_neg_cancel]
  obtain ⟨M, hM⟩ := hH k F F' hF hF' c τ hτ _ hzero
  refine ⟨M, h, a, hne, ha, ?_, hval⟩
  rw [hM, add_sub_cancel_left]
  exact hEh

end CyclicCoverNormApplication
end G
end PadicSections
