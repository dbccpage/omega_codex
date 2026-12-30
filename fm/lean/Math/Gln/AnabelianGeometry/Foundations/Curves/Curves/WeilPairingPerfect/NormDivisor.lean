import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormDivisorLemmas

namespace PadicSections
namespace K

open B V

theorem kummerNormDivisorEqPushforward_holds : KummerNormDivisorEqPushforward := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd h E n hh hE hn
  have hstd' := hstd
  obtain ⟨hF, hF', hl, -, hf0, hfD⟩ := hstd
  have := c.hfin
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  have hnm : ConjugateProduct F h = ∏ τ : F' ≃ₐ[F] F', τ h := finprod_eq_prod_of_fintype _
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, hnm] at hn
    exact Finset.prod_ne_zero_iff.2 (fun τ _ => (map_ne_zero τ).2 hh) hn.symm
  obtain ⟨X, hX⟩ := hB.2.2.1 n hn0
  have hdiv := ClPerfDivN_prod (k := k) E h hE (Finset.univ : Finset (F' ≃ₐ[F] F'))
  intro P t ht
  obtain ⟨W, hW, exists_place_above₆⟩ := ClPerf_fib k F F' l f D c hstd' P
  have hfree := ClPerf_free k F F' l f D c hstd' W
  subst hW
  obtain ⟨t', ht'⟩ := hB'.2.1 W
  have hram := (c.hres W).2 t t' ht ht'
  rw [pow_one] at hram
  have e1 := ClPerfDivY_ord c W n t (X (c.res W)) ht (hX _ t ht)
  rw [hram, hn, hnm, hdiv W t' ht'] at e1
  have e2 := zpow_exponent_inj_of_ne_one _ (Voc_unif_ne_zero _ ht') (ne_of_lt ht'.1) _ _ e1
  have e4 : ∀ τ : F' ≃ₐ[F] F', (HDiv.push (ConstantPreservingAut₄ (k := k) τ) E) W =
      E (HPlace.push (ConstantPreservingAut₄ (k := k) τ⁻¹) W) := by
    intro τ
    have hw : W = HPlace.push (ConstantPreservingAut₄ (k := k) τ) (HPlace.push (ConstantPreservingAut₄ (k := k) τ⁻¹) W) := by
      apply Subtype.ext
      ext x
      rw [ClPerfFib_mem, ClPerfFib_mem]
      simp [AlgEquiv.aut_inv]
    conv_lhs => rw [hw]
    exact HDiv.push_apply _ E _
  have e3 : (∑ τ : F' ≃ₐ[F] F', HDiv.push (ConstantPreservingAut₄ (k := k) τ) E) W = c.push E (c.res W) := by
    rw [Finsupp.finsetSum_apply, ClPerfDivN_sum c (c.res W) W hfree exists_place_above₆ E]
    simp_rw [e4]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => rfl)
  rw [hX _ t ht, ← e3, e2]

end K
end PadicSections
