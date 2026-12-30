import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormDivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Fibres
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
namespace UnramifiedGaloisCover

open B V K

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem cover_push_apply_eq_sum_conjugates [FiniteDimensional F F'] (c : UnramifiedGaloisCover₂ k F F') (P : HPlace k F)
    (W : HPlace k F')
    (hfree : ∀ τ τ' : F' ≃ₐ[F] F', HPlace.push (ConstantPreservingAut₄ (k := k) τ) W =
      HPlace.push (ConstantPreservingAut₄ (k := k) τ') W → τ = τ')
    (exists_place_above₆ : ∀ P' : HPlace k F', c.res P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) W)
    (E : HDiv k F') : c.push E P = ∑ τ : F' ≃ₐ[F] F', E (HPlace.push (ConstantPreservingAut₄ (k := k) τ) W) := by
  classical
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E1 E2 h1 h2 => rw [map_add, Finsupp.add_apply, h1, h2, ← Finset.sum_add_distrib]; rfl
  | single P' m =>
    simp only [UnramifiedGaloisCover₂.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      Finsupp.single_apply]
    by_cases hP : c.res P' = P
    · rw [if_pos hP]
      obtain ⟨τ0, rfl⟩ := (exists_place_above₆ P').1 hP
      rw [Finset.sum_eq_single τ0]
      · rw [if_pos rfl]
      · intro τ _ hτ
        rw [if_neg]
        intro h
        exact hτ (hfree τ τ0 h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hP]
      symm
      apply Finset.sum_eq_zero
      intro τ _
      rw [if_neg]
      rintro rfl
      exact hP ((exists_place_above₆ _).2 ⟨τ, rfl⟩)

theorem algebraMap_mem_iff_mem_res (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) :
    algebraMap F F' a ∈ P'.1 ↔ a ∈ (c.res P').1 := by
  rw [← (c.hres P').1, ValuationSubring.mem_comap]

theorem valuation_algebraMap_eq_one_of_res_unit (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F)
    (ha : (c.res P').1.valuation a = 1) : P'.1.valuation (algebraMap F F' a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : a ∈ (c.res P').1 := by rw [← ValuationSubring.valuation_le_one_iff, ha]
  have h2 : a⁻¹ ∈ (c.res P').1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, ha, inv_one]
  rw [← algebraMap_mem_iff_mem_res c] at h1 h2
  rw [← ValuationSubring.valuation_le_one_iff] at h1 h2
  rw [map_inv₀, map_inv₀] at h2
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := one_lt_inv_iff₀.2 ⟨?_, hlt⟩
  · exact absurd h2 (not_le.2 this)
  · rw [zero_lt_iff, Valuation.ne_zero_iff, map_ne_zero]; exact ha0

theorem valuation_algebraMap_eq_uniformizer_zpow (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') (a : F) (t : F) (m : ℤ)
    (ht : IsUnif (c.res P') t) (ha : (c.res P').1.valuation a = (c.res P').1.valuation t ^ m) :
    P'.1.valuation (algebraMap F F' a) = P'.1.valuation (algebraMap F F' t) ^ m := by
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  have hu : (c.res P').1.valuation (a / t ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, ha, div_self (zpow_ne_zero _ ht0)]
  have h1 := valuation_algebraMap_eq_one_of_res_unit c P' _ hu
  have ht0' : P'.1.valuation (algebraMap F F' t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact htne
  simp only [map_div₀, map_zpow₀] at h1
  rw [div_eq_one_iff_eq (zpow_ne_zero _ ht0')] at h1
  exact h1

theorem divisorOfNorm_holds : DivisorOfNorm := by
  intro k F F' _ _ _ _ _ _ _ _ hF hF' c h E n hh hE hn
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
  obtain ⟨W, hW, exists_place_above₆⟩ := c.exists_place_above₆ P
  have hfree := c.hfree W
  subst hW
  obtain ⟨t', ht'⟩ := hB'.2.1 W
  have hram := (c.hres W).2 t t' ht ht'
  rw [pow_one] at hram
  have e1 := valuation_algebraMap_eq_uniformizer_zpow c W n t (X (c.res W)) ht (hX _ t ht)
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
    rw [Finsupp.finsetSum_apply, cover_push_apply_eq_sum_conjugates c (c.res W) W hfree exists_place_above₆ E]
    simp_rw [e4]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => rfl)
  rw [hX _ t ht, ← e3, e2]

end UnramifiedGaloisCover
end G
end PadicSections
