import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.Basic
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.TensorDerivation
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.TopCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.PowerIndependence
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.CoefficientRelation

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z TensorProduct

theorem hFrob_holds : FrobeniusJacobsonCartierSpan := by
  intro hJ k F _ _ _ _ p _ _ hp2 g hF hg ω hω S _ _ ι _ σ gb cc hσ hid j
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  by_cases hS : Subsingleton S
  · rw [Subsingleton.elim (cc j ^ p) 0]; exact Submodule.zero_mem _
  rw [not_subsingleton_iff_nontrivial] at hS
  obtain ⟨V, t, -, ht, hs, C, hC, hCh, hCO⟩ := cartier_exists_isUnif_dd_frobenius_relation p k F hp hF
  set DF := derivByElement t ht hs with hDFdef
  have hDt : DF t = 1 := derivByElement_t t ht hs
  set φ : Fin g → F := fun i => coeffInDifferentialBasis t ht hs (ω i) with hφdef
  have hφ : ∀ i, ω i = φ i • dd (k := k) t := fun i => derivByElement_eq t ht hs (ω i)
  have hPB := existsUniquePBasisCoords_holds k F p hF t ht
  choose u hu using fun i => (hPB (φ i)).exists
  let last : Fin p := ⟨p - 1, by have := hp.pos; omega⟩
  have hreg : ∀ i, FormIn (0 : HDiv k F) (C (ω i)) := by
    intro i W τ hτ
    obtain ⟨h, e, hv⟩ := hω.2.1 i W τ hτ
    obtain ⟨h', e', hv'⟩ := hCO C hC W τ hτ h 0 0 (by simp) (by simpa using hv)
    exact ⟨h', by rw [e, e'], by simpa using hv'⟩
  have hspan : ∀ i, ∃ a : Fin g → k, ∑ j, a j • ω j = C (ω i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun k).1 (hω.2.2 _ (hreg i))
  choose a ha using hspan
  have hCw : ∀ i, C (ω i) = u i last • dd (k := k) t := by
    intro i
    rw [hφ i, show φ i = _ from hu i]
    exact hCh C hC t (u i) last rfl
  have hul : ∀ i, u i last = ∑ j, algebraMap k F (a i j) * φ j := by
    intro i
    apply smul_left_injective F ht
    show u i last • dd (k := k) t = (∑ j, algebraMap k F (a i j) * φ j) • dd (k := k) t
    rw [← hCw, ← ha i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ j, mul_smul, algebraMap_smul]
  have hDφ : ∀ i, (⇑DF)^[p - 1] (φ i) = -∑ j, algebraMap k F (a i j ^ p) * φ j ^ p := by
    intro i
    rw [derivation_iterate_eq_neg_top_coeff_pow p DF t hDt (φ i) (u i) (hu i) last rfl, hul i, sum_pow_char]
    simp only [mul_pow, map_pow]
  have hDp : ∀ f, (⇑DF)^[p] f = 0 := fun f => by
    obtain ⟨v, hv, -⟩ := hPB f
    exact derivation_iterate_char_eq_zero_of_pBasis p DF t hDt f v hv
  have hφli : LinearIndependent k φ := by
    have e : ω = (((LinearMap.toSpanSingleton F _ (dd (k := k) t)).restrictScalars k) ∘ φ) :=
      funext hφ
    rw [e] at hω
    exact LinearIndependent.of_comp _ hω.1
  have hφp := linearIndependent_pow_char_of_perfect p φ hφli
  have hid' : -(∑ r, σ r ⊗ₜ[k] DF (gb r)) =
      (∑ i, cc i ⊗ₜ[k] φ i) - ∑ r, ∑ i, (σ r * cc i) ⊗ₜ[k] (gb r * φ i) := by
    have := congrArg (LinearMap.lTensor S ((coeffInDifferentialBasis t ht hs).restrictScalars k)) hid
    simp only [map_neg, map_sum, map_sub, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
      map_smul, smul_eq_mul] at this
    exact this
  rw [coeff_pow_char_eq_sum_smul hJ p DF hDp φ hφp a hDφ σ gb cc hσ hid' j]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end G
end PadicSections
