import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.GaussCriterion

noncomputable section

namespace PadicSections
namespace G

open Polynomial GrdNineDComp

theorem grdNineDComp_holds : CompositeValuationWithValue := by
  intro k₁ L _ _ _ hac O W hWc y hyW hyc β hβ
  have hmemW : ∀ c ∈ O, algebraMap k₁ L c ∈ W := fun c hc => by
    have : c ∈ W.comap (algebraMap k₁ L) := by rw [hWc]; exact hc
    exact this
  let ψ : O →+* W :=
    { toFun := fun c => ⟨algebraMap k₁ L c, hmemW c c.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let φ : O →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp ψ
  letI : Algebra O (IsLocalRing.ResidueField W) := φ.toAlgebra
  have hyβ : y - algebraMap k₁ L β ∈ W := sub_mem hyW (hmemW β hβ)
  let y' : W := ⟨_, hyβ⟩
  let t := IsLocalRing.residue W y'
  have hG := grdNineDGauss_holds k₁ L hac O W (y - algebraMap k₁ L β) hWc hyβ (fun c hc => by
      rw [sub_sub, ← map_add]; exact hyc _ (add_mem hβ hc))
  let A : Subring (IsLocalRing.ResidueField W) := (Algebra.adjoin O {t}).toSubring
  let tA : A := ⟨t, Algebra.subset_adjoin rfl⟩
  have hI : Ideal.span {tA} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have hu' : t * (u : IsLocalRing.ResidueField W) = 1 := congrArg Subtype.val hu
    have hmem : (u : IsLocalRing.ResidueField W) ∈ Algebra.adjoin O {t} := u.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hq' : eval₂ φ t q = (u : IsLocalRing.ResidueField W) := hq
    let F : O[X] := X * q - 1
    have h0 : IsLocalRing.residue W (eval₂ ψ y' F) = 0 := by
      rw [Polynomial.hom_eval₂]
      show eval₂ φ t F = 0
      simp only [F, eval₂_sub, eval₂_mul, eval₂_X, eval₂_one, hq', hu', sub_self]
    have hlt : W.valuation ((eval₂ ψ y' F : W) : L) < 1 := by
      rw [← W.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff]; exact h0
    have hcoe : ((eval₂ ψ y' F : W) : L) = aeval (y - algebraMap k₁ L β) (F.map O.subtype) := by
      rw [aeval_def, eval₂_map]
      have := Polynomial.hom_eval₂ F ψ W.subtype y'
      exact this
    have h1 := hG.2 (F.map O.subtype) (fun i => by rw [coeff_map]; exact (F.coeff i).2)
      ⟨0, by simp [F]⟩
    rw [← hcoe] at h1
    exact absurd h1 (ne_of_lt hlt)
  obtain ⟨R₀, hR₀A, hR₀I⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have ht : R₀.valuation t < 1 := R₀.mem_nonunits_iff.1 (hR₀I ⟨tA, Ideal.subset_span rfl, rfl⟩)
  refine ⟨comp W R₀, comp_le W R₀, fun c hc => ⟨hmemW c hc, hR₀A ?_⟩, ?_⟩
  · exact (Algebra.adjoin O {t}).algebraMap_mem (⟨c, hc⟩ : O)
  · refine GrdNineDGlue.lt_of_inv_not_mem ?_
    rintro ⟨hi, hi'⟩
    have hne : y - algebraMap k₁ L β ≠ 0 := by
      intro h
      have := hyc β hβ
      rw [h, map_zero] at this
      exact zero_ne_one this
    have hprod : y' * (⟨_, hi⟩ : W) = 1 := Subtype.ext (by simp [y', hne])
    have hts : t * IsLocalRing.residue W ⟨_, hi⟩ = 1 := by rw [← map_mul, hprod, map_one]
    have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one hts
    have hinv : IsLocalRing.residue W ⟨_, hi⟩ = t⁻¹ := eq_inv_of_mul_eq_one_right hts
    rw [hinv] at hi'
    exact GrdNineDGlue.inv_not_mem_of_lt ht0 ht hi'

end G
end PadicSections
