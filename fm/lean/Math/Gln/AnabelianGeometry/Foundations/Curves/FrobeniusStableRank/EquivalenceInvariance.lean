import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_ne_zero_of_isUnif₂ {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    (ht : IsUnif V t) : V.1.valuation t ≠ 0 := by
  intro h0
  apply V.2.2
  rw [eq_top_iff]
  intro a _
  by_contra ha
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le]; intro hle; exact ha ((V.1.valuation_le_one_iff a).1 hle)
  have hlt : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h2 := ht.2 _ hlt
  rw [h0, le_zero_iff, Valuation.zero_iff, inv_eq_zero] at h2
  subst h2; exact ha V.1.zero_mem

theorem valuation_pos_of_isUnif₅ {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    (ht : IsUnif V t) : 0 < V.1.valuation t := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₂ ht)

theorem valuation_unif_zpow_le_iff {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (m n : ℤ) : V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₅ ht) ht.1

theorem valuation_unif_zpow_lt_iff {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (m n : ℤ) : V.1.valuation t ^ m < V.1.valuation t ^ n ↔ n < m :=
  zpow_lt_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₅ ht) ht.1

theorem stableRank_eq_of_linearEquiv {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (e : V ≃ₗ[k] W) (T : V →+ V) (T' : W →+ W) (h : ∀ v, T' (e v) = e (T v)) :
    stableRank k T = stableRank k T' := by
  have hi : ∀ (i : ℕ) v, T'^[i] (e v) = e (T^[i] v) := by
    intro i; induction i with
    | zero => intro v; rfl
    | succ i ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]
  have hs : stablePartSet T' = (e : V →ₗ[k] W) '' stablePartSet T := by
    ext w
    simp only [stablePartSet, Set.mem_iInter, Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    constructor
    · intro hw
      refine ⟨e.symm w, fun i => ?_, by simp⟩
      obtain ⟨u, hu⟩ := hw i
      refine ⟨e.symm u, ?_⟩
      apply e.injective
      rw [← hi, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hu]
    · rintro ⟨v, hv, rfl⟩ i
      obtain ⟨u, hu⟩ := hv i
      exact ⟨e u, by rw [hi, hu]⟩
  unfold stableRank
  rw [hs, Submodule.span_image]
  exact (LinearEquiv.finrank_map_eq e _).symm

end G
end PadicSections
