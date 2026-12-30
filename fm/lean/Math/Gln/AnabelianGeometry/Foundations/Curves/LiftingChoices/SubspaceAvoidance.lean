import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_of_isUnif₈ {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem mem_riemannRochSpace_iff_add_nonneg (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hY : IsDivOf k F f Y) : f ∈ LSp X ↔ ∀ V, 0 ≤ X V + Y V := by
  rw [mem_riemannRochSpace_iff_inL₃]
  exact ⟨fun h => PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunif h hY, fun h => PadicSections.G.V.inL_of_isDivOf_of_add_nonneg hY h⟩

theorem isUnif_of_isDivOf_eq_one {V : HPlace k F} {t f : F} {Y : HDiv k F} (ht : IsUnif V t)
    (hY : IsDivOf k F f Y) (h1 : Y V = 1) : IsUnif V f := by
  have e : V.1.valuation f = V.1.valuation t := by rw [hY V t ht, h1, zpow_one]
  exact ⟨e ▸ ht.1, fun a ha => e ▸ ht.2 a ha⟩

theorem pos_of_isDivOf_of_valuation_lt_one₂ {V : HPlace k F} {t f : F} {Y : HDiv k F} (ht : IsUnif V t)
    (hY : IsDivOf k F f Y) (h : V.1.valuation f < 1) : 0 < Y V := by
  by_contra h0
  have hv := PadicSections.G.V.valuation_pos_and_lt_one_of_isUnif ht
  rw [hY V t ht] at h
  have : (1 : V.1.ValueGroup) ≤ V.1.valuation t ^ Y V := by
    rw [← zpow_zero (V.1.valuation t)]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hv.1 hv.2).2 (by omega)
  exact absurd h (not_lt.2 this)

theorem riemannRochSpace_mono₃ (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {X X' : HDiv k F}
    (h : ∀ V, X V ≤ X' V) : LSp X ≤ LSp X' := by
  intro f hf
  by_cases hf0 : f = 0
  · rw [hf0]; exact Submodule.zero_mem _
  obtain ⟨Y, hY⟩ := hdiv f hf0
  rw [mem_riemannRochSpace_iff_add_nonneg hunif hY] at hf ⊢
  intro V; have := hf V; have := h V; omega

theorem exists_mem_forall_not_mem_submodule [Infinite k] (L : Submodule k F) {ι : Type} [Finite ι]
    (U : ι → Submodule k F) (hU : ∀ i, ¬ L ≤ U i) : ∃ x ∈ L, ∀ i, x ∉ U i := by
  by_contra hc
  push_neg at hc
  have hcov : ⋃ i, ((U i).comap L.subtype : Set L) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
      Set.mem_univ, iff_true]
    exact hc x x.2
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  apply hU i
  intro x hx
  have : (⟨x, hx⟩ : L) ∈ (U i).comap L.subtype := hi ▸ Submodule.mem_top
  simpa using this

end G
end PadicSections
