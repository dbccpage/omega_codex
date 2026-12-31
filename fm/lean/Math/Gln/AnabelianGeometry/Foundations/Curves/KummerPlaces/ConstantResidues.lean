import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem degreeOnePlace_const (V : ValuationSubring F) (hV : ∀ c : k, algebraMap k F c ∈ V) {c : k}
    (hc : c ≠ 0) : V.valuation (algebraMap k F c) = 1 := by
  have h1 := (ValuationSubring.valuation_le_one_iff V _).2 (hV c)
  have h2 := (ValuationSubring.valuation_le_one_iff V _).2 (hV c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.valuation (algebraMap k F c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff, map_ne_zero]; exact hc
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem degreeOnePlace_res (V : HPlace k F) (hd : V.deg = 1) (u : F) (hu : u ∈ V.1) :
    ∃ c : k, V.1.valuation (u - algebraMap k F c) < 1 := by
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hnz : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    simp
  have hfr : Module.finrank k (V.ring ⧸ (V.max).comap V.ring.subtype) = 1 := hd
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hfr
    (Submodule.Quotient.mk (⟨u, hu⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (((c • (⟨1, h1⟩ : V.ring) - ⟨u, hu⟩ : V.ring)) : F) < 1 := hc
  have h3 : (((c • (⟨1, h1⟩ : V.ring) - ⟨u, hu⟩ : V.ring)) : F) = -(u - algebraMap k F c) := by
    simp [Algebra.smul_def]
  rw [h3, Valuation.map_neg] at h2
  exact h2

theorem degreeOnePlace_root {F₁ : Type} [Field F₁] [Algebra k F₁] [IsAlgClosed k] (W : ValuationSubring F₁)
    {l : ℕ} (hl : l ≠ 0) (c₀ : k) (ρ : F₁) (h : W.valuation (ρ ^ l - algebraMap k F₁ c₀) < 1) :
    ∃ d : k, d ^ l = c₀ ∧ W.valuation (ρ - algebraMap k F₁ d) < 1 := by
  classical
  set p : Polynomial k := Polynomial.X ^ l - Polynomial.C c₀ with hp
  have hm : p.Monic := Polynomial.monic_X_pow_sub_C c₀ hl
  have hp0 : p ≠ 0 := hm.ne_zero
  have he := (IsAlgClosed.splits p).eq_prod_roots
  rw [hm.leadingCoeff, map_one, one_mul] at he
  have hev : ρ ^ l - algebraMap k F₁ c₀ =
      (p.roots.map fun a => ρ - algebraMap k F₁ a).prod := by
    have := congrArg (Polynomial.aeval ρ) he
    rw [map_multiset_prod, Multiset.map_map] at this
    simpa [hp, Function.comp_def] using this
  by_contra hcon
  push Not at hcon
  have : 1 ≤ W.valuation (ρ ^ l - algebraMap k F₁ c₀) := by
    rw [hev, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have hr : a ^ l = c₀ := by
      have := (Polynomial.mem_roots hp0).1 ha
      simpa [hp, sub_eq_zero] using this
    exact hcon a hr
  exact absurd h (not_lt.2 this)

end G
end PadicSections
