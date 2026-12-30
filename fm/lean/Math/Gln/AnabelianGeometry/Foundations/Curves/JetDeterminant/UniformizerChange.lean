import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.CartierBasic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem VDetLoc_unif_val {w : HPlace k F} {π π' : F} (h : IsUnif w π) (h' : IsUnif w π') :
    w.1.valuation π = w.1.valuation π' :=
  le_antisymm (h'.2 π h.1) (h.2 π' h'.1)

theorem VDetLoc_unif_ne {w : HPlace k F} {π : F} (h : IsUnif w π) : π ≠ 0 := by
  intro h0
  exact Voc_unif_ne_zero w h (by rw [h0, map_zero])

theorem VDetLoc_change [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {w : HPlace k F} {π π' : F} (h : IsUnif w π) (h' : IsUnif w π') :
    ∃ u : F, dd (k := k) π = u • dd (k := k) π' ∧ w.1.valuation u ≤ 1 := by
  have hπ' := VDetLoc_unif_ne h'
  have hv' : w.1.valuation π' ≠ 0 := Voc_unif_ne_zero w h'
  set e := π / π'
  have he : w.1.valuation e ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hv')]
    exact h'.2 π h.1
  obtain ⟨e', hde, he'⟩ := VDetBase_derivInt p k F hp hF w π' h' e he
  have hπe : π = e * π' := by rw [div_mul_cancel₀ _ hπ']
  refine ⟨e + π' * e', ?_, ?_⟩
  · rw [hπe]
    simp only [dd] at hde ⊢
    rw [Derivation.leibniz, hde, smul_smul, add_smul, add_comm]
  · refine le_trans (w.1.valuation.map_add _ _) (max_le he ?_)
    rw [map_mul]
    exact mul_le_one' (le_of_lt h'.1) he'

theorem VDetLoc_transfer [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {w : HPlace k F} {π π' : F} (h : IsUnif w π) (h' : IsUnif w π') (ω : KaehlerDifferential k F)
    (g : F) (n : ℤ) (hω : ω = g • dd (k := k) π) (hg : w.1.valuation g ≤ w.1.valuation π ^ n) :
    ∃ g' : F, ω = g' • dd (k := k) π' ∧ w.1.valuation g' ≤ w.1.valuation π' ^ n := by
  obtain ⟨u, hu, hu1⟩ := VDetLoc_change hp hF h h'
  refine ⟨g * u, by rw [hω, hu, smul_smul], ?_⟩
  rw [map_mul, ← VDetLoc_unif_val h h']
  exact le_trans (mul_le_of_le_one_right' hu1) hg

end G
end PadicSections
