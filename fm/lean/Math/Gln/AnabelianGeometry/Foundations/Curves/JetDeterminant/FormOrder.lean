import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.UniformizerChange

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem VDetLoc_step {w : HPlace k F} {π : F} (hπ : IsUnif w π) (a : F) (n : ℤ)
    (h : w.1.valuation a < w.1.valuation π ^ n) : w.1.valuation a ≤ w.1.valuation π ^ (n + 1) := by
  have hv : w.1.valuation π ≠ 0 := Voc_unif_ne_zero w hπ
  have hπ0 : π ≠ 0 := VDetLoc_unif_ne hπ
  have h1 : w.1.valuation (a * π ^ (-n)) < 1 := by
    rw [map_mul, map_zpow₀]
    have hpos : (0 : _) < w.1.valuation π ^ (-n) := zpow_pos (zero_lt_iff.2 hv) _
    calc w.1.valuation a * w.1.valuation π ^ (-n) < w.1.valuation π ^ n * w.1.valuation π ^ (-n) :=
          mul_lt_mul_of_pos_right h hpos
      _ = 1 := by rw [← zpow_add₀ hv, add_neg_cancel, zpow_zero]
  have h2 := hπ.2 _ h1
  have h3 : a = (a * π ^ (-n)) * π ^ n := by
    rw [mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
  rw [h3, map_mul, map_zpow₀, zpow_add₀ hv, zpow_one, mul_comm (w.1.valuation π ^ n)]
  gcongr

theorem VDetLoc_formIn_sub [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (E : HDiv k F) (ω : KaehlerDifferential k F) (hE : FormIn E ω) (w : HPlace k F) (π : F)
    (hπ : IsUnif w π) (g : F) (hg : ω = g • dd (k := k) π)
    (hv : w.1.valuation g ≤ w.1.valuation π ^ (-(E w) + 1)) :
    FormIn (E - Finsupp.single w 1) ω := by
  intro V τ hτ
  by_cases hV : V = w
  · subst hV
    have hexp : -((E - Finsupp.single V (1 : ℤ) : HDiv k F) V) = -(E V) + 1 := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_same]
      ring
    rw [hexp]
    exact VDetLoc_transfer hp hF hπ hτ ω g _ hg hv
  · have hexp : (E - Finsupp.single w (1 : ℤ) : HDiv k F) V = E V := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hV, sub_zero]
    rw [hexp]
    exact hE V τ hτ

theorem VDetLoc_formOrd [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (ω : KaehlerDifferential k F) (K : HDiv k F) (hK : ∀ E : HDiv k F, FormIn E ω ↔ -K ≤ E)
    (w : HPlace k F) (π : F) (hπ : IsUnif w π) (μ : F) (hμ : ω = μ • dd (k := k) π) :
    w.1.valuation μ = w.1.valuation π ^ (K w) := by
  have hdπ := dUniformizerNeZero_univ_zero p k F hp hF w π hπ
  have hle : w.1.valuation μ ≤ w.1.valuation π ^ (K w) := by
    obtain ⟨h, hh, hv⟩ := (hK (-K)).2 le_rfl w π hπ
    have : μ = h := smul_left_injective F hdπ (hμ.symm.trans hh)
    rw [this]
    simpa using hv
  refine le_antisymm hle (not_lt.1 (fun hlt => ?_))
  have h1 := VDetLoc_step hπ μ _ hlt
  have h2 := VDetLoc_formIn_sub hp hF (-K) ω ((hK (-K)).2 le_rfl) w π hπ μ hμ (by simpa using h1)
  have h3 := (hK _).1 h2 w
  simp [Finsupp.sub_apply] at h3

end G
end PadicSections
