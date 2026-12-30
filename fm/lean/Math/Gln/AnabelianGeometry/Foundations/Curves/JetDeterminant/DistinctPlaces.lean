import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.BoundsAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.SmallCoefficients

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

def JetColumnIndex {p : ℕ} (s : Fin (p - 1)) : Fin p := ⟨s, by have := s.isLt; omega⟩

theorem jetDet_below_bound_at_distinct_places [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (hK : IsFunField k K₁) (hRes : ResidueMatrixKernelVector)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C) {t : F}
    (Dt Kt : HDiv k F)
    (hDt : ∀ (w : HPlace k F) (π : F), IsUnif w π → w.1.valuation t = w.1.valuation π ^ (Dt w))
    (hKt : ∀ (w : HPlace k F) (π μ : F), IsUnif w π → dd (k := k) t = μ • dd (k := k) π →
        w.1.valuation μ = w.1.valuation π ^ (Kt w))
    (hμex : ∀ (w : HPlace k F) (π : F), IsUnif w π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π)
    (E : HDiv k F) {N : ℕ} (ω : Fin N × Fin (p - 1) → KaehlerDifferential k F)
    (hind : LinearIndependent k ω) (hform : ∀ i, FormIn ((p : ℤ) • E) (ω i))
    (a : Fin N × Fin (p - 1) → Fin p → F)
    (ha : ∀ i, ω i = (∑ j : Fin p, a i j ^ p * t ^ (j : ℕ)) • dd (k := k) t)
    (ha0 : ∀ i (j : Fin p), (j : ℕ) = p - 1 → a i j = 0)
    (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) (ws : Fin N → HPlace k F)
    (hw : ∀ j, VBelow (z j) P (ws j)) (hinj : Function.Injective ws)
    (hgood : ∀ j, Kt (ws j) = 0 ∧ Dt (ws j) = 0)
    (πs : Fin N → F) (hπ : ∀ j, IsUnif (ws j) (πs j)) (T : K₁) (hT : IsUnif P T) (e : Fin N → ℤ)
    (he : ∀ j, P.1.valuation (z j (πs j)) = P.1.valuation T ^ (e j))
    (hdet : P.1.valuation (Matrix.det (fun i (c : Fin N × Fin (p - 1)) => z c.1 (a i (JetColumnIndex c.2)))) <
      P.1.valuation T ^ (∑ j, ((p - 1 : ℕ) : ℤ) * (e j * (-(E (ws j)))))) :
    HasExactFormDivisorGe (k := k) ((p : ℤ) • ((∑ j, Finsupp.single (ws j) (1 : ℤ)) - E)) := by
  set x : Fin N × Fin (p - 1) → Fin N × Fin (p - 1) → F := fun i c => a i (JetColumnIndex c.2)
  have hx : ∀ i (c : Fin N × Fin (p - 1)),
      (ws c.1).1.valuation (x i c) ≤ (ws c.1).1.valuation (πs c.1) ^ (-(E (ws c.1))) := by
    intro i c
    have := VDetG_lowF hp hF hC Dt Kt hDt hKt hμex E (ω i) (hform i) (a i) (ha i) (ws c.1) (πs c.1)
      (hπ c.1) (JetColumnIndex c.2)
    rw [(hgood c.1).1, (hgood c.1).2] at this
    simpa using this
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_comb_of_valuation_det_lt hRes hK z P ws hw πs hπ T hT e he (fun j => E (ws j)) x hx hdet
  refine form_combination_small_coeffs_at_places hp hF t E ω hind hform a ha ha0 ws hinj ?_ ?_ b hb0 ?_
  · intro j
    rw [hDt (ws j) (πs j) (hπ j), (hgood j).2, zpow_zero]
  · intro j π hπ'
    obtain ⟨μ, hμ⟩ := hμex (ws j) π hπ'
    refine ⟨μ, hμ, ?_⟩
    rw [hKt (ws j) π μ hπ' hμ, (hgood j).1, zpow_zero]
  · intro j
    refine ⟨πs j, hπ j, fun s => ?_⟩
    by_cases hs : (s : ℕ) = p - 1
    · have h0 : ∑ i, algebraMap k F (b i) * a i s = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [ha0 i s hs, mul_zero])
      rw [h0, map_zero]
      exact zero_le'
    · have hs' : (s : ℕ) < p - 1 := by have := s.isLt; omega
      have := hb (j, ⟨s, hs'⟩)
      have hcol : JetColumnIndex (p := p) (⟨s, hs'⟩ : Fin (p - 1)) = s := Fin.ext rfl
      simpa [x, hcol] using this

end G
end PadicSections
