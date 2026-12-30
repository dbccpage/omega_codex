import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegreeStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_pos_of_isUnif₆ {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) {u : L}
    (hu : IsUnif V u) : 0 < V.1.valuation u := zero_lt_iff.2 (Voc_unif_ne_zero V hu)

theorem hasPoleOrderAt_of_isDivOf {k L : Type} [Field k] [Field L] [Algebra k L] {x : L} {D : HDiv k L}
    (hD : IsDivOf k L x D) (V : HPlace k L) : HasPoleOrderAt V x (-(D V)) := by
  intro u hu; rw [hD V u hu, neg_neg]

theorem divisor_apply_eq_neg_of_hasPoleOrderAt {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {u x : L}
    {D : HDiv k L} (hu : IsUnif V u) (hD : IsDivOf k L x D) {N : ℤ} (h : HasPoleOrderAt V x N) : D V = -N := by
  have h2 := h u hu
  rw [hD V u hu] at h2
  exact zpow_right_injective₀ (valuation_pos_of_isUnif₆ V hu) (ne_of_lt hu.1) h2

theorem hasPoleOrderAt_mul {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {x y : L}
    {a b : ℤ} (hx : HasPoleOrderAt V x a) (hy : HasPoleOrderAt V y b) : HasPoleOrderAt V (x * y) (a + b) := by
  intro u hu
  rw [map_mul, hx u hu, hy u hu, neg_add, zpow_add₀ (Voc_unif_ne_zero V hu)]

theorem isDivOf_apply_nonneg_of_mem {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {u x : L}
    {D : HDiv k L} (hu : IsUnif V u) (hD : IsDivOf k L x D) (hx : x ∈ V.1) : 0 ≤ D V := by
  have h1 : V.1.valuation x ≤ 1 := (V.1.valuation_le_one_iff _).2 hx
  rw [hD V u hu] at h1
  by_contra hlt
  rw [not_le] at hlt
  have h3 := zpow_right_strictAnti₀ (valuation_pos_of_isUnif₆ V hu) hu.1 hlt
  simp only [zpow_zero] at h3
  exact absurd h1 (not_le.2 h3)

theorem hasPoleOrderAt_of_hasPoleOnlyAt (hDP : DegreeEqPoleDivisorDegree) {k L : Type} [Field k] [IsAlgClosed k] [Field L]
    [Algebra k L] (hL : IsFunField k L) {c : HPlace k L} {f : L} {d : ℕ} (hd : 1 ≤ d)
    (hf : HasPoleOnlyAt c f d) : HasPoleOrderAt c f d := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k L hL
  have hf0 : f ≠ 0 := fun h => hf.2.2.1 (h ▸ c.1.zero_mem)
  obtain ⟨D, hD⟩ := hdiv f hf0
  have h1 := hDP k L hL f D hf.1 hD
  rw [hf.2.2.2] at h1
  have hnn : ∀ V, V ≠ c → 0 ≤ D V := fun V hV =>
    let ⟨_, hu'⟩ := hu V; isDivOf_apply_nonneg_of_mem hu' hD (hf.2.1 V hV)
  have h2 : D.support.sum (fun V => max (-(D V)) 0) = max (-(D c)) 0 := by
    rw [Finset.sum_eq_single c]
    · intro V _ hV; exact max_eq_right (by linarith [hnn V hV])
    · intro hc
      simp only [Finsupp.mem_support_iff, not_not] at hc
      simp [hc]
  rw [h2] at h1
  have hc : D c = -d := by
    rcases max_choice (-(D c)) 0 with h | h <;> rw [h] at h1 <;> omega
  intro u hu'
  rw [hD c u hu', hc]

end G
end PadicSections
