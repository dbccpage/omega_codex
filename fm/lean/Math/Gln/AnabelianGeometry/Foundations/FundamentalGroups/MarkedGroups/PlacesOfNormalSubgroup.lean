import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

namespace PadicSections
namespace G
namespace NormalSubgroupPlaces

theorem map_placeElement_comap {E G : Type} [Group E] [Group G] (f : E →* G) (N : Subgroup G) (g w : E) :
    f (placeElement₂ (N.comap f) g w) = placeElement₂ N (f g) (f w) := by
  unfold placeElement₂
  have hs : {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N.comap f} =
      {e : ℕ | 1 ≤ e ∧ f w * f g ^ e * (f w)⁻¹ ∈ N} := by
    ext e; simp only [Set.mem_ofPred_eq, Subgroup.mem_comap, map_mul, map_pow, map_inv]
  rw [hs, map_mul, map_mul, map_pow, map_inv]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem placeElement_mul_eq_conj (N : Subgroup G) [N.Normal] (g w a z : G) (ha : a ∈ N)
    (hz : z ∈ (Subgroup.zpowers g).topologicalClosure) :
    placeElement₂ N g (a * w * z) = a * placeElement₂ N g w * a⁻¹ := by
  unfold placeElement₂
  have hc : ∀ e : ℕ, a * w * z * g ^ e * (a * w * z)⁻¹ = a * (w * g ^ e * w⁻¹) * a⁻¹ := by
    intro e
    have := ClosedProcyclicSubgroups.comm g z hz e
    calc a * w * z * g ^ e * (a * w * z)⁻¹ = a * w * (z * g ^ e * z⁻¹) * w⁻¹ * a⁻¹ := by group
      _ = a * (w * g ^ e * w⁻¹) * a⁻¹ := by rw [this]; group
  have hs : {e : ℕ | 1 ≤ e ∧ a * w * z * g ^ e * (a * w * z)⁻¹ ∈ N} =
      {e : ℕ | 1 ≤ e ∧ w * g ^ e * w⁻¹ ∈ N} := by
    ext e
    simp only [Set.mem_ofPred_eq, hc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := N.mul_mem (N.mul_mem (N.inv_mem ha) h2) ha
      simpa [mul_assoc] using this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, N.mul_mem (N.mul_mem ha h2) (N.inv_mem ha)⟩
  rw [hs, ← hc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem eval_conj (N : Subgroup G) {n : ℕ} (ψ : N →* Multiplicative (ZMod n)) (a x : G)
    (ha : a ∈ N) : sdEval N ψ (a * x * a⁻¹) = sdEval N ψ x := by
  unfold sdEval
  by_cases hx : x ∈ N
  · have hm : a * x * a⁻¹ ∈ N := N.mul_mem (N.mul_mem ha hx) (N.inv_mem ha)
    rw [dif_pos hm, dif_pos hx]
    have : (⟨a * x * a⁻¹, hm⟩ : N) = ⟨a, ha⟩ * ⟨x, hx⟩ * ⟨a, ha⟩⁻¹ := rfl
    have h2 : ψ ⟨a * x * a⁻¹, hm⟩ = ψ ⟨x, hx⟩ := by
      rw [this, ψ.map_mul, ψ.map_mul, ψ.map_inv, mul_comm (ψ ⟨a, ha⟩) (ψ ⟨x, hx⟩),
        mul_inv_cancel_right]
    rw [h2]
  · have hm : a * x * a⁻¹ ∉ N := fun h => hx (by
      have := N.mul_mem (N.mul_mem (N.inv_mem ha) h) ha
      simpa [mul_assoc] using this)
    rw [dif_neg hm, dif_neg hx]

end NormalSubgroupPlaces
end G
end PadicSections
