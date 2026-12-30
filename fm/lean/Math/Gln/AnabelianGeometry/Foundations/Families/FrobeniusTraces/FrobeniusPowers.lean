import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.FrobeniusElement

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace PlaceFrobeniusPowers

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem conj_mem_phiN (l : ℕ) (F : Subgroup E) (hF : F.Normal) :
    ∀ m (e : E), ∀ y ∈ frattiniSeries l F m, e * y * e⁻¹ ∈ frattiniSeries l F m := by
  intro m
  induction m with
  | zero => intro e y hy; exact hF.conj_mem y hy e
  | succ m ih =>
    intro e
    have hcl : IsClosed (((frattiniSeries l F (m + 1)).comap (MulAut.conj e).toMonoidHom : Subgroup E) : Set E) := by
      rw [Subgroup.coe_comap]
      exact (Subgroup.isClosed_topologicalClosure _).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)
    have hle : frattiniSeries l F (m + 1) ≤ (frattiniSeries l F (m + 1)).comap (MulAut.conj e).toMonoidHom := by
      show (Subgroup.closure _).topologicalClosure ≤ _
      apply Subgroup.topologicalClosure_minimal _ _ hcl
      rw [Subgroup.closure_le]
      rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, z, hz, rfl⟩)
      · show e * x ^ l * e⁻¹ ∈ frattiniSeries l F (m + 1)
        have : e * x ^ l * e⁻¹ = (e * x * e⁻¹) ^ l := by
          rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply]
        rw [this]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨_, ih e x hx, rfl⟩))
      · show e * (x * z * x⁻¹ * z⁻¹) * e⁻¹ ∈ frattiniSeries l F (m + 1)
        have : e * (x * z * x⁻¹ * z⁻¹) * e⁻¹ =
            (e * x * e⁻¹) * (e * z * e⁻¹) * (e * x * e⁻¹)⁻¹ * (e * z * e⁻¹)⁻¹ := by group
        rw [this]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
          (Or.inr ⟨_, ih e x hx, _, ih e z hz, rfl⟩))
    intro y hy
    exact hle hy

variable {K : Type} [Field K]

theorem maps_max (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ u ↔ a ∈ u)
    (t : HE.Cl K) (ht : t ∈ u) (hv : u.valuation t < 1) : u.valuation (g t) < 1 := by
  by_cases h0 : t = 0
  · subst h0; simp
  have hni : t⁻¹ ∉ u := by
    intro hi
    have h1 := (u.valuation_le_one_iff t⁻¹).2 hi
    rw [map_inv₀] at h1
    have hpos : 0 < u.valuation t := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h0
    exact absurd hv (not_lt.2 ((inv_le_one₀ hpos).1 h1))
  have hgi : (g t)⁻¹ ∉ u := by
    rw [← map_inv₀, hg]; exact hni
  have hgt0 : g t ≠ 0 := by simpa using h0
  by_contra hc0
  have hc := not_lt.1 hc0
  apply hgi
  rw [← u.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ hc

theorem fr_pow (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (h : HE.Fr p g u d) (k : ℕ) (hk : 1 ≤ k) : HE.Fr p (g ^ k) u (k * d) := by
  obtain ⟨hd, hg, hv⟩ := h
  have hmem : ∀ j : ℕ, ∀ a, (g ^ j) a ∈ u ↔ a ∈ u := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hg]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), hmem k, ?_⟩
  intro a ha
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : a ^ (p ^ (k * d)) ∈ u := u.pow_mem ha _
    have e1 : (g ^ (k + 1)) a - a ^ (p ^ ((k + 1) * d)) =
        g ((g ^ k) a - a ^ (p ^ (k * d))) + (g (a ^ (p ^ (k * d))) - (a ^ (p ^ (k * d))) ^ (p ^ d)) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub, ← pow_mul, ← pow_add, add_mul, one_mul]
      ring
    rw [e1]
    refine Valuation.map_add_lt _ ?_ (hv _ hb)
    exact maps_max g u hg _ (u.sub_mem ((hmem k a).2 ha) hb) ih

end PlaceFrobeniusPowers
end HR
end G
end PadicSections
