import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem valuation_apply_lt_one_of_stabilises {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) {z : HE.Cl K} (hz : u.valuation z < 1) :
    u.valuation (g z) < 1 := by
  by_cases h0 : z = 0
  · subst h0; simp
  have hg0 : g z ≠ 0 := by simpa using h0
  have h1 : z⁻¹ ∉ u := by
    intro hm
    have h2 : 1 < u.valuation z⁻¹ := (u.valuation.one_lt_val_iff (inv_ne_zero h0)).2 (by simpa using hz)
    exact absurd ((u.valuation_le_one_iff _).2 hm) (not_le.2 h2)
  have h3 : (g z)⁻¹ ∉ u := by
    rw [← map_inv₀]; exact fun hm => h1 ((hg _).1 hm)
  have h4 : 1 < u.valuation (g z)⁻¹ := by
    rw [← not_le]; exact fun hm => h3 ((u.valuation_le_one_iff _).1 hm)
  simpa using (u.valuation.one_lt_val_iff (inv_ne_zero hg0)).1 h4

theorem inv_apply_mem_iff_of_stabilises {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) : ∀ a : HE.Cl K, g⁻¹ a ∈ u ↔ a ∈ u := by
  intro a
  have := hg (g⁻¹ a)
  rw [show g (g⁻¹ a) = a from by simp [AlgEquiv.aut_inv]] at this
  exact this.symm

theorem frobenius_pow_mul_degree {K : Type} [Field K] (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (d : ℕ) (hF : HE.Fr p g u d) : ∀ j : ℕ, 1 ≤ j → HE.Fr p (g ^ j) u (d * j) := by
  obtain ⟨hd, hm, hv⟩ := hF
  have hmem : ∀ j : ℕ, ∀ a : HE.Cl K, (g ^ j) a ∈ u ↔ a ∈ u := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ k ih => intro a; rw [pow_succ', AlgEquiv.mul_apply, hm, ih]
  intro j hj
  refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), hmem j, ?_⟩
  induction j with
  | zero => omega
  | succ k ih =>
    intro a ha
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using hv a ha
    have hb := ih hk a ha
    have hc : a ^ (p ^ (d * k)) ∈ u := u.pow_mem ha _
    have e1 : (g ^ (k + 1)) a - a ^ (p ^ (d * (k + 1))) =
        g ((g ^ k) a - a ^ (p ^ (d * k))) + (g (a ^ (p ^ (d * k))) - (a ^ (p ^ (d * k))) ^ (p ^ d)) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub, ← pow_mul, ← pow_add, mul_add, mul_one]
      ring
    rw [e1]
    exact Valuation.map_add_lt _ (valuation_apply_lt_one_of_stabilises g u hm hb) (hv _ hc)

end HR
end G
end PadicSections

namespace PadicSections
namespace G
namespace HR

theorem inertAt_inv_mul_of_frobenius {K : Type} [Field K] (p : ℕ) (g1 g2 : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (D : ℕ) (h1 : HE.Fr p g1 u D) (h2 : HE.Fr p g2 u D) : HE.InertAt (g1⁻¹ * g2) u := by
  obtain ⟨-, hm1, hv1⟩ := h1
  obtain ⟨-, hm2, hv2⟩ := h2
  have hi := inv_apply_mem_iff_of_stabilises g1 u hm1
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hi, hm2], fun a ha => ?_⟩
  have hg : g1 ((g1⁻¹ * g2) a - a) = (g2 a - a ^ (p ^ D)) - (g1 a - a ^ (p ^ D)) := by
    rw [map_sub, AlgEquiv.mul_apply, show g1 (g1⁻¹ (g2 a)) = g2 a from by simp [AlgEquiv.aut_inv]]
    ring
  have hl : u.valuation (g1 ((g1⁻¹ * g2) a - a)) < 1 := by
    rw [hg, sub_eq_add_neg]
    exact Valuation.map_add_lt _ (hv2 a ha) (by rw [Valuation.map_neg]; exact hv1 a ha)
  have := valuation_apply_lt_one_of_stabilises g1⁻¹ u hi hl
  rwa [show g1⁻¹ (g1 ((g1⁻¹ * g2) a - a)) = (g1⁻¹ * g2) a - a from by simp [AlgEquiv.aut_inv]] at this

theorem act_eq_self_of_stabilises {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) : HE.act g u = u := by
  ext a
  show (g.symm : HE.Cl K →+* HE.Cl K) a ∈ u ↔ a ∈ u
  have := hg (g.symm a)
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

end HR
end G
end PadicSections
