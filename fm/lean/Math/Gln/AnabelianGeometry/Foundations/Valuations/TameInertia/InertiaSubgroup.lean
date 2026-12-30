import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RootOfUniformiser

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mul_mem_kSet {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨n', hn', hyn⟩ := hy
  refine ⟨n * n', Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  have h1 := pow_prime_pow_mul_eq_self₄ hxn n'
  have h2 := pow_prime_pow_mul_eq_self₄ hyn n
  rw [Nat.mul_comm] at h2
  rw [mul_pow, h1, h2]

theorem zpow_mem_constants {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (z : ℤ) : x ^ z ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxn]

theorem valuation_eq_one_of_unit {w : ValuationSubring (HE.Cl K)} {y : HE.Cl K} (hy : y ∈ w) (hy' : y⁻¹ ∈ w) (h0 : y ≠ 0) :
    w.valuation y = 1 := by
  have h1 := (ValuationSubring.valuation_le_one_iff w y).2 hy
  have h2 := (ValuationSubring.valuation_le_one_iff w y⁻¹).2 hy'
  have h3 : w.valuation y * w.valuation y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  rcases lt_or_eq_of_le h1 with h | h
  · exact absurd h3 (ne_of_lt (mul_lt_one_of_lt_of_le h h2))
  · exact h

theorem apply_div_self_mem_of_preserves {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hP : ∀ b, σ b ∈ w ↔ b ∈ w) {x : HE.Cl K}
    (hx : x ≠ 0) : σ x / x ∈ w := by
  by_contra hno
  obtain ⟨k, hk, hkx⟩ := exists_pos_pow_apply_eq_self σ x
  have hz : x / σ x ∈ w := by
    rcases ValuationSubring.mem_or_inv_mem w (σ x / x) with h | h
    · exact absurd h hno
    · rwa [inv_div] at h
  have hz' : (x / σ x)⁻¹ ∉ w := by rwa [inv_div]
  have hσx : ∀ j, (σ ^ j) x ≠ 0 := fun j h => hx ((σ ^ j).injective (by rw [h, map_zero]))
  have key : ∀ j, 1 ≤ j → x / (σ ^ j) x ∈ w ∧ (x / (σ ^ j) x)⁻¹ ∉ w := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simp only [zero_add, pow_one]; exact ⟨hz, hz'⟩
      obtain ⟨ih1, ih2⟩ := ih hpos
      have hb : (σ ^ j) (x / σ x) ∈ w := (pow_apply_mem_iff hP j _).2 hz
      have hb' : ((σ ^ j) (x / σ x))⁻¹ ∉ w := by
        rw [← map_inv₀]; exact fun h => hz' ((pow_apply_mem_iff hP j _).1 h)
      have e : x / (σ ^ (j + 1)) x = (x / (σ ^ j) x) * (σ ^ j) (x / σ x) := by
        rw [map_div₀, ← AlgEquiv.mul_apply, ← pow_succ]
        rw [div_mul_div_comm, mul_comm x, mul_div_mul_left _ _ (hσx j)]
      rw [e]
      refine ⟨mul_mem ih1 hb, fun h => ih2 ?_⟩
      have : (x / (σ ^ j) x)⁻¹ = ((x / (σ ^ j) x) * (σ ^ j) (x / σ x))⁻¹ * (σ ^ j) (x / σ x) := by
        have hb0 : (σ ^ j) (x / σ x) ≠ 0 := by
          intro h0; rw [h0] at hb'; simp at hb'
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
      rw [this]
      exact mul_mem h hb
  have := (key k hk).2
  rw [hkx, div_self hx, inv_one] at this
  exact this w.one_mem

theorem valuation_apply_eq_of_preserves {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hP : ∀ b, σ b ∈ w ↔ b ∈ w) (x : HE.Cl K) :
    w.valuation (σ x) = w.valuation x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hσx : σ x ≠ 0 := by simpa using hx
  have h1 := apply_div_self_mem_of_preserves hP hx
  have h2 := apply_div_self_mem_of_preserves (inv_apply_mem_iff_of_apply_mem_iff hP) hσx
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h2
  have h3 : (σ x / x)⁻¹ ∈ w := by rwa [inv_div]
  have := valuation_eq_one_of_unit h1 h3 (div_ne_zero hσx hx)
  rw [map_div₀] at this
  have hv : w.valuation x ≠ 0 := by simpa using hx
  exact (div_eq_one_iff_eq hv).1 this

theorem inertAt_mul₃ {σ τ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : HE.InertAt σ w)
    (hτ : HE.InertAt τ w) : HE.InertAt (σ * τ) w := by
  refine ⟨mul_apply_mem_iff₂ hσ.1 hτ.1, fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  have e : σ (τ a) - a = (σ (τ a) - τ a) + (τ a - a) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (hσ.2 _ ((hτ.1 a).2 ha)) (hτ.2 a ha)

theorem inertAt_inv₂ {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : HE.InertAt σ w) :
    HE.InertAt σ⁻¹ w := by
  refine ⟨inv_apply_mem_iff_of_apply_mem_iff hσ.1, fun a ha => ?_⟩
  have hb : σ⁻¹ a ∈ w := (inv_apply_mem_iff_of_apply_mem_iff hσ.1 a).2 ha
  have := hσ.2 _ hb
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
  rw [Valuation.map_sub_swap]
  exact this

def RelativeInertiaSubgroup (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) : Subgroup (HE.GK K) where
  carrier := {σ | σ ∈ F.fixingSubgroup ∧ HE.InertAt σ w}
  mul_mem' := fun hσ hτ => ⟨mul_mem hσ.1 hτ.1, inertAt_mul₃ hσ.2 hτ.2⟩
  one_mem' := ⟨one_mem _, fun a => by simp, fun a _ => by simp⟩
  inv_mem' := fun hσ => ⟨inv_mem hσ.1, inertAt_inv₂ hσ.2⟩

theorem valuation_mul_sub_mul_lt_one₇ {w : ValuationSubring (HE.Cl K)} {x c y d : HE.Cl K} (hy : y ∈ w) (hc : c ∈ w)
    (hx : w.valuation (x - c) < 1) (hyd : w.valuation (y - d) < 1) : w.valuation (x * y - c * d) < 1 := by
  have e : x * y - c * d = (x - c) * y + c * (y - d) := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hx ((ValuationSubring.valuation_le_one_iff w y).2 hy)
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hyd ((ValuationSubring.valuation_le_one_iff w c).2 hc)

end G
end PadicSections
