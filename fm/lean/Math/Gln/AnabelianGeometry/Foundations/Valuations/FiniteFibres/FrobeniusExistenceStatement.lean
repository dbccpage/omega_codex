import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G

def ExistsFrobeniusAtValuationRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (C : Type) [Field C]
    [Algebra (RatFunc F) C], FiniteDimensional (RatFunc F) C →
  ∀ u : ValuationSubring (HE.Cl C), u ≠ ⊤ → ∃ Fr : HE.GK C, HE.FrobAt Fr u

theorem mul_apply_mem_valuationSubring_iff {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    {a b : HE.GK K} (ha : ∀ x, a x ∈ u ↔ x ∈ u) (hb : ∀ x, b x ∈ u ↔ x ∈ u) :
    ∀ x, (a * b) x ∈ u ↔ x ∈ u := by
  intro x; rw [AlgEquiv.mul_apply, ha, hb]

theorem inv_apply_mem_valuationSubring_iff {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    {a : HE.GK K} (ha : ∀ x, a x ∈ u ↔ x ∈ u) : ∀ x, a⁻¹ x ∈ u ↔ x ∈ u := by
  intro x
  have h := ha (a⁻¹ x)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
  exact h.symm

theorem pow_apply_mem_valuationSubring_iff {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    {a : HE.GK K} (ha : ∀ x, a x ∈ u ↔ x ∈ u) : ∀ n : ℕ, ∀ x, (a ^ n) x ∈ u ↔ x ∈ u := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => rw [pow_succ]; exact mul_apply_mem_valuationSubring_iff ih ha

theorem valuation_apply_lt_one_iff_of_stabilizes₂ {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    {a : HE.GK K} (ha : ∀ x, a x ∈ u ↔ x ∈ u) (x : HE.Cl K) :
    u.valuation (a x) < 1 ↔ u.valuation x < 1 := by
  have hc : u.comap (a : HE.Cl K →+* HE.Cl K) = u := by
    ext y; rw [ValuationSubring.mem_comap]; exact ha y
  have h := comap_valuation_lt_one_iff₁₂ (a : HE.Cl K →+* HE.Cl K) u x
  rw [hc] at h
  exact h.symm

theorem valuation_pow_apply_sub_pow_lt_one {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    {a : HE.GK K} (ha : ∀ x, a x ∈ u ↔ x ∈ u) (N : ℕ)
    (hN : ∀ x ∈ u, u.valuation (a x - x ^ N) < 1) :
    ∀ n : ℕ, ∀ x ∈ u, u.valuation ((a ^ n) x - x ^ (N ^ n)) < 1 := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have e : (a ^ (n + 1)) x - x ^ (N ^ (n + 1)) =
        a ((a ^ n) x - x ^ (N ^ n)) + (a (x ^ (N ^ n)) - (x ^ (N ^ n)) ^ N) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub, pow_succ, pow_mul]; ring
    rw [e]
    exact Valuation.map_add_lt _ ((valuation_apply_lt_one_iff_of_stabilizes₂ ha _).2 (ih x hx))
      (hN _ (u.pow_mem hx _))

end G
end PadicSections

end
