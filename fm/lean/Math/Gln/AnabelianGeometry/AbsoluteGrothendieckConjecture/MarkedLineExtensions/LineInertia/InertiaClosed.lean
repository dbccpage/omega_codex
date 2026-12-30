import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem ge_grp {G : Type} [Group G] (N : Subgroup G) [N.Normal] {n : ℕ} (hn : ∀ g : G, g ^ n ∈ N)
    {ν₁ ν γ : G} {i i' : ℕ} (hcop : i.Coprime n) (h1 : ν⁻¹ * ν₁ ^ i ∈ N) (h2 : γ⁻¹ * ν₁ ^ i' ∈ N) :
    ∃ m : ℤ, γ⁻¹ * ν ^ m ∈ N := by
  set q := QuotientGroup.mk' N
  have e1 : q ν = q ν₁ ^ i := by rw [← map_pow]; exact QuotientGroup.eq.2 h1
  have e2 : q γ = q ν₁ ^ i' := by rw [← map_pow]; exact QuotientGroup.eq.2 h2
  have e3 : q ν₁ ^ n = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hn ν₁)
  have hb := Nat.gcd_eq_gcd_ab i n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  have e4 : q ν₁ = q ν ^ (Nat.gcdA i n) := by
    calc q ν₁ = q ν₁ ^ ((1 : ℤ)) := (zpow_one _).symm
      _ = q ν₁ ^ ((i : ℤ) * Nat.gcdA i n + (n : ℤ) * Nat.gcdB i n) := by rw [hb]
      _ = q ν ^ (Nat.gcdA i n) := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, e3, one_zpow, mul_one, e1]
  refine ⟨Nat.gcdA i n * i', QuotientGroup.eq.1 ?_⟩
  show q γ = q (ν ^ (Nat.gcdA i n * (i' : ℤ)))
  rw [map_zpow, zpow_mul, ← e4, zpow_natCast, e2]

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

variable (K) in
def placeInertiaSubgroup (O : ValuationSubring Ω) : Subgroup (Ω ≃ₐ[RatFunc K] Ω) where
  carrier := {γ | Ine K O γ}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' := fun {a b} ha hb ↦ ⟨fun z hz ↦ by rw [AlgEquiv.mul_apply, hb.1 z hz, ha.1 z hz],
    fun z ↦ by rw [AlgEquiv.mul_apply, ← ha.2, ← hb.2]⟩
  inv_mem' := fun {a} ha ↦ ⟨fun z hz ↦ by
      have h : a⁻¹ (a z) = z := a.symm_apply_apply z
      rwa [ha.1 z hz] at h,
    fun z ↦ by
      have h := ha.2 (a⁻¹ z)
      rw [show a (a⁻¹ z) = z from a.apply_symm_apply z] at h
      exact h.symm⟩

theorem inertia_of_mem_cy {O : ValuationSubring Ω} {ν γ : Ω ≃ₐ[RatFunc K] Ω} (hν : Ine K O ν) (hγ : γ ∈ ClosedCyclicSubgroup₂ ν) : Ine K O γ := by
  have h : ClosedCyclicSubgroup₂ ν ≤ placeInertiaSubgroup K O :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le (H := placeInertiaSubgroup K O)).2 hν) (isClosed_setOf_inertia O)
  exact h hγ

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
