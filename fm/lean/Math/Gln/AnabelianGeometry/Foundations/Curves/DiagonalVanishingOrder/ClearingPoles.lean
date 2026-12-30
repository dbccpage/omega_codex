import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.DifferenceNonzero

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem exists_pow_mul_mem_valuationRing (hD0a : Mv.D0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hJ : Jac) {C : Cv K Ω} (hC : C.IsCurveModelWithThetaCharacteristic) (hNH : IsNonHyperellipticGenusGeThree C) (S : Sf T C C)
    (hΔ : S.Δ₁ = S.Δ₂) (hπ : S.π₂ = -S.π₁) (hS : S.IsAdmissible₂ k p) (hO : SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂)
    (hF : Find C T S.π₁ S.π₂) (x : S.X) (x₀ : T.M) (hx₀ : x₀ ∈ T.TorsionPreimageSubgroup S.m) (s : Sp Ω)
    (hD : S.Dvx (k0 K k Ω) x s x₀) (ε ψ : Ω) (hε : ε ∈ S.E (k0 K k Ω) x) (hψ : ψ ∈ S.E (k0 K k Ω) x)
    (hε0 : ε ≠ 0) (hψ0 : ψ ≠ 0) (hεs : s.SpecializesTo₂ ε 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ε ^ n * ψ ∈ s.w := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  have hG2 := hS.2.2.2.2.2.1
  set δ := S.δ S.Δ₁.t₀
  have hδ0 : δ ≠ 0 := coordinate_difference_ne_zero hp hU S hS
  have hδs : s.SpecializesTo₂ δ 0 := diagonal_place_to_difference_zero S hS x x₀ s hD
  have hd2 := (hD0a p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀).2
  obtain ⟨j, f, hf0, hfF, hfs⟩ := hd2 s ψ hD hψ hψ0
  obtain ⟨i, g, hg0, hgF, hgs⟩ := hd2 s ε hD hε hε0
  have hgv : C.vl S.P₂ g ≠ 0 := by
    intro h0; apply hg0
    refine eq_of_value_eq_at_generic_point C hcj hun _ S.P₂ hG2.1 hgF (zero_mem _) ?_
    rw [h0]; simpa using (value_algebraMap₂ C S.P₂ 0).symm
  have hi : 1 ≤ i := by
    by_contra hi
    push Not at hi
    have e : ε / δ ^ i = ε * δ ^ (-i).toNat := by
      rw [div_eq_mul_inv, ← zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e] at hgs
    have := to_mul s hεs (ImplicitDifferentiationAtPlace.to_pow s hδs (-i).toNat)
    rw [zero_mul] at this
    exact hgv (to_unique s hgs this)
  refine ⟨j.natAbs, fun n hn => ?_⟩
  have hk : 0 ≤ (n : ℤ) * i + j := by
    have : (j.natAbs : ℤ) ≤ n := by exact_mod_cast hn
    have : -j ≤ (j.natAbs : ℤ) := by omega
    nlinarith
  have e : ε ^ n * ψ = (ε / δ ^ i) ^ n * (ψ / δ ^ j) * δ ^ ((n : ℤ) * i + j).toNat := by
    rw [← zpow_natCast δ, Int.toNat_of_nonneg hk, zpow_add₀ hδ0, div_pow, ← zpow_natCast (δ ^ i),
      ← zpow_mul]
    field_simp
    ring_nf
  rw [e]
  exact mul_mem (mul_mem (pow_mem hgs.1 n) hfs.1) (pow_mem hδs.1 _)

end PadicSections.G
