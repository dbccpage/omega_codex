import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.LagrangeResolvent

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω]

theorem exists_character_eigenvector [IsGalois M Ω] (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p))
    (hχ : IsOpen (χ.ker : Set (Ω ≃ₐ[M] Ω))) {ζ : M} (hζ : IsPrimitiveRoot ζ p) :
    ∃ r : Ω, r ≠ 0 ∧ ∀ γ : Ω ≃ₐ[M] Ω, γ r = algebraMap M Ω ζ ^ (Multiplicative.toAdd (χ γ)).val * r := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr, h⟩ := exists_galois_eigenvector χ hχ (fun c => ζ ^ (Multiplicative.toAdd c).val)
    (fun c => pow_ne_zero _ (hζ.ne_zero hp.ne_zero)) (fun c d => by
      rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ.pow_eq_one])
  exact ⟨r, hr, fun γ => by rw [h γ, map_pow]⟩

theorem character_eq_one_of_fixes_eigenvector₂ (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)) {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) {r : Ω}
    (hr0 : r ≠ 0) (hr : ∀ γ : Ω ≃ₐ[M] Ω, γ r = ζ ^ (Multiplicative.toAdd (χ γ)).val * r) {δ : Ω ≃ₐ[M] Ω}
    (hδ : δ r = r) : χ δ = 1 := by
  have h1 : ζ ^ (Multiplicative.toAdd (χ δ)).val = 1 := by
    have h := hr δ
    rw [hδ] at h
    exact (mul_eq_right₀ hr0).1 h.symm
  have h2 := (hζ.pow_eq_one_iff_dvd _).1 h1
  have h3 : (Multiplicative.toAdd (χ δ)).val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
  rw [ZMod.val_eq_zero] at h3
  exact toAdd_eq_zero.1 h3

theorem dvd_ord_of_character_unramified [IsGalois M Ω] (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)) (V : Place k M)
    (ha : ∀ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V.1 → ∀ δ : Ω ≃ₐ[M] Ω,
      (∀ z : Ω, z ∈ O ↔ δ z ∈ O) → χ δ = 1)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) {r : Ω} (hr0 : r ≠ 0)
    (hr : ∀ γ : Ω ≃ₐ[M] Ω, γ r = ζ ^ (Multiplicative.toAdd (χ γ)).val * r)
    {F : M} (hF : algebraMap M Ω F = r ^ p) : (p : ℤ) ∣ ord V F := by
  by_contra hm
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₂ (Ω := Ω) V.1
  by_cases hall : ∀ γ : Ω ≃ₐ[M] Ω, χ γ = 1
  · have hfix : ∀ γ : Ω ≃ₐ[M] Ω, γ r = r := fun γ => by
      rw [hr γ, hall γ]
      simp
    obtain ⟨F0, hF0⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 hfix
    have hFF : F = F0 ^ p := by
      apply (algebraMap M Ω).injective
      rw [hF, map_pow, hF0]
    apply hm
    rw [hFF, ord_pow]
    exact dvd_mul_right _ _
  push Not at hall
  obtain ⟨γ, hγ1⟩ := hall
  set ξ := ζ ^ (Multiplicative.toAdd (χ γ)).val
  have hξ : ξ ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set L := IntermediateField.adjoin M {r}
  have huni : ∀ x : L, algebraMap L Ω x ∈ O ↔ algebraMap L Ω x ∈ O.comap (γ : Ω →+* Ω) := by
    intro x
    rw [ValuationSubring.mem_comap, IntermediateField.algebraMap_apply,
      ← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff]
    change _ ↔ O.valuation (γ (x : Ω)) ≤ 1
    rw [valuation_conj_eq_of_mem_adjoin hO hr0 hF hm γ hξ (hr γ) x.2]
  obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois O (O.comap (γ : Ω →+* Ω)) huni
  set δ' : Ω ≃ₐ[M] Ω := δ.restrictScalars M
  have hδr : δ' r = r := by
    change δ r = r
    exact δ.commutes ⟨r, IntermediateField.mem_adjoin_simple_self _ r⟩
  have hδ1 : χ δ' = 1 := character_eq_one_of_fixes_eigenvector₂ χ hζ hr0 hr hδr
  have h := ha O hO (γ * δ') (by
    intro z
    rw [hδ z, ValuationSubring.mem_comap]
    rfl)
  rw [map_mul, hδ1, mul_one] at h
  exact hγ1 h

end
end AbsoluteGrothendieck.ClassGroupPTorsion
