import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FiniteLevelUniqueness

noncomputable section

namespace PadicSections
namespace G

theorem exists_frobenius_exponent_zmod (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (g : HE.GK E)
    (n : ℕ+) : ∃ k : ZMod n, ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ k.val) := by
  haveI : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  letI : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra _ p
  have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
  let φ : GaloisField p n →ₐ[ZMod p] HE.Cl E := IsAlgClosed.lift
  have hR := frobeniusFixedRootSet_subset_range p E n hn0 φ
  let ρ : GaloisField p n →+* HE.Cl E := (g : HE.Cl E →+* HE.Cl E).comp φ.toRingHom
  have hρ : ∀ y, ρ y ∈ φ.range := by
    intro y
    obtain ⟨z, hz⟩ := hR (show ρ y ∈ frobeniusFixedRootSet p E n by
      show g (φ y) ^ (p ^ (n : ℕ)) = g (φ y)
      rw [← map_pow, ← map_pow, galoisField_pow_prime_pow_eq_self p n hn0])
    exact ⟨z, hz⟩
  let e := AlgEquiv.ofInjective φ φ.toRingHom.injective
  let ψr : GaloisField p n →+* GaloisField p n :=
    e.symm.toRingEquiv.toRingHom.comp (ρ.codRestrict φ.range hρ)
  let ψ : GaloisField p n →ₐ[ZMod p] GaloisField p n :=
    { ψr with
      commutes' := fun r => by
        have := RingHom.ext_zmod (ψr.comp (algebraMap (ZMod p) (GaloisField p n)))
          (algebraMap (ZMod p) (GaloisField p n))
        exact congrArg (fun f => f r) this }
  have hψ : ∀ y, φ (ψ y) = g (φ y) := by
    intro y
    show φ (e.symm ⟨ρ y, hρ y⟩) = ρ y
    have h2 := AlgEquiv.ofInjective_apply φ φ.toRingHom.injective (e.symm ⟨ρ y, hρ y⟩)
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) (GaloisField p n)).2 ψ
  have hr := GaloisField.finrank p hn0
  have hkn : k.1 < (n : ℕ) := lt_of_lt_of_eq k.2 hr
  refine ⟨(k.1 : ZMod n), fun c hc => ?_⟩
  obtain ⟨y, rfl⟩ := hR hc
  rw [ZMod.val_natCast_of_lt hkn, ← hψ y, ← hk]
  rw [← map_pow]
  congr 1
  show ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)) ^ k.1) y = y ^ (p ^ k.1)
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]

end G
end PadicSections

end
