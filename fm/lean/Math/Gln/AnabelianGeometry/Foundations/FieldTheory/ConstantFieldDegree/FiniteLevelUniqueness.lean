import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FiniteLevel

noncomputable section

namespace PadicSections
namespace G

theorem frobeniusFixedRootSet_subset_range (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP (HE.Cl E) p]
    [Algebra (ZMod p) (HE.Cl E)] (n : ℕ) (hn : n ≠ 0) (φ : GaloisField p n →ₐ[ZMod p] HE.Cl E) :
    frobeniusFixedRootSet p E n ⊆ Set.range φ := by
  have hsub : Set.range φ ⊆ frobeniusFixedRootSet p E n := by
    rintro _ ⟨y, rfl⟩
    show φ y ^ (p ^ n) = φ y
    rw [← map_pow, galoisField_pow_prime_pow_eq_self p n hn]
  obtain ⟨hfin, hle⟩ := frobeniusFixedRootSet_finite_ncard_le p E n hn
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hc : (Set.range φ).ncard = p ^ n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      GaloisField.card p n hn]
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hc]; exact hle) hfin).symm.subset

theorem frobenius_exponent_zmod_unique (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (n : ℕ+)
    (k k' : ZMod n) (h : ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c → c ^ (p ^ k.val) = c ^ (p ^ k'.val)) :
    k = k' := by
  haveI : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  letI : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra _ p
  have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
  let φ : GaloisField p n →ₐ[ZMod p] HE.Cl E := IsAlgClosed.lift
  have key : ∀ y : GaloisField p n, y ^ (p ^ k.val) = y ^ (p ^ k'.val) := by
    intro y
    apply φ.toRingHom.injective
    have := h (φ y) (by rw [← map_pow, galoisField_pow_prime_pow_eq_self p n hn0])
    simpa [map_pow] using this
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p n)
  have hF : F ^ k.val = F ^ k'.val := by
    ext y
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    exact key y
  have hr := GaloisField.finrank p hn0
  have hi := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p)
    (GaloisField p n)).1 (a₁ := ⟨k.val, by rw [hr]; exact ZMod.val_lt _⟩)
    (a₂ := ⟨k'.val, by rw [hr]; exact ZMod.val_lt _⟩) hF
  exact ZMod.val_injective _ (Fin.mk.inj_iff.mp hi)

end G
end PadicSections

end
