import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.RootOfUnityValues
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.PowerRelationLemmas

noncomputable section

namespace PadicSections
namespace G

open HE Classical

section X
variable {p : ℕ} {E : Type} [Field E]
variable {N : Subgroup (GaloisClosureAutGroup E (HE.Cl E))} {x : GaloisClosureAutGroup E (HE.Cl E)} {r : ℕ} [Fact r.Prime]

theorem inv_apply_rootOfUnity_eq_pow_appr (s : HE.GK E) {b b' : ℤ_[r]} (hbb : b * b' = 1)
    (hcyc : ∀ (c : ℕ) (ζ : HE.Cl E), ζ ^ (r ^ c) = 1 → s ζ = ζ ^ (PadicInt.appr b c))
    (c : ℕ) (z : HE.Cl E) (hz : z ^ (r ^ c) = 1) : s⁻¹ z = z ^ (PadicInt.appr b' c) := by
  have h1 : s (z ^ (PadicInt.appr b' c)) = z := by
    rw [map_pow, hcyc c z hz, ← pow_mul, ← pow_mod_eq_pow_of_pow_eq_one z hz]
    have hc : ((PadicInt.appr b c * PadicInt.appr b' c : ℕ) : ZMod (r ^ c)) = ((1 : ℕ) : ZMod (r ^ c)) := by
      push_cast
      rw [← toZModPow_eq_natCast_appr, ← toZModPow_eq_natCast_appr, ← map_mul, hbb, map_one]
    rw [ZMod.natCast_eq_natCast_iff'] at hc
    rw [hc, pow_mod_eq_pow_of_pow_eq_one z hz, pow_one]
  conv_lhs => rw [← h1]
  exact s.symm_apply_apply _

theorem twistedConj_rootOfUnityValuedChar_eq {c : ℕ} (hr : 0 < r) (ζ : HE.Cl E) (hz : ζ ^ (r ^ c) = 1) (s : HE.GK E)
    (hs : ∀ h : GaloisClosureAutGroup E (HE.Cl E), h ∈ GeometricSpanWith p N x ↔ s * h * s⁻¹ ∈ GeometricSpanWith p N x)
    {b b' : ℤ_[r]} (hbb : b * b' = 1)
    (hcyc : ∀ (c : ℕ) (ζ : HE.Cl E), ζ ^ (r ^ c) = 1 → s ζ = ζ ^ (PadicInt.appr b c))
    (ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)))
    (hψ : ∀ h : GeometricSpanWith p N x, ψ h = ψ ⟨s * h * s⁻¹, (hs h).mp h.2⟩ ^ (PadicInt.appr b' c)) :
    (fun g => s⁻¹ (RootOfUnityValuedChar N x ζ ψ (s⁻¹⁻¹ * g * s⁻¹))) = RootOfUnityValuedChar N x ζ ψ := by
  have : NeZero (r ^ c) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hr)⟩
  funext g
  simp only [inv_inv]
  by_cases hg : g ∈ GeometricSpanWith p N x
  · have hg' : s * g * s⁻¹ ∈ GeometricSpanWith p N x := (hs g).mp hg
    rw [rootOfUnityValuedChar_mem ζ ψ hg', rootOfUnityValuedChar_mem ζ ψ hg, map_pow,
      inv_apply_rootOfUnity_eq_pow_appr s hbb hcyc c ζ hz, hψ ⟨g, hg⟩, toAdd_pow, pow_val_nsmul_of_pow_eq_one ζ hz,
      ← pow_mul, ← pow_mul, mul_comm]
  · have hg' : s * g * s⁻¹ ∉ GeometricSpanWith p N x := fun h => hg ((hs g).mpr h)
    rw [rootOfUnityValuedChar_not ζ ψ hg', rootOfUnityValuedChar_not ζ ψ hg, map_one]

end X

end G
end PadicSections

end
