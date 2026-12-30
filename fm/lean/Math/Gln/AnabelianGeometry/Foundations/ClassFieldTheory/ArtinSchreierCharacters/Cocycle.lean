import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.Roots

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (HE.Cl K) p]

theorem galois_apply_zmod_castHom (g : HE.GK K) (j : ZMod p) :
    g (ZMod.castHom (dvd_refl p) (HE.Cl K) j) = ZMod.castHom (dvd_refl p) (HE.Cl K) j := by
  have e : ZMod.castHom (dvd_refl p) (HE.Cl K) =
      (algebraMap K (HE.Cl K)).comp (ZMod.castHom (dvd_refl p) K) := RingHom.ext_zmod _ _
  rw [e, RingHom.comp_apply]
  exact g.commutes _

theorem artinSchreier_galois_sub_pow_eq (y : HE.Cl K) (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range) (g : HE.GK K) :
    (g y - y) ^ p = g y - y := by
  obtain ⟨e, he⟩ := hy
  have h1 : g (y ^ p - y) = y ^ p - y := by rw [← he]; exact g.commutes e
  rw [map_sub, map_pow] at h1
  rw [sub_pow_char]
  have : (g y) ^ p = y ^ p - y + g y := by rw [← h1]; ring
  rw [this]; ring

def artinSchreierExponent (y : HE.Cl K) (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range) (g : HE.GK K) :
    ZMod p :=
  (exists_castHom_eq_of_pow_char_eq_self (g y - y) (artinSchreier_galois_sub_pow_eq y hy g)).choose

theorem artinSchreierExponent_spec (y : HE.Cl K) (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range)
    (g : HE.GK K) : ZMod.castHom (dvd_refl p) (HE.Cl K) (artinSchreierExponent y hy g) = g y - y :=
  (exists_castHom_eq_of_pow_char_eq_self (g y - y) (artinSchreier_galois_sub_pow_eq y hy g)).choose_spec

theorem artinSchreierExponent_mul (y : HE.Cl K) (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range)
    (g h : HE.GK K) : artinSchreierExponent y hy (g * h) = artinSchreierExponent y hy g + artinSchreierExponent y hy h := by
  apply (ZMod.castHom (dvd_refl p) (HE.Cl K)).injective
  rw [map_add, artinSchreierExponent_spec, artinSchreierExponent_spec, artinSchreierExponent_spec, AlgEquiv.mul_apply]
  have e : h y = y + ZMod.castHom (dvd_refl p) (HE.Cl K) (artinSchreierExponent y hy h) := by
    rw [artinSchreierExponent_spec]; ring
  rw [e, map_add, galois_apply_zmod_castHom]
  ring

theorem artinSchreierExponent_zero (y : HE.Cl K) (hy : y ^ p - y ∈ (algebraMap K (HE.Cl K)).range)
    (g : HE.GK K) : artinSchreierExponent y hy g = 0 ↔ g y = y := by
  rw [← (ZMod.castHom (dvd_refl p) (HE.Cl K)).injective.eq_iff, map_zero, artinSchreierExponent_spec,
    sub_eq_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections
