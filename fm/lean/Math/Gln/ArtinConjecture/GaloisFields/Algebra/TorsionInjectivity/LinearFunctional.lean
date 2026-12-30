import Gln.ArtinConjecture.GaloisFields.Algebra.TorsionInjectivity.CircleCharacter

set_option autoImplicit false
open Polynomial

namespace ArtinGaloisProofs.TorsionRegularSequence

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommRing Q] [Algebra (Polynomial ℤ_[p]) Q]

theorem exists_mu (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) Q))
    (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q))
    (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r) (k : ℕ) :
    ∃ μ : Q →+ ZMod (p ^ (k + 1)),
      (∀ a : Polynomial ℤ_[p], μ (algebraMap _ Q a) = PadicInt.toZModPow (k + 1) (a.coeff k)) ∧
      (∀ q₁ q₂ : Q, μ ((p : Q) ^ (k + 1) * q₁ +
        algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * q₂) = 0) ∧
      (∀ (c : ℤ_[p]) (q : Q), μ (algebraMap (Polynomial ℤ_[p]) Q (C c) * q) =
        PadicInt.toZModPow (k + 1) c * μ q) := by
  obtain ⟨ν, hνa, hνK⟩ := exists_nu hinj H2 H3 k
  have htor : ∀ q : Q, (p ^ (k + 1)) • ν q = 0 := by
    intro q
    have : (p ^ (k + 1)) • q = (p : Q) ^ (k + 1) * q +
        algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * 0 := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [← map_nsmul, this, hνK]
  choose μf hμf using fun q => tors (p ^ (k + 1)) (ν q) (htor q)
  have hinjT := ZMod.toAddCircle_injective (p ^ (k + 1))
  let μ : Q →+ ZMod (p ^ (k + 1)) := AddMonoidHom.mk' μf (by
    intro x y; apply hinjT; rw [map_add, hμf, hμf, hμf, map_add])
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro a; apply hinjT
    show ZMod.toAddCircle (μf _) = _
    rw [hμf, hνa]
  · intro q₁ q₂; apply hinjT
    show ZMod.toAddCircle (μf _) = _
    rw [hμf, hνK, map_zero]
  · intro c q
    apply hinjT
    show ZMod.toAddCircle (μf _) = ZMod.toAddCircle (_ * μf q)
    obtain ⟨d, hd⟩ := decomp k c
    have hc : PadicInt.toZModPow (k + 1) c =
        (((PadicInt.toZModPow (k + 1) c).val : ℕ) : ZMod (p ^ (k + 1))) :=
      (ZMod.natCast_zmod_val _).symm
    rw [hμf, hc, ← nsmul_eq_mul, map_nsmul, hμf]
    have e : algebraMap (Polynomial ℤ_[p]) Q (C c) * q =
        ((p : Q) ^ (k + 1) * (algebraMap (Polynomial ℤ_[p]) Q (C d) * q) +
          algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * 0) +
          ((PadicInt.toZModPow (k + 1) c).val) • q := by
      conv_lhs => rw [hd]
      rw [nsmul_eq_mul]
      simp only [map_add, map_mul, map_pow, map_natCast]
      ring
    rw [e, map_add, hνK, zero_add, map_nsmul]

end
end ArtinGaloisProofs.TorsionRegularSequence
