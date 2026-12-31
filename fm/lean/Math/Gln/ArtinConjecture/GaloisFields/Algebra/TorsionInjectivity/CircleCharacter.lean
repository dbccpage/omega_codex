import Gln.ArtinConjecture.GaloisFields.Algebra.TorsionInjectivity.RegularSequence

set_option autoImplicit false
open Polynomial

namespace ArtinGaloisProofs.TorsionRegularSequence

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommRing Q] [Algebra (Polynomial ℤ_[p]) Q]

theorem decomp (k : ℕ) (c : ℤ_[p]) :
    ∃ d : ℤ_[p], c = d * (p : ℤ_[p]) ^ (k + 1) + ((PadicInt.toZModPow (k + 1) c).val : ℤ_[p]) := by
  have hmem : c - (((PadicInt.toZModPow (k + 1) c).val : ℕ) : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow (k + 1) : ℤ_[p] →+* ZMod (p ^ (k + 1))) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨d, hd⟩ := hmem
  exact ⟨d, by rw [hd]; ring⟩

theorem exists_nu (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) Q))
    (H2 : ∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q))
    (H3 : ∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r) (k : ℕ) :
    ∃ ν : Q →+ UnitAddCircle,
      (∀ a : Polynomial ℤ_[p], ν (algebraMap _ Q a) =
        ZMod.toAddCircle (PadicInt.toZModPow (k + 1) (a.coeff k))) ∧
      (∀ q₁ q₂ : Q, ν ((p : Q) ^ (k + 1) * q₁ +
        algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * q₂) = 0) := by
  classical
  let Km : Q × Q →+ Q := AddMonoidHom.mk'
    (fun x => (p : Q) ^ (k + 1) * x.1 + algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * x.2)
    (by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring)
  let K : AddSubgroup Q := Km.range
  let F : Polynomial ℤ_[p] →+ Q ⧸ K :=
    (QuotientAddGroup.mk' K).comp (algebraMap (Polynomial ℤ_[p]) Q).toAddMonoidHom
  let f : Polynomial ℤ_[p] →+ UnitAddCircle := ZMod.toAddCircle.comp
    ((PadicInt.toZModPow (k + 1) : ℤ_[p] →+* ZMod (p ^ (k + 1))).toAddMonoidHom.comp
      (Polynomial.lcoeff ℤ_[p] k).toAddMonoidHom)
  have hle : F.ker ≤ f.ker := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    have hK : algebraMap (Polynomial ℤ_[p]) Q a ∈ K := (QuotientAddGroup.eq_zero_iff _).mp ha
    obtain ⟨⟨q₁, q₂⟩, hq⟩ := AddMonoidHom.mem_range.mp hK
    obtain ⟨r₁, r₂, hr⟩ := exists_poly_decomp_of_mem_pow hinj H2 H3 (k + 1) a q₁ q₂ hq.symm
    have hc : a.coeff k = (p : ℤ_[p]) ^ (k + 1) * r₁.coeff k := by
      rw [hr, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero,
        ← Polynomial.C_eq_natCast, ← C_pow, coeff_C_mul]
    show ZMod.toAddCircle (PadicInt.toZModPow (k + 1) (a.coeff k)) = 0
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, map_zero]
  let g : Polynomial ℤ_[p] ⧸ F.ker →+ UnitAddCircle := QuotientAddGroup.lift F.ker f hle
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible UnitAddCircle) (QuotientAddGroup.kerLift F)
    (QuotientAddGroup.kerLift_injective F) g
  refine ⟨h.comp (QuotientAddGroup.mk' K), ?_, ?_⟩
  · intro a
    have := DFunLike.congr_fun hh (QuotientAddGroup.mk a)
    exact this
  · intro q₁ q₂
    have hK : ((p : Q) ^ (k + 1) * q₁ + algebraMap (Polynomial ℤ_[p]) Q X ^ (k + 1) * q₂) ∈ K :=
      ⟨(q₁, q₂), rfl⟩
    show h (QuotientAddGroup.mk' K _) = 0
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff _).mpr hK, map_zero]

end
end ArtinGaloisProofs.TorsionRegularSequence
