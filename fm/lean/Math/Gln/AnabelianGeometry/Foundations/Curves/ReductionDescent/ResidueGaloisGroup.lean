import Mathlib

namespace PadicSections
namespace G

open Pointwise

theorem isGalois_residue_of_card_eq_finrank {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (Γ : Type) [Group Γ] [Finite Γ] [MulSemiringAction Γ B] [SMulCommClass Γ A B]
    [Algebra.IsInvariant A B Γ]
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L]
    (rA : A →+* K) (rB : B →+* L) (hA : Function.Surjective rA) (hB : Function.Surjective rB)
    (hc : ∀ a : A, rB (algebraMap A B a) = algebraMap K L (rA a))
    (hstab : ∀ g : Γ, g • RingHom.ker rB = RingHom.ker rB)
    (hcard : Nat.card Γ = Module.finrank K L) :
    IsGalois K L ∧ ∃ φ : Γ ≃* (L ≃ₐ[K] L), ∀ (g : Γ) (b : B), rB (g • b) = φ g (rB b) := by
  let P := RingHom.ker rA
  let Q := RingHom.ker rB
  have hPp : P.IsPrime := RingHom.ker_isPrime rA
  have hQp : Q.IsPrime := RingHom.ker_isPrime rB
  have hLO : Q.LiesOver P := by
    refine ⟨?_⟩
    ext a
    simp only [P, Q, RingHom.mem_ker, Ideal.mem_comap, Ideal.under]
    rw [hc]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; exact (algebraMap K L).injective (by rw [h, map_zero])
  letI iAK : Algebra (A ⧸ P) K := (RingHom.kerLift rA).toAlgebra
  letI iBL : Algebra (B ⧸ Q) L := (RingHom.kerLift rB).toAlgebra
  letI iAL : Algebra (A ⧸ P) L := ((algebraMap K L).comp (RingHom.kerLift rA)).toAlgebra
  haveI t1 : IsScalarTower (A ⧸ P) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI t2 : IsScalarTower (A ⧸ P) (B ⧸ Q) L := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show algebraMap K L (RingHom.kerLift rA (Ideal.Quotient.mk P a)) =
      RingHom.kerLift rB (algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P a))
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, RingHom.kerLift_mk, RingHom.kerLift_mk, hc]
  haveI f1 : IsFractionRing (A ⧸ P) K := by
    haveI : FaithfulSMul (A ⧸ P) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective rA)
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨a, rfl⟩ := hA z
    exact ⟨Ideal.Quotient.mk P a, 1, by
      rw [map_one, div_one]; exact (RingHom.kerLift_mk rA a).symm⟩
  haveI f2 : IsFractionRing (B ⧸ Q) L := by
    haveI : FaithfulSMul (B ⧸ Q) L :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective rB)
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨b, rfl⟩ := hB z
    exact ⟨Ideal.Quotient.mk Q b, 1, by
      rw [map_one, div_one]; exact (RingHom.kerLift_mk rB b).symm⟩
  haveI hN : Normal K L := Ideal.IsFractionRing.normal Γ P Q K L
  haveI hG : IsGalois K L := isGalois_iff.2 ⟨inferInstance, hN⟩
  refine ⟨hG, ?_⟩
  let ι : Γ →* MulAction.stabilizer Γ Q :=
    MonoidHom.codRestrict (MonoidHom.id Γ) (MulAction.stabilizer Γ Q) (fun g => hstab g)
  let ψ : Γ →* (L ≃ₐ[K] L) := (IsFractionRing.stabilizerHom Γ P Q K L).comp ι
  have hι : Function.Surjective ι := fun s => ⟨s.1, Subtype.ext rfl⟩
  have hsurj : Function.Surjective ψ :=
    (IsFractionRing.stabilizerHom_surjective Γ P Q K L).comp hι
  have hbij : Function.Bijective ψ := by
    refine hsurj.bijective_of_nat_card_le ?_
    rw [IsGalois.card_aut_eq_finrank, hcard]
  refine ⟨MulEquiv.ofBijective ψ hbij, fun g b => ?_⟩
  show rB (g • b) = ψ g (rB b)
  have e1 : rB b = algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q b) := (RingHom.kerLift_mk rB b).symm
  have e2 : rB (g • b) = algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q (g • b)) :=
    (RingHom.kerLift_mk rB _).symm
  rw [e1, e2]
  exact (IsFractionRing.stabilizerHom_apply_apply_mk Γ P Q K L (ι g) b).symm

end G
end PadicSections
