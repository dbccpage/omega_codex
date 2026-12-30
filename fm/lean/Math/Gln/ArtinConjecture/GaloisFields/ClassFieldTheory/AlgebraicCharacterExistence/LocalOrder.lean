import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem locOrd : LocOrd := by
  intro K _ ψ v p _ hpv hq0
  have hp : p.Prime := Fact.out
  have hq : Nat.card (𝓞 K ⧸ v.asIdeal) - 1 ≠ 0 := fun h => hq0 (h ▸ dvd_zero p)
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨-, hℓ, -⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  set ℓ := ringChar (𝓞 K ⧸ v.asIdeal) with hℓdef
  have hv : (ℓ : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hne : ℓ ≠ p := fun e => hpv (e ▸ hv)
  have hc := AutomorphicRepresentationsGL.Hecke.loc_cont ψ v
  obtain ⟨n₀, hn₀⟩ := WeilDeligneTheory.F.exists_principalUnits_le_ker (x := WeilDeligneTheory.ptV K v) (ψ.loc v) hc
  set b := n₀.natAbs
  refine ⟨(Nat.card (𝓞 K ⧸ v.asIdeal) - 1) * ℓ ^ b, Nat.mul_pos (by omega) (pow_pos hℓ.pos b),
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hq0).symm
      (Nat.Coprime.pow_left b ((Nat.coprime_primes hℓ hp).2 hne)), fun u hu => ?_⟩
  have h1 := EllipticTateModule.InertiaCyclotomicReciprocity.q_unit (k := K) (v := v) hu
  have h2 := EllipticTateModule.InertiaCyclotomicReciprocity.pow_prime_pow_mem_principalUnits hℓ hv h1 b
  have h3 : (u ^ (Nat.card (𝓞 K ⧸ v.asIdeal) - 1)) ^ ℓ ^ b ∈ WeilDeligneTheory.F.PrincipalUnits₅ (WeilDeligneTheory.ptV K v).v n₀ :=
    ClassFieldsTheory.D.principalUnits_mono (by omega) h2
  have h4 := hn₀ _ h3
  rw [← pow_mul] at h4
  exact (map_pow (ψ.loc v) u _).symm.trans h4

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
