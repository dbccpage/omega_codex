import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.IdempotentFactor
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ReducedBaseChange
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
noncomputable section
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

theorem ArtinGaloisProofs.CompletedLocalRingReduced.unit_of_prime (p : ℕ) [Fact p.Prime] (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) :
    IsUnit (q : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hqp ?_)
  rw [PadicInt.norm_lt_one_iff_dvd] at h
  have h2 : ((p : ℤ_[p]) ^ 1) ∣ ((q : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h2
  have h3 : p ∣ q := Int.natCast_dvd_natCast.1 h2
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).1 h3).symm

theorem ArtinGalois.ReciprocityTheoremAssembly.completionReducedCharZero_holds : ArtinGalois.ReciprocityTheoremAssembly.CompletionReducedCharZero := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.CompletionReducedCharZero ArtinGalois.ReciprocityTheoremAssembly.Red
  intro hB _ hE1 hE2 p _ O _ _ m R _ _ _ f hf hp 𝔭 _ hp𝔭
  have key : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R) := by
    intro q hq hqp
    have := (ArtinGaloisProofs.CompletedLocalRingReduced.unit_of_prime p q hq hqp).map
      (f.comp ((MvPowerSeries.C : O →+* MvPowerSeries (Fin m) O).comp (algebraMap ℤ_[p] O)))
    simpa using this
  haveI : CharZero R := by
    obtain ⟨q, hq⟩ := CharP.exists R
    rcases CharP.char_is_prime_or_zero R q with hqp | hq0
    · exfalso
      by_cases h : q = p
      · subst h; exact hp (CharP.cast_eq_zero R _)
      · have := key q hqp h
        rw [CharP.cast_eq_zero R q] at this
        exact not_isUnit_zero this
    · subst hq0; exact CharP.charP_to_charZero R
  obtain ⟨n, g, J, hgfin, hginj, hq⟩ := hE1 p O m R f hf 𝔭 hp𝔭
  letI : Algebra (MvPowerSeries (Fin n) O) R := g.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin n) O) R := hgfin
  haveI : IsNoetherianRing R := IsNoetherianRing.of_finite (MvPowerSeries (Fin n) O) R
  haveI : IsDomain (MvPowerSeries (Fin n) O) := Function.Injective.isDomain g hginj
  haveI : CharZero (MvPowerSeries (Fin n) O) :=
    ⟨fun a b h => Nat.cast_injective (R := R) (by simpa using congrArg g h)⟩
  obtain ⟨F, hFm, -⟩ := (hB R 𝔭).2.2.2.2.2 (MvPowerSeries (Fin n) O) (algebraMap _ R)
  haveI : IsDomain (Hat (𝔭.comap (algebraMap (MvPowerSeries (Fin n) O) R))) := (hE2 hB p O n J _ hq).1
  haveI : Module.Flat (MvPowerSeries (Fin n) O) (Hat (𝔭.comap (algebraMap (MvPowerSeries (Fin n) O) R))) :=
    Module.Flat.trans _ (Localization.AtPrime (𝔭.comap (algebraMap (MvPowerSeries (Fin n) O) R))) _
  obtain ⟨e, he, -, G, H', -, -, hH'G, -⟩ := ArtinGaloisProofs.AdicCompletionFacts.core F hFm
  haveI := ArtinGaloisProofs.CompletedLocalRingReduced.isReduced_tensor (MvPowerSeries (Fin n) O)
    (Hat (𝔭.comap (algebraMap (MvPowerSeries (Fin n) O) R))) R hginj
  haveI := ArtinGaloisProofs.CompletedLocalRingReduced.isReduced_quot he
  exact isReduced_of_injective G (Function.LeftInverse.injective (g := H') (RingHom.congr_fun hH'G))
