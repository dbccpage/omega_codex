import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.rankEq

theorem infinite_finitePlaces₃ (F : Type) [Field F] [NumberField F] : Infinite (RamanujanSelberg.Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : RamanujanSelberg.Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

theorem zero_map {f : ℕ} (hf : 0 < f) {t : Multiset ℂ} (ht : (0 : ℂ) ∉ t) : (0 : ℂ) ∉ t.map (· ^ f) := by
  intro h
  obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h
  exact ht ((pow_eq_zero_iff hf.ne').1 h0 ▸ hz)

end ArtinGaloisProofs.rankEq

open ArtinGalois.Pair ArtinGaloisProofs.WeakTransferDataEquality in
theorem ArtinGalois.CharacterRestrictionTraces.rankEq_holds : ArtinGalois.CharacterRestrictionTraces.RankEq := by
  unfold ArtinGalois.CharacterRestrictionTraces.RankEq AllExt
  intro F K _ _ _ _ _ S S' hS hS' hae
  have : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.rankEq.infinite_finitePlaces₃ K
  have h1 := under_ae (K := K) (sph_all hS.2)
  have h2 := sph_all hS'.2
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ((h1.and h2).and hae).exists
  have key : tot S' w = (tot S (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
    refine eq_of_ps (zero_tot hw2) (ArtinGaloisProofs.rankEq.zero_map (deg_pos w) (zero_tot hw1)) fun m hm => ?_
    have e := hw3 m hm
    rw [sumDatum_eq_powerSum_total hS'.1, res, sumDatum_eq_powerSum_total hS.1] at e
    rw [e, ps, ps, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [pow_mul]
  have e := congrArg Multiset.card key
  rw [Multiset.card_map, card_tot hw2, card_tot hw1] at e
  exact e
