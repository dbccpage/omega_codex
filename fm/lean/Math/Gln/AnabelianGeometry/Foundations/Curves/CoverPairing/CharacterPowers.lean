import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicPartStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.KummerValueFixed

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem pullbackClassDependsOnClass_holds : PullbackClassDependsOnClass := by
  intro p k Ω _ _ _ hp hU C hC h T hT π hπ A x D hK hx
  have hy : x - A ∈ T.Λ := (QuotientAddGroup.eq_iff_sub_mem).mp hx
  have := kc_add_of_mem_lattice (K := k) hp hU hC hT hπ hK hy
  simpa using this

theorem characterRootsArePowers_holds : CharacterRootsArePowers := by
  intro l p hl hp hlp G' Ω _ _ _ hG' ψ E
  obtain ⟨a, ha⟩ := hG'
  have hcop : Nat.Coprime (p ^ E) (l ^ a) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes hp hl).mpr (Ne.symm hlp)
  have htot : 1 ≤ Nat.totient (l ^ a) := Nat.totient_pos.mpr (pow_pos hl.pos a)
  refine ⟨(p ^ E) ^ (Nat.totient (l ^ a) - 1), ?_, ?_⟩
  · intro h
    have h2 := hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow h)
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h2)
  · have hone : ψ ^ (l ^ a) = 1 := by
      ext g
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
      rw [← ha, ← map_pow, pow_card_eq_one, map_one]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel htot]
    have hmod : (p ^ E) ^ Nat.totient (l ^ a) ≡ 1 [MOD l ^ a] := Nat.ModEq.pow_totient hcop
    rw [pow_eq_pow_mod _ hone, hmod, ← pow_eq_pow_mod _ hone, pow_one]

end PadicSections.G.Mv
