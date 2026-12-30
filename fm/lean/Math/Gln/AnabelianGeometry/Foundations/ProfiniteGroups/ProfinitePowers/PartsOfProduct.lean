import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem exists_orderOf_mk_eq_pow_of_isProRElement {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} (hr : r.Prime) {a : G}
    (ha : IsProRElement r a) (N : Subgroup G) [N.Normal] (hN : IsOpenNormalSubgroup N) :
    ∃ i, orderOf (@QuotientGroup.mk G _ N a) = r ^ i := by
  obtain ⟨j, hj⟩ := ha N hN
  have : (QuotientGroup.mk a : G ⧸ N) ^ (r ^ j) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hj
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one this)
  exact ⟨i, hi⟩

theorem primaryPart_mul_of_commute {G : Type} [Group G] [TopologicalSpace G] {r l : ℕ} (hr : r.Prime)
    (hl : l.Prime) (hrl : r ≠ l) {a b : G} (hab : Commute a b) (ha : IsProRElement r a)
    (hb : IsProRElement l b) : IsProfinitePow (a * b) (ProfiniteIntIdempotent.eR hr) a := by
  intro N hN hpos
  haveI := hN.2
  haveI : NeZero N.index := ⟨hpos.ne'⟩
  obtain ⟨h1, h0⟩ := ProfiniteIntIdempotent.profiniteIdempotent_modEq hr ⟨N.index, hpos⟩ _ (ZMod.natCast_zmod_val (n := N.index) _)
  refine ⟨((ProfiniteIntIdempotent.eR hr).1 ⟨N.index, hpos⟩).val, ZMod.natCast_zmod_val (n := N.index) _, ?_⟩
  have hidx : ∀ g : G, (QuotientGroup.mk g : G ⧸ N) ^ N.index = 1 := fun g => by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact N.pow_index_mem g
  obtain ⟨i, hi⟩ := exists_orderOf_mk_eq_pow_of_isProRElement hr ha N hN
  obtain ⟨i', hi'⟩ := exists_orderOf_mk_eq_pow_of_isProRElement hl hb N hN
  have hn0 : N.index ≠ 0 := hpos.ne'
  have hdi : r ^ i ∣ r ^ (N.index.factorization r) := by
    apply pow_dvd_pow
    rw [← hr.pow_dvd_iff_le_factorization hn0, ← hi]
    exact orderOf_dvd_of_pow_eq_one (hidx a)
  have hdi' : l ^ i' ∣ N.index / r ^ (N.index.factorization r) := by
    have hc : Nat.Coprime (l ^ i') (r ^ (N.index.factorization r)) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hr).mpr (Ne.symm hrl))
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.ordProj_mul_ordCompl_eq_self, ← hi']
    exact orderOf_dvd_of_pow_eq_one (hidx b)
  have ea : (QuotientGroup.mk a : G ⧸ N) ^ ((ProfiniteIntIdempotent.eR hr).1 ⟨N.index, hpos⟩).val =
      QuotientGroup.mk a := by
    conv_rhs => rw [← pow_one (QuotientGroup.mk a : G ⧸ N)]
    apply pow_eq_pow_iff_modEq.mpr
    rw [hi]; exact h1.of_dvd hdi
  have eb : (QuotientGroup.mk b : G ⧸ N) ^ ((ProfiniteIntIdempotent.eR hr).1 ⟨N.index, hpos⟩).val = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hi']; exact hdi'.trans (Nat.modEq_zero_iff_dvd.mp h0)
  rw [← QuotientGroup.eq, hab.mul_pow, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
    QuotientGroup.mk_pow, ea, eb, mul_one]

theorem primaryPartsOfCommutingProduct_holds : PrimaryPartsOfCommutingProduct := by
  intro G _ _ _ _ r l hr hl hrl a b hab ha hb
  refine ⟨primaryPart_mul_of_commute hr hl hrl hab ha hb, ?_⟩
  have := primaryPart_mul_of_commute hl hr (Ne.symm hrl) hab.symm hb ha
  rwa [← hab.eq] at this

end G
end PadicSections

end
