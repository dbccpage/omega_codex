import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.Uniqueness
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.PartsOfProduct

noncomputable section

namespace PadicSections
namespace G

theorem pow_conj_eq_pow_pow_of_conj_eq_pow {G : Type} [Group G] {g t : G} {q : ℕ} (h : g * t * g⁻¹ = t ^ q)
    (j : ℕ) : g ^ j * t * (g ^ j)⁻¹ = t ^ (q ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc g ^ (j + 1) * t * (g ^ (j + 1))⁻¹ = g * (g ^ j * t * (g ^ j)⁻¹) * g⁻¹ := by group
      _ = g * t ^ (q ^ j) * g⁻¹ := by rw [ih]
      _ = (g * t * g⁻¹) ^ (q ^ j) := by rw [conj_pow]
      _ = t ^ (q ^ (j + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

theorem pow_modEq_one_primePow_of_dvd {l q : ℕ} (hl : l.Prime) (hq : q ≡ 1 [MOD (if l = 2 then 4 else l)])
    (i k : ℕ) (hk : l ^ i ∣ k) : q ^ k ≡ 1 [MOD l ^ i] := by
  have h1 : l ∣ (if l = 2 then 4 else l) := by
    split_ifs with h
    · subst h; norm_num
    · exact dvd_rfl
  have hL : ((if l = 2 then 4 else l : ℕ) : ℤ) ∣ (q : ℤ) - 1 := by
    have := (Nat.modEq_iff_dvd.mp hq.symm)
    simpa using this
  have hlq : ((l : ℕ) : ℤ) ∣ (q : ℤ) - 1 := (Int.natCast_dvd_natCast.mpr h1).trans hL
  have h2 := dvd_sub_pow_of_dvd_sub hlq i
  have h3 : ((l ^ i : ℕ) : ℤ) ∣ ((q ^ (l ^ i) : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by
    push_cast
    rw [one_pow] at h2
    exact (pow_dvd_pow (l : ℤ) (Nat.le_succ i)).trans h2
  have h4 : 1 ≡ q ^ (l ^ i) [MOD l ^ i] := Nat.modEq_iff_dvd.mpr h3
  obtain ⟨c, rfl⟩ := hk
  rw [pow_mul]
  simpa using h4.symm.pow c

theorem primaryPartCommutesOfConjPow_holds : PrimaryPartCommutesOfConjPow := by
  intro G _ _ _ _ _ r l hr hl hrl ph ta y q hrel hq hta hy
  have : (y * ta)⁻¹ * (ta * y) = 1 := openNormalSubgroupsSeparate_holds G _ (fun N hN => by
    have hpos := ProfiniteIntIdempotent.idxPos N hN.1
    haveI := hN.2
    haveI : NeZero N.index := ⟨hpos.ne'⟩
    obtain ⟨k, hk, hkN⟩ := hy N hN hpos
    obtain ⟨_, h0⟩ := ProfiniteIntIdempotent.profiniteIdempotent_modEq hr ⟨N.index, hpos⟩ k hk
    obtain ⟨i, hi⟩ := exists_orderOf_mk_eq_pow_of_isProRElement hl hta N hN
    have hidx : (QuotientGroup.mk ta : G ⧸ N) ^ N.index = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact N.pow_index_mem ta
    have hdi' : l ^ i ∣ N.index / r ^ (N.index.factorization r) := by
      have hc : Nat.Coprime (l ^ i) (r ^ (N.index.factorization r)) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hr).mpr (Ne.symm hrl))
      apply hc.dvd_of_dvd_mul_left
      rw [Nat.ordProj_mul_ordCompl_eq_self, ← hi]
      exact orderOf_dvd_of_pow_eq_one hidx
    have hlk : l ^ i ∣ k := hdi'.trans (Nat.modEq_zero_iff_dvd.mp h0)
    have hqk := pow_modEq_one_primePow_of_dvd hl hq i k hlk
    have ey : (QuotientGroup.mk y : G ⧸ N) = QuotientGroup.mk ph ^ k := by
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hkN
    have hrelQ : (QuotientGroup.mk ph : G ⧸ N) * QuotientGroup.mk ta * (QuotientGroup.mk ph)⁻¹ =
        (QuotientGroup.mk ta) ^ q := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hrel,
        QuotientGroup.mk_pow]
    have hit := pow_conj_eq_pow_pow_of_conj_eq_pow hrelQ k
    have hta1 : (QuotientGroup.mk ta : G ⧸ N) ^ (q ^ k) = QuotientGroup.mk ta := by
      conv_rhs => rw [← pow_one (QuotientGroup.mk ta : G ⧸ N)]
      apply pow_eq_pow_iff_modEq.mpr; rw [hi]; exact hqk
    have hc : (QuotientGroup.mk (y * ta) : G ⧸ N) = QuotientGroup.mk (ta * y) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ey]
      have := hit.trans hta1
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this
    exact QuotientGroup.eq.mp hc)
  exact inv_mul_eq_one.mp this

end G
end PadicSections

end
