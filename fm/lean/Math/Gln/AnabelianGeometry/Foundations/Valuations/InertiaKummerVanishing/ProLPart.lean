import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G

open HE

private def primeToPartFactorialPowTotient (l j : ℕ) : ℕ :=
  (j.factorial / l ^ j.factorial.factorization l) ^ Nat.totient (l ^ j)

private theorem qE_coprime_prime {l : ℕ} (hl : l.Prime) (j : ℕ) : Nat.Coprime (primeToPartFactorialPowTotient l j) l :=
  Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hl (Nat.factorial_ne_zero j)).symm

private theorem qE_modEq_and_dvd_mul {l n j : ℕ} (hl : l.Prime) (hn : n ≠ 0) (hj : n ≤ j) :
    primeToPartFactorialPowTotient l j ≡ primeToPartFactorialPowTotient l n [MOD n] ∧ n ∣ l ^ n.factorization l * primeToPartFactorialPowTotient l j := by
  set a := n.factorization l
  set m := n / l ^ a
  have hnm : l ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n l
  have hcop : Nat.Coprime (l ^ a) m :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hl hn)
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnm; exact hn hnm.symm
  have hmle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨l ^ a, by rw [← hnm, mul_comm]⟩
  have hale : l ^ a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨m, hnm.symm⟩
  have haj : a ≤ j := le_trans (Nat.lt_pow_self hl.one_lt).le (le_trans hale hj)
  have key : ∀ i, n ≤ i → m ∣ primeToPartFactorialPowTotient l i ∧ primeToPartFactorialPowTotient l i ≡ 1 [MOD l ^ a] := by
    intro i hi
    have hc : Nat.Coprime (i.factorial / l ^ i.factorial.factorization l) l :=
      (Nat.coprime_ordCompl hl (Nat.factorial_ne_zero i)).symm
    refine ⟨?_, ?_⟩
    · have h1 : m ∣ i.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hm0) (le_trans hmle hi)
      have h2 : m ∣ (i.factorial / l ^ i.factorial.factorization l) *
          l ^ i.factorial.factorization l := by
        rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]; exact h1
      have h3 : Nat.Coprime m (l ^ i.factorial.factorization l) :=
        (Nat.Coprime.pow_left (i.factorial.factorization l) (Nat.coprime_ordCompl hl hn)).symm
      exact dvd_pow (Nat.Coprime.dvd_of_dvd_mul_right h3 h2)
        (Nat.totient_pos.2 (pow_pos hl.pos _)).ne'
    · have hai : a ≤ i := le_trans (Nat.lt_pow_self hl.one_lt).le (le_trans hale hi)
      exact Nat.ModEq.of_dvd (pow_dvd_pow l hai) (Nat.ModEq.pow_totient (hc.pow_right _))
  obtain ⟨hmj, h1j⟩ := key j hj
  obtain ⟨hmn, h1n⟩ := key n le_rfl
  refine ⟨?_, ?_⟩
  · have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1j.trans h1n.symm,
      (Nat.modEq_zero_iff_dvd.2 hmj).trans (Nat.modEq_zero_iff_dvd.2 hmn).symm⟩
    rwa [hnm] at h
  · have h := mul_dvd_mul_left (l ^ a) hmj
    rwa [hnm] at h

private theorem pow_modEq_mem {G : Type} [Group G] (H : Subgroup G) (y : G) {n a b : ℕ}
    (hy : y ^ n ∈ H) (h : a ≡ b [MOD n]) : (y ^ b)⁻¹ * y ^ a ∈ H := by
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.1 h)
  have : (y ^ b)⁻¹ * y ^ a = (y ^ n) ^ (-c) := by
    rw [← zpow_natCast y a, ← zpow_natCast y b, ← zpow_natCast y n, ← zpow_neg, ← zpow_add,
      ← zpow_mul]
    congr 1
    linear_combination (-1 : ℤ) * hc
  rw [this]; exact H.zpow_mem hy _

theorem proLPartModOpenSubgroup_holds : PadicSections.G.ProLPartModOpenSubgroup := by
  intro K _ l hl y N hN
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have hpow : ∀ N' : Subgroup (GK K), IsOpen (N' : Set (GK K)) → ∃ n, 0 < n ∧ y ^ n ∈ N' := by
    intro N' hN'
    have := Subgroup.quotient_finite_of_isOpen N' hN'
    obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero_of_finite (H := N')) y
    exact ⟨n, hn, h⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ (X := GK K) (f := Filter.map (fun j => y ^ primeToPartFactorialPowTotient l j) Filter.atTop)
    (Filter.le_principal_iff.2 Filter.univ_mem)
  have memF : ∀ F : Set (GK K), IsClosed F → ∀ J : ℕ, (∀ j, J ≤ j → y ^ primeToPartFactorialPowTotient l j ∈ F) → z ∈ F := by
    intro F hF J hJ
    have hev : F ∈ Filter.map (fun j => y ^ primeToPartFactorialPowTotient l j) Filter.atTop :=
      Filter.mem_map.2 (Filter.eventually_atTop.2 ⟨J, hJ⟩)
    have := hz.mem_closure_of_mem _ hev
    rwa [hF.closure_eq] at this
  obtain ⟨n, hn, hyn⟩ := hpow N hN
  refine ⟨z, ?_, ?_, primeToPartFactorialPowTotient l n, qE_coprime_prime hl n, ?_⟩
  · exact memF _ isClosed_closure 0 fun j _ => subset_closure (Subgroup.npow_mem_zpowers y _)
  · intro N' hN'
    obtain ⟨n', hn', hyn'⟩ := hpow N' hN'
    refine ⟨n'.factorization l, ?_⟩
    have hcl : IsClosed {g : GK K | g ^ (l ^ n'.factorization l) ∈ N'} :=
      (N'.isClosed_of_isOpen hN').preimage (continuous_pow _)
    refine memF _ hcl n' fun j hj => ?_
    obtain ⟨c, hc⟩ := (qE_modEq_and_dvd_mul hl hn'.ne' hj).2
    show (y ^ primeToPartFactorialPowTotient l j) ^ (l ^ n'.factorization l) ∈ N'
    rw [← pow_mul, mul_comm, hc, pow_mul]
    exact N'.pow_mem hyn' _
  · have hcl : IsClosed {g : GK K | (y ^ primeToPartFactorialPowTotient l n)⁻¹ * g ∈ N} :=
      (N.isClosed_of_isOpen hN).preimage (continuous_const.mul continuous_id)
    exact memF _ hcl n fun j hj => pow_modEq_mem N y hyn (qE_modEq_and_dvd_mul hl hn.ne' hj).1

end G
end PadicSections
