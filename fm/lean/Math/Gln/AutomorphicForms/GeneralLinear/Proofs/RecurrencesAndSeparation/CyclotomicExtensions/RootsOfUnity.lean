import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces

theorem one_of {S : Type*} [CommRing S] [IsDomain S] (Q : Ideal S) {u : S} {m : ℕ} (hu : u ^ m = 1)
    (h : u - 1 ∈ Q) (hm : (m : S) ∉ Q) : u = 1 := by
  have h2 := geom_sum_mul u m
  rw [hu, sub_self, mul_eq_zero, sub_eq_zero] at h2
  rcases h2 with h2 | h2
  · exfalso
    apply hm
    have h3 : ∑ j ∈ Finset.range m, (u ^ j - 1) ∈ Q :=
      sum_mem fun j _ => Q.mem_of_dvd (sub_one_dvd_pow_sub_one u j) h
    rw [Finset.sum_sub_distrib, h2] at h3
    simpa using h3
  · exact h2

theorem root_eq {S : Type*} [CommRing S] [IsDomain S] (Q : Ideal S) {x y : S} {m : ℕ} (hm0 : m ≠ 0) (hx : x ^ m = 1)
    (hy : y ^ m = 1) (h : x - y ∈ Q) (hm : (m : S) ∉ Q) : x = y := by
  have hyy : y * y ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), hy]
  have h1 : x * y ^ (m - 1) = 1 := by
    apply one_of Q (m := m) _ _ hm
    · rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
    · have : x * y ^ (m - 1) - 1 = (x - y) * y ^ (m - 1) := by rw [sub_mul, hyy]
      rw [this]; exact Q.mul_mem_right _ h
  calc x = x * (y * y ^ (m - 1)) := by rw [hyy, mul_one]
    _ = (x * y ^ (m - 1)) * y := by ring
    _ = y := by rw [h1, one_mul]

theorem in_range {k k' : Type*} [Field k] [Finite k] [Field k'] (f : k →+* k') (x : k')
    (hx : x ^ Nat.card k = x) : ∃ a, f a = x := by
  classical
  haveI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hx
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  set P : Polynomial k' := Polynomial.X ^ Fintype.card k - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k' hq
  have hdeg : P.natDegree = Fintype.card k := FiniteField.X_pow_card_sub_X_natDegree_eq k' hq
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, Polynomial.IsRoot, ← map_pow, FiniteField.pow_card]
  have hc : P.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ← hdeg]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  have he := Finset.eq_of_subset_of_card_le hsub hc
  have hxm : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, Polynomial.IsRoot, hx]
  rw [← he] at hxm
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxm
  exact ⟨a, ha⟩

theorem pow_card_sub {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)] (x : R) (hx : x ∉ I) :
    x ^ (Nat.card (R ⧸ I) - 1) - 1 ∈ I := by
  letI := Ideal.Quotient.field I
  haveI := Fintype.ofFinite (R ⧸ I)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])

theorem prime_in {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] : ∀ n : ℕ, n ≠ 0 → (n : R) ∈ P →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : R) ∈ P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 hn
    have h1 : n ≠ 1 := by rintro rfl; exact (Ideal.IsPrime.ne_top ‹_›) (P.eq_top_iff_one.2 (by simpa using hn))
    have hp := Nat.minFac_prime h1
    obtain ⟨c, hc⟩ := Nat.minFac_dvd n
    have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by simpa using hc)
    have hn' : ((n.minFac : R) * (c : R)) ∈ P := by rw [← Nat.cast_mul, ← hc]; exact hn
    rcases Ideal.IsPrime.mem_or_mem ‹_› hn' with h | h
    · exact ⟨_, hp, Nat.minFac_dvd n, h⟩
    · have hlt : c < n := by
        calc c = 1 * c := (one_mul c).symm
          _ < n.minFac * c := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hc0)
          _ = n := hc.symm
      obtain ⟨p, h2, h3, h4⟩ := ih c hlt hc0 h
      exact ⟨p, h2, h3.trans ⟨_, by rw [mul_comm]; exact hc⟩, h4⟩

theorem cop_out {R : Type*} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤) {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (h1 : (p : R) ∈ P) :
    (d : R) ∉ P := by
  intro h2
  have hc : IsCoprime (p : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  obtain ⟨a, b, hab⟩ := hc
  apply hP
  rw [P.eq_top_iff_one]
  have := congrArg (Int.cast : ℤ → R) hab
  push_cast at this
  rw [← this]
  exact P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)

theorem pow_one_of {q f m : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (h : q ^ f = m + 1) (hm : m + 1 ≤ q) : f = 1 := by
  by_contra hne
  have h2 : 2 ≤ f := by omega
  have : q ^ 2 ≤ q ^ f := Nat.pow_le_pow_right (by omega) h2
  nlinarith

end GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces
