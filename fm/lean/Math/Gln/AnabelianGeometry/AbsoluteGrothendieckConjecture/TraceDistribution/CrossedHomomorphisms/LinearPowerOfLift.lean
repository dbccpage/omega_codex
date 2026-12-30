import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gen
variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

theorem exists_pow_apply_sub_eq_smul (X : Module.End S M) (c : S) (hX : ∀ v, ∃ w, X v - v = c • w) :
    ∀ (i : ℕ) (v : M), ∃ w, (X ^ i) v - v = c • w
  | 0, v => ⟨0, by simp⟩
  | i + 1, v => by
      obtain ⟨w, hw⟩ := exists_pow_apply_sub_eq_smul X c hX i (X v)
      obtain ⟨w', hw'⟩ := hX v
      refine ⟨w + w', ?_⟩
      rw [pow_succ, Module.End.mul_apply, smul_add, ← hw, ← hw']
      abel

theorem pow_apply_sub_eq_sum_range (X : Module.End S M) (v : M) :
    ∀ k : ℕ, (X ^ k) v - v = ∑ i ∈ Finset.range k, (X ^ i) (X v - v)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, ← pow_apply_sub_eq_sum_range X v k, map_sub, ← Module.End.mul_apply,
        ← pow_succ]
      abel

theorem exists_pow_prime_apply_sub_eq_smul_succ (X : Module.End S M) (j : ℕ) (hj : 1 ≤ j)
    (hX : ∀ v, ∃ w, X v - v = (p : S) ^ j • w) :
    ∀ v, ∃ w, (X ^ p) v - v = (p : S) ^ (j + 1) • w := by
  intro v
  obtain ⟨w, hw⟩ := hX v
  have hi : ∀ i, ∃ u, (X ^ i) w - w = (p : S) ^ j • u := fun i => exists_pow_apply_sub_eq_smul X _ hX i w
  choose u hu using hi
  refine ⟨w + (p : S) ^ (j - 1) • ∑ i ∈ Finset.range p, u i, ?_⟩
  rw [pow_apply_sub_eq_sum_range X v p, hw]
  simp only [map_smul]
  rw [← Finset.smul_sum]
  have : ∑ i ∈ Finset.range p, (X ^ i) w =
      (p : S) • w + (p : S) ^ j • ∑ i ∈ Finset.range p, u i := by
    rw [Finset.smul_sum, ← Finset.sum_congr rfl (fun i _ => hu i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul S]
    abel
  rw [this, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 2
  · ring
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

theorem sub_one_pow_apply_mem_filtration (G : ℕ → Submodule S M) (X : Module.End S M) (d : ℕ)
    (hX : ∀ k v, v ∈ G k → X v - v ∈ G (k + d)) :
    ∀ (m k : ℕ) (v : M), v ∈ G k → ((X - 1) ^ m) v ∈ G (k + m * d)
  | 0, k, v, hv => by simpa using hv
  | m + 1, k, v, hv => by
      have h1 := sub_one_pow_apply_mem_filtration G X d hX m k v hv
      rw [pow_succ', Module.End.mul_apply]
      have := hX _ _ h1
      simp only [LinearMap.sub_apply, Module.End.one_apply]
      convert this using 2
      ring

theorem pow_prime_apply_sub_mem_filtration (G : ℕ → Submodule S M) (hG : ∀ k (w : M), (p : S) • w ∈ G k)
    (X : Module.End S M) (d : ℕ) (hX : ∀ k v, v ∈ G k → X v - v ∈ G (k + d)) :
    ∀ k v, v ∈ G k → (X ^ p) v - v ∈ G (k + p * d) := by
  intro k v hv
  have hp := (Fact.out : p.Prime)
  have hexp : X ^ p = ∑ m ∈ Finset.range (p + 1), (X - 1) ^ m * 1 ^ (p - m) * (p.choose m : Module.End S M) := by
    rw [← (Commute.one_right (X - 1)).add_pow p, sub_add_cancel]
  rw [hexp, LinearMap.sum_apply, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Module.End.one_apply,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
  rcases Nat.lt_or_ge (m + 1) p with hlt | hge
  · obtain ⟨t, ht⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) hlt
    rw [ht, mul_nsmul', ← Nat.cast_smul_eq_nsmul S]
    exact hG _ _
  · have hm' : m + 1 = p := by omega
    rw [hm', Nat.choose_self, one_nsmul]
    simpa [hm'] using sub_one_pow_apply_mem_filtration G X d hX p k v hv

theorem pow_prime_pow_apply_sub_mem_filtration (G : ℕ → Submodule S M) (hG : ∀ k (w : M), (p : S) • w ∈ G k)
    (X : Module.End S M) (hX : ∀ k v, v ∈ G k → X v - v ∈ G (k + 1)) :
    ∀ (a k : ℕ) (v : M), v ∈ G k → (X ^ p ^ a) v - v ∈ G (k + p ^ a)
  | 0, k, v, hv => by simpa using hX k v hv
  | a + 1, k, v, hv => by
      have := pow_prime_apply_sub_mem_filtration p G hG (X ^ p ^ a) (p ^ a) (pow_prime_pow_apply_sub_mem_filtration G hG X hX a) k v hv
      rw [pow_succ, pow_mul]
      convert this using 2
      ring

theorem exists_pow_prime_pow_apply_sub_eq_smul (X : Module.End S M) (hX : ∀ v, ∃ w, X v - v = (p : S) ^ 1 • w) :
    ∀ (a : ℕ) (v : M), ∃ w, (X ^ p ^ a) v - v = (p : S) ^ (a + 1) • w
  | 0, v => by simpa using hX v
  | a + 1, v => by
      have := exists_pow_prime_apply_sub_eq_smul_succ p (X ^ p ^ a) (a + 1) (by omega) (exists_pow_prime_pow_apply_sub_eq_smul X hX a) v
      rwa [pow_succ p a, pow_mul]

end Gen

section Ring
variable {R : Type*} [CommRing R]

theorem ringHom_sub_mem_ideal_pow_succ (𝔞 : Ideal R) (s : Set R) (hs : 𝔞 = Ideal.span s) (τ : R →+* R)
    (hall : ∀ r, τ r - r ∈ 𝔞) (hgen : ∀ x ∈ s, τ x - x ∈ 𝔞 ^ 2) :
    ∀ (k : ℕ) (x : R), x ∈ 𝔞 ^ k → τ x - x ∈ 𝔞 ^ (k + 1) := by
  have h1 : ∀ x ∈ 𝔞, τ x - x ∈ 𝔞 ^ 2 := by
    intro x hx
    rw [hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hgen y hy
    | zero => simp
    | add a b _ _ ha hb =>
        have := Ideal.add_mem _ ha hb
        convert this using 1
        rw [map_add]; ring
    | smul r a ha' ha =>
        rw [smul_eq_mul, map_mul]
        have e : τ r * τ a - r * a = τ r * (τ a - a) + (τ r - r) * a := by ring
        rw [e]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) ?_
        rw [pow_two]
        exact Ideal.mul_mem_mul (hall r) (hs ▸ ha')
  intro k
  induction k with
  | zero => intro x _; simpa using hall x
  | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on (C := fun x => τ x - x ∈ 𝔞 ^ (k + 1 + 1)) hx ?_ ?_
      · intro a ha b hb
        have hta : τ a ∈ 𝔞 ^ k := by
          have := Ideal.add_mem _ ha (Ideal.pow_le_pow_right (Nat.le_succ k) (ih a ha))
          simpa using this
        show τ (a * b) - a * b ∈ 𝔞 ^ (k + 1 + 1)
        rw [map_mul]
        have e : τ a * τ b - a * b = τ a * (τ b - b) + (τ a - a) * b := by ring
        rw [e]
        have e2 : k + 1 + 1 = k + 2 := rfl
        refine Ideal.add_mem _ ?_ ?_
        · rw [e2, pow_add]; exact Ideal.mul_mem_mul hta (h1 b hb)
        · rw [pow_succ _ (k + 1)]; exact Ideal.mul_mem_mul (ih a ha) hb
      · intro a b ha hb
        have := Ideal.add_mem _ ha hb
        convert this using 1
        rw [map_add]; ring

theorem add_one_pow_prime_sub_one_mem_sq (𝔞 : Ideal R) (hp : (p : R) ∈ 𝔞) (y : R) (hy : y ∈ 𝔞) :
    (y + 1) ^ p - 1 ∈ 𝔞 ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  rw [(Commute.one_right y).add_pow, hk, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
    Nat.choose_one_right, add_sub_cancel_right]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun m _ => ?_) ?_
  · exact Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hy _))
  · have hp' : ((k + 2 : ℕ) : R) ∈ 𝔞 := by rw [← hk]; exact hp
    rw [pow_two]
    exact Ideal.mul_mem_mul hy hp'

theorem add_one_pow_prime_sub_mem_span_for_frobenius (x : R) : (x + 1) ^ p - 1 - x ^ p ∈ Ideal.span {(p : R)} := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [(Commute.one_right x).add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  have : ∑ m ∈ Finset.range p, x ^ m * ((p.choose m : ℕ) : R) - 1 ∈ Ideal.span {(p : R)} := by
    rw [show Finset.range p = Finset.range (k + 1) by rw [hk], Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun m hm => ?_
    rw [Finset.mem_range] at hm
    obtain ⟨t, ht⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
    rw [ht, Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  convert this using 1
  ring

theorem add_one_pow_prime_pow_sub_mem_span_for_frobenius (x : R) :
    ∀ m : ℕ, (x + 1) ^ p ^ m - 1 - x ^ p ^ m ∈ Ideal.span {(p : R)}
  | 0 => by simp
  | m + 1 => by
      have ih := add_one_pow_prime_pow_sub_mem_span_for_frobenius x m
      set z := (x + 1) ^ p ^ m - 1 with hz
      have h1 := add_one_pow_prime_sub_mem_span_for_frobenius p z
      have h2 : z ^ p - (x ^ p ^ m) ^ p ∈ Ideal.span {(p : R)} := by
        obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow z (x ^ p ^ m) p
        rw [hc]; exact Ideal.mul_mem_right _ _ ih
      have e : (x + 1) ^ p ^ (m + 1) = (z + 1) ^ p := by
        rw [hz, sub_add_cancel, pow_succ, pow_mul]
      rw [e]
      have := Ideal.add_mem _ h1 h2
      convert this using 1
      rw [pow_succ, pow_mul]; ring

end Ring

section Conc
variable {h n : ℕ}

theorem groupRingOf_zero : groupRingOf p (0 : levelQuotientGroup₂ p h n) = 1 := rfl

theorem groupRingOf_add (a b : levelQuotientGroup₂ p h n) : groupRingOf p (a + b) = groupRingOf p a * groupRingOf p b := by
  simp [groupRingOf, AddMonoidAlgebra.single_mul_single]

theorem groupRingOf_nsmul (a : levelQuotientGroup₂ p h n) : ∀ k : ℕ, groupRingOf p (k • a) = groupRingOf p a ^ k
  | 0 => by rw [zero_nsmul, pow_zero]; rfl
  | k + 1 => by rw [succ_nsmul, groupRingOf_add, groupRingOf_nsmul a k, pow_succ]

def augmentationGenerators (h n : ℕ) : Fin h → levelGroupRing p h n := fun i => groupRingOf p (Pi.single i 1) - 1

def primeAugmentationIdeal (h n : ℕ) : Ideal (levelGroupRing p h n) :=
  Ideal.span ({(p : levelGroupRing p h n)} ∪ Set.range (augmentationGenerators p h n))

theorem groupRingOf_sub_one_mem_span (q : levelQuotientGroup₂ p h n) :
    groupRingOf p q - 1 ∈ Ideal.span (Set.range (augmentationGenerators p h n)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set J := Ideal.span (Set.range (augmentationGenerators p h n))
  have hadd : ∀ a b : levelQuotientGroup₂ p h n, groupRingOf p a - 1 ∈ J → groupRingOf p b - 1 ∈ J →
      groupRingOf p (a + b) - 1 ∈ J := by
    intro a b ha hb
    have e : groupRingOf p (a + b) - 1 = groupRingOf p a * (groupRingOf p b - 1) + (groupRingOf p a - 1) := by
      rw [groupRingOf_add]; ring
    rw [e]; exact J.add_mem (J.mul_mem_left _ hb) ha
  have hsm : ∀ (a : levelQuotientGroup₂ p h n) (k : ℕ), groupRingOf p a - 1 ∈ J → groupRingOf p (k • a) - 1 ∈ J := by
    intro a k ha
    rw [groupRingOf_nsmul]
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (groupRingOf p a) 1 k
    rw [one_pow] at hc; rw [hc]; exact J.mul_mem_right _ ha
  have hq : q = ∑ i, (q i).val • (Pi.single i 1 : levelQuotientGroup₂ p h n) := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hq]
  refine Finset.sum_induction _ (fun x => groupRingOf p x - 1 ∈ J) hadd (by simp [groupRingOf_zero])
    fun i _ => hsm _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem span_augmentationGenerators_le : Ideal.span (Set.range (augmentationGenerators p h n)) ≤ primeAugmentationIdeal p h n :=
  Ideal.span_mono Set.subset_union_right

theorem prime_mem_primeAugmentationIdeal : (p : levelGroupRing p h n) ∈ primeAugmentationIdeal p h n :=
  Ideal.subset_span (Set.mem_union_left _ rfl)

theorem groupRingAug_add (x y : levelGroupRing p h n) : groupRingAug p (x + y) = groupRingAug p x + groupRingAug p y := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem groupRingAug_smul (c : ℤ_[p]) (x : levelGroupRing p h n) : groupRingAug p (c • x) = c * groupRingAug p x := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]

theorem groupRingAug_single (q : levelQuotientGroup₂ p h n) (c : ℤ_[p]) : groupRingAug p (AddMonoidAlgebra.single q c) = c := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index rfl

theorem sub_groupRingAug_smul_one_mem_span (x : levelGroupRing p h n) :
    x - groupRingAug p x • (1 : levelGroupRing p h n) ∈ Ideal.span (Set.range (augmentationGenerators p h n)) := by
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
      rw [AddMonoidAlgebra.of_apply, groupRingAug_single, one_smul]
      exact groupRingOf_sub_one_mem_span p _
  | add x y hx hy =>
      have := Ideal.add_mem _ hx hy
      convert this using 1
      rw [groupRingAug_add, add_smul]; abel
  | smul c x hx =>
      have := Submodule.smul_of_tower_mem _ c hx
      convert this using 1
      rw [groupRingAug_smul, smul_sub, mul_smul]

theorem aug_zero_mem (t : levelGroupRing p h n) (ht : groupRingAug p t = 0) : t ∈ primeAugmentationIdeal p h n := by
  have := span_augmentationGenerators_le p (sub_groupRingAug_smul_one_mem_span p t)
  simpa [ht] using this

theorem groupRing_prime_smul_eq_mul (s : levelGroupRing p h n) : (p : ℤ_[p]) • s = (p : levelGroupRing p h n) * s := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

def groupRingTwistRingHom (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) : levelGroupRing p h n →+* levelGroupRing p h n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ_[p] A.toAddMonoidHom

theorem groupRingTwistRingHom_apply (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) :
    groupRingTwistRingHom p A r = groupRingTwist₂ p A r := rfl

theorem groupRingTwist_smul (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (c : ℤ_[p]) (r : levelGroupRing p h n) :
    groupRingTwist₂ p A (c • r) = c • groupRingTwist₂ p A r := by
  simp only [groupRingTwist₂, AddMonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
  rfl

theorem groupRingTwist_apply_groupRingOf (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (q : levelQuotientGroup₂ p h n) :
    groupRingTwist₂ p A (groupRingOf p q) = groupRingOf p (A q) := by
  simp only [groupRingTwist₂, groupRingOf, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rfl

theorem tau_all (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) :
    groupRingTwistRingHom p B r - r ∈ primeAugmentationIdeal p h n := by
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
      rw [AddMonoidAlgebra.of_apply, groupRingTwistRingHom_apply, toAdd_ofAdd]
      have e : groupRingTwist₂ p B (AddMonoidAlgebra.single m 1) - AddMonoidAlgebra.single m 1 =
          (groupRingOf p (B m) - 1) - (groupRingOf p m - 1) := by
        rw [← groupRingTwist_apply_groupRingOf]; simp only [groupRingOf]; ring
      rw [e]
      exact Ideal.sub_mem _ (span_augmentationGenerators_le p (groupRingOf_sub_one_mem_span p _))
        (span_augmentationGenerators_le p (groupRingOf_sub_one_mem_span p _))
  | add x y hx hy =>
      have := Ideal.add_mem _ hx hy
      convert this using 1
      rw [map_add]; abel
  | smul c x hx =>
      have := Submodule.smul_of_tower_mem _ c hx
      convert this using 1
      rw [groupRingTwistRingHom_apply, groupRingTwist_smul, smul_sub, ← groupRingTwistRingHom_apply]

theorem tau_raise (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (hA : ∀ q, ∃ q', A q - q = p • q') :
    ∀ (k : ℕ) (x : levelGroupRing p h n), x ∈ primeAugmentationIdeal p h n ^ k →
      groupRingTwistRingHom p A.symm x - x ∈ primeAugmentationIdeal p h n ^ (k + 1) := by
  refine ringHom_sub_mem_ideal_pow_succ _ _ rfl _ (tau_all p A.symm) ?_
  rintro x (hx | ⟨i, rfl⟩)
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, map_natCast, sub_self]
    exact Submodule.zero_mem _
  · obtain ⟨q', hq'⟩ := hA (A.symm (Pi.single i 1))
    rw [AddEquiv.apply_symm_apply] at hq'
    have hB : A.symm (Pi.single i 1) = Pi.single i 1 + p • (-q') := by
      rw [smul_neg, ← sub_eq_add_neg, ← hq']; abel
    have e : groupRingTwistRingHom p A.symm (augmentationGenerators p h n i) - augmentationGenerators p h n i =
        groupRingOf p (Pi.single i 1) * (((groupRingOf p (-q') - 1) + 1) ^ p - 1) := by
      simp only [augmentationGenerators, map_sub, map_one, groupRingTwistRingHom_apply, groupRingTwist_apply_groupRingOf, hB, groupRingOf_add, groupRingOf_nsmul,
        sub_add_cancel]
      ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (add_one_pow_prime_sub_one_mem_sq p _ (prime_mem_primeAugmentationIdeal p)
      _ (span_augmentationGenerators_le p (groupRingOf_sub_one_mem_span p (-q'))))

theorem augmentationGenerators_pow_mem_span_prime (i : Fin h) : augmentationGenerators p h n i ^ p ^ n ∈ Ideal.span {(p : levelGroupRing p h n)} := by
  have hf := add_one_pow_prime_pow_sub_mem_span_for_frobenius p (augmentationGenerators p h n i) n
  have h1 : (augmentationGenerators p h n i + 1) ^ p ^ n = 1 := by
    rw [augmentationGenerators, sub_add_cancel, ← groupRingOf_nsmul]
    have : (p ^ n • (Pi.single i 1 : levelQuotientGroup₂ p h n)) = 0 := by
      ext j
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_pow]
      have h0 : ((p : ZMod (p ^ n))) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul]
    rw [this, groupRingOf_zero]
  rw [h1, sub_self, zero_sub, neg_mem_iff] at hf
  exact hf

theorem ia_pow_le_span_prime : primeAugmentationIdeal p h n ^ (h * p ^ n + 2) ≤ Ideal.span {(p : levelGroupRing p h n)} := by
  have hS : ∀ S : Finset (Fin h),
      Ideal.span (augmentationGenerators p h n '' (S : Set (Fin h))) ^ (S.card * p ^ n + 1) ≤
        Ideal.span {(p : levelGroupRing p h n)} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
        rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.card_insert_of_notMem hi,
          show (S.card + 1) * p ^ n + 1 = p ^ n + (S.card * p ^ n + 1) by ring]
        refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ih)
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
        exact augmentationGenerators_pow_mem_span_prime p i
  have hU := hS Finset.univ
  rw [Finset.coe_univ, Set.image_univ, Finset.card_univ, Fintype.card_fin] at hU
  rw [primeAugmentationIdeal, Ideal.span_union, show h * p ^ n + 2 = 1 + (h * p ^ n + 1) by ring]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ hU)
  rw [pow_one]

theorem sig_iter (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) :
    ∀ (k : ℕ) (a : levelGroupRing p h n),
      (groupRingTwist₂ p B)^[k] a = AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain ((⇑B)^[k]) a.coeff)
  | 0, a => by
      simp only [Function.iterate_zero]
      rw [Finsupp.mapDomain_id]; rfl
  | k + 1, a => by
      rw [Function.iterate_succ_apply', sig_iter B k, Function.iterate_succ',
        Finsupp.mapDomain_comp]
      rfl

theorem iterate_prime_pow_eq_self_of_congr_id (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (hA : ∀ q, ∃ q', A q - q = p • q') :
    ∀ q, (⇑A)^[p ^ n] q = q := by
  let X : Module.End ℤ (levelQuotientGroup₂ p h n) := A.toAddMonoidHom.toIntLinearMap
  have hX : ∀ v, ∃ w, X v - v = (p : ℤ) ^ 1 • w := by
    intro v; obtain ⟨w, hw⟩ := hA v
    exact ⟨w, by rw [pow_one, natCast_zsmul]; exact hw⟩
  intro q
  obtain ⟨w, hw⟩ := exists_pow_prime_pow_apply_sub_eq_smul p X hX n q
  have h0 : (p : ℤ) ^ (n + 1) • w = 0 := by
    ext j
    simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul]
    have : ((((p : ℤ) ^ (n + 1) : ℤ)) : ZMod (p ^ n)) = 0 := by
      rw [Int.cast_pow, Int.cast_natCast, pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [this, zero_mul]
  rw [h0, sub_eq_zero, Module.End.pow_apply] at hw
  exact hw

theorem sig_symm_pow (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (hA : ∀ q, ∃ q', A q - q = p • q')
    (m : ℕ) (a : levelGroupRing p h n) : (groupRingTwist₂ p A.symm)^[p ^ n * m] a = a := by
  have h1 : ∀ q, (⇑A.symm)^[p ^ n] q = q := by
    intro q
    have hl : Function.LeftInverse (⇑A.symm)^[p ^ n] (⇑A)^[p ^ n] :=
      Function.LeftInverse.iterate (fun x => A.symm_apply_apply x) _
    have := hl q
    rwa [iterate_prime_pow_eq_self_of_congr_id p A hA q] at this
  have h2 : (⇑A.symm)^[p ^ n * m] = id := by
    rw [Function.iterate_mul]
    have : (⇑A.symm)^[p ^ n] = id := funext h1
    rw [this, Function.iterate_id]
  rw [sig_iter, h2, Finsupp.mapDomain_id]

section Lift
variable {r : ℕ}

def semilinearLiftEnd (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (U : Fin r → Fin r → levelGroupRing p h n) :
    Module.End ℤ_[p] (Fin r → levelGroupRing p h n) where
  toFun := semilinearLift p A U
  map_add' v w := by
    funext i
    simp only [semilinearLift, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← groupRingTwistRingHom_apply, map_add]
  map_smul' c v := by
    funext i
    simp only [semilinearLift, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, groupRingTwist_smul,
      RingHom.id_apply]

theorem lift_smulR (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (U : Fin r → Fin r → levelGroupRing p h n)
    (a : levelGroupRing p h n) (v : Fin r → levelGroupRing p h n) :
    semilinearLift p A U (a • v) = groupRingTwist₂ p A.symm a • semilinearLift p A U v := by
  funext i
  simp only [semilinearLift, Pi.smul_apply, smul_eq_mul, ← groupRingTwistRingHom_apply, ← map_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lift_iter_smulR (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (U : Fin r → Fin r → levelGroupRing p h n) :
    ∀ (k : ℕ) (a : levelGroupRing p h n) (v : Fin r → levelGroupRing p h n),
      (semilinearLift p A U)^[k] (a • v) = (groupRingTwist₂ p A.symm)^[k] a • (semilinearLift p A U)^[k] v
  | 0, a, v => rfl
  | k + 1, a, v => by
      rw [Function.iterate_succ_apply, lift_smulR, lift_iter_smulR A U k,
        Function.iterate_succ_apply, Function.iterate_succ_apply]

end Lift

abbrev augmentationPowSupPrime (h n k : ℕ) : Ideal (levelGroupRing p h n) :=
  primeAugmentationIdeal p h n ^ k ⊔ Ideal.span {(p : levelGroupRing p h n)}

theorem sigR_sub_mem_ib_succ (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (hA : ∀ q, ∃ q', A q - q = p • q') (k : ℕ)
    (x : levelGroupRing p h n) (hx : x ∈ augmentationPowSupPrime p h n k) :
    groupRingTwistRingHom p A.symm x - x ∈ augmentationPowSupPrime p h n (k + 1) ∧ groupRingTwistRingHom p A.symm x ∈ augmentationPowSupPrime p h n k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have h1 := tau_raise p A hA k a ha
  have hpc : groupRingTwistRingHom p A.symm (c * p) = groupRingTwistRingHom p A.symm c * p := by rw [map_mul, map_natCast]
  have hpm : ∀ y : levelGroupRing p h n, y * (p : levelGroupRing p h n) ∈ Ideal.span {(p : levelGroupRing p h n)} :=
    fun y => Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  constructor
  · have e : groupRingTwistRingHom p A.symm (a + c * p) - (a + c * p) =
        (groupRingTwistRingHom p A.symm a - a) + (groupRingTwistRingHom p A.symm c - c) * p := by
      rw [map_add, hpc]; ring
    rw [e]
    exact Ideal.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (hpm _))
  · have e : groupRingTwistRingHom p A.symm (a + c * p) = a + (groupRingTwistRingHom p A.symm a - a) +
        groupRingTwistRingHom p A.symm c * p := by
      rw [map_add, hpc]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Submodule.mem_sup_left ha)
      (Submodule.mem_sup_left (Ideal.pow_le_pow_right (Nat.le_succ k) h1)))
      (Submodule.mem_sup_right (hpm _))

theorem mul_mem_ib_succ (k : ℕ) (x y : levelGroupRing p h n) (hx : x ∈ primeAugmentationIdeal p h n) (hy : y ∈ augmentationPowSupPrime p h n k) :
    x * y ∈ augmentationPowSupPrime p h n (k + 1) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [mul_add, ← mul_assoc]
  refine Ideal.add_mem _ (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  rw [pow_succ']
  exact Ideal.mul_mem_mul hx ha

end Conc

theorem linearPowerOfLift_holds : liftPrimePowLinearCongrOne p := by
  intro h r
  refine ⟨h + 2, ?_⟩
  intro n A U hA hU
  set X := semilinearLiftEnd p A U
  have hXL : ∀ (k : ℕ) (v : Fin r → levelGroupRing p h n), (X ^ k) v = (semilinearLift p A U)^[k] v :=
    fun k v => Module.End.pow_apply X k v
  have hU' : ∀ i j, U i j - (if i = j then 1 else 0) ∈ primeAugmentationIdeal p h n := by
    intro i j
    obtain ⟨s, t, hst, ht⟩ := hU i j
    rw [hst, groupRing_prime_smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (prime_mem_primeAugmentationIdeal p)) (aug_zero_mem p t ht)
  let G : ℕ → Submodule ℤ_[p] (Fin r → levelGroupRing p h n) := fun k =>
    Submodule.pi Set.univ fun _ => (augmentationPowSupPrime p h n k).restrictScalars ℤ_[p]
  have hGmem : ∀ k v, v ∈ G k ↔ ∀ i, v i ∈ augmentationPowSupPrime p h n k := by
    intro k v
    rw [Submodule.mem_pi]
    simp only [Set.mem_univ, true_implies, Submodule.restrictScalars_mem]
  have hG : ∀ k (w : Fin r → levelGroupRing p h n), (p : ℤ_[p]) • w ∈ G k := by
    intro k w; rw [hGmem]; intro i
    rw [Pi.smul_apply, groupRing_prime_smul_eq_mul]
    exact Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hX : ∀ k v, v ∈ G k → X v - v ∈ G (k + 1) := by
    intro k v hv
    rw [hGmem] at hv ⊢
    intro i
    have hs : ∑ j, (U i j - if i = j then 1 else 0) * v j = ∑ j, U i j * v j - v i := by
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
    have e : (X v - v) i = groupRingTwistRingHom p A.symm (∑ j, (U i j - if i = j then 1 else 0) * v j) +
        (groupRingTwistRingHom p A.symm (v i) - v i) := by
      rw [hs, map_sub]
      show groupRingTwist₂ p A.symm (∑ j, U i j * v j) - v i = _
      rw [← groupRingTwistRingHom_apply]; ring
    rw [e]
    refine Ideal.add_mem _ ?_ (sigR_sub_mem_ib_succ p A hA k _ (hv i)).1
    have hsum : ∑ j, (U i j - if i = j then 1 else 0) * v j ∈ augmentationPowSupPrime p h n (k + 1) :=
      Ideal.sum_mem _ fun j _ => mul_mem_ib_succ p k _ _ (hU' i j) (hv j)
    exact (sigR_sub_mem_ib_succ p A hA (k + 1) _ hsum).2
  have hN : h * p ^ n + 2 ≤ p ^ (n + h + 1) := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h3 : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
    have h4 : 2 ^ (h + 1) ≤ p ^ (h + 1) := Nat.pow_le_pow_left h2 _
    have h5 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    rw [show n + h + 1 = n + (h + 1) by ring, pow_add]
    have h6 : p ^ n * (h + 2) ≤ p ^ n * p ^ (h + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hmodp : ∀ v, ∃ w, (X ^ p ^ (n + h + 1)) v - v = (p : ℤ_[p]) ^ 1 • w := by
    intro v
    have hv0 : v ∈ G 0 := by rw [hGmem]; intro i; simp [augmentationPowSupPrime]
    have hm := pow_prime_pow_apply_sub_mem_filtration p G hG X hX (n + h + 1) 0 v hv0
    rw [zero_add, hGmem] at hm
    have hi : ∀ i, ∃ c : levelGroupRing p h n, c * p = ((X ^ p ^ (n + h + 1)) v - v) i := by
      intro i
      have : ((X ^ p ^ (n + h + 1)) v - v) i ∈ Ideal.span {(p : levelGroupRing p h n)} :=
        sup_le ((Ideal.pow_le_pow_right hN).trans (ia_pow_le_span_prime p)) le_rfl (hm i)
      exact Ideal.mem_span_singleton'.1 this
    choose c hc using hi
    refine ⟨c, ?_⟩
    funext i
    rw [pow_one, Pi.smul_apply, groupRing_prime_smul_eq_mul, ← hc i, mul_comm]
  have hY := exists_pow_prime_pow_apply_sub_eq_smul p (X ^ p ^ (n + h + 1)) hmodp
  refine ⟨?_, ?_, ?_⟩
  · intro a v
    rw [lift_iter_smulR]
    have : p ^ (n + (h + 2)) = p ^ n * p ^ (h + 2) := pow_add _ _ _
    rw [this, sig_symm_pow p A hA]
  · intro v w
    rw [← hXL, ← hXL, ← hXL, map_add]
  · intro i v
    obtain ⟨w, hw⟩ := hY (i + 1) v
    refine ⟨w, ?_⟩
    rw [← hXL, show p ^ (n + (h + 2) + i) = p ^ (n + h + 1) * p ^ (i + 1) by
      rw [← pow_add]; congr 1; ring, pow_mul]
    exact hw

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
