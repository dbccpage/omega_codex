import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.TrivialOperators

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
variable {F : Type} [Group F]

theorem end_pow_apply_eq_self_of_apply_eq_zpow {Q : Type} [Group Q] {p l r j e : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p)
    (he : ¬ p ^ (e + 1) ∣ l - 1) (f : Monoid.End Q) (x : Q) (u : ℤ) (hf : f x = x ^ u) (hx : x ^ l ^ r = 1)
    (hj : (f ^ p ^ j) x = x) : (f ^ p ^ e) x = x := by
  have hit : ∀ n : ℕ, (f ^ n) x = x ^ u ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change f ((f ^ n) x) = _
      rw [ih, map_zpow, hf, ← zpow_mul, pow_succ']
  have hiff : ∀ n : ℕ, (f ^ n) x = x ↔ (u : ZMod (orderOf x)) ^ n = 1 := by
    intro n
    rw [hit]
    conv_lhs => rhs; rw [← zpow_one x]
    rw [zpow_eq_zpow_iff_modEq, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
  rw [hiff] at hj ⊢
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).1 (orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hj)
  have ht := congrArg Units.val (ZMod.pow_totient (Units.ofPowEqOne _ _ hj (pow_ne_zero j hp.ne_zero)))
  rw [Units.val_pow_eq_pow_val] at ht
  have hd : orderOf (u : ZMod (orderOf x)) ∣ Nat.totient (orderOf x) := orderOf_dvd_of_pow_eq_one ht
  rw [hi, hk] at hd
  have hd2 : p ^ i ∣ l - 1 := by
    rcases k with _ | k
    · exact hd.trans (by simp)
    · rw [Nat.totient_prime_pow_succ hl] at hd
      exact (Nat.Coprime.pow i k ((Nat.coprime_primes hp hl).2 hne.symm)).dvd_of_dvd_mul_left hd
  rw [← orderOf_dvd_iff_pow_eq_one, hi]
  refine pow_dvd_pow p ?_
  by_contra hn
  exact he ((pow_dvd_pow p (by omega)).trans hd2)

theorem pow_apply_mul_inv_mem_of_cyclic_mod {p l r j e : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) (he : ¬ p ^ (e + 1) ∣ l - 1)
    (φ : MulAut F) (G K R : Subgroup F) (z : F) (hG : G ≤ Subgroup.normalizer (K : Set F))
    (h1 : ∀ s ∈ G, φ s ∈ G) (h2 : ∀ s ∈ K, s ∈ G → φ s ∈ K) (h3 : ∀ s ∈ R, φ s ∈ R) (hR : R ≤ G) (hz : z ∈ G)
    (hc : ∀ s ∈ R, ∃ i : ℤ, s * (z ^ i)⁻¹ ∈ K) (hr : z ^ l ^ r ∈ K) (hq : ∀ s ∈ R, (φ ^ p ^ j) s * s⁻¹ ∈ K) :
    ∀ s ∈ R, (φ ^ p ^ e) s * s⁻¹ ∈ K := by
  haveI : (K.subgroupOf G).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hG
  let φ' : G →* G := (φ.toMonoidHom.comp G.subtype).codRestrict G fun s : G => h1 s s.2
  let f : Monoid.End (G ⧸ K.subgroupOf G) := QuotientGroup.map _ _ φ' fun s hs => h2 s hs s.2
  have hG' : ∀ (n : ℕ), ∀ s ∈ G, (φ ^ n) s ∈ G := by
    intro n
    induction n with
    | zero => exact fun s hs => hs
    | succ n ih => exact fun s hs => by rw [pow_succ']; exact h1 _ (ih s hs)
  have hit : ∀ (n : ℕ) (s : G), (f ^ n) (s : G ⧸ K.subgroupOf G) =
      ((⟨(φ ^ n) s, hG' n s s.2⟩ : G) : G ⧸ K.subgroupOf G) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [pow_succ]
      change (f ^ n) ((φ' s : G) : G ⧸ K.subgroupOf G) = _
      rw [ih]
      congr 2
  have heq : ∀ s t : G, (s : G ⧸ K.subgroupOf G) = t ↔ (s : F) * (t : F)⁻¹ ∈ K := by
    intro s t
    rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    rfl
  have hle : (R.subgroupOf G).map (QuotientGroup.mk' (K.subgroupOf G)) ≤
      Subgroup.zpowers ((⟨z, hz⟩ : G) : G ⧸ K.subgroupOf G) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, hi⟩ := hc s hs
    refine ⟨i, ?_⟩
    change ((⟨z, hz⟩ : G) : G ⧸ K.subgroupOf G) ^ i = (s : G ⧸ K.subgroupOf G)
    rw [← QuotientGroup.mk_zpow, eq_comm, heq]
    exact hi
  obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff _ _).1 hle
  obtain ⟨s0, hs0, e0⟩ : ((⟨z, hz⟩ : G) : G ⧸ K.subgroupOf G) ^ n ∈
      (R.subgroupOf G).map (QuotientGroup.mk' (K.subgroupOf G)) := by rw [hn]; exact Subgroup.mem_zpowers _
  change (s0 : G ⧸ K.subgroupOf G) = _ at e0
  have hx : (s0 : G ⧸ K.subgroupOf G) ^ l ^ r = 1 := by
    rw [e0, ← pow_mul, mul_comm, pow_mul, ← QuotientGroup.mk_pow,
      (QuotientGroup.eq_one_iff (N := K.subgroupOf G) ((⟨z, hz⟩ : G) ^ l ^ r)).2 hr, one_pow]
  rw [← e0] at hn
  obtain ⟨u, hu⟩ : f (s0 : G ⧸ K.subgroupOf G) ∈ Subgroup.zpowers (s0 : G ⧸ K.subgroupOf G) := by
    rw [← hn]; exact ⟨φ' s0, h3 s0 hs0, rfl⟩
  have key := end_pow_apply_eq_self_of_apply_eq_zpow hp hl hne he f _ u hu.symm hx (j := j) (by rw [hit, heq]; exact hq s0 hs0)
  intro s hs
  obtain ⟨i, hi⟩ : ((⟨s, hR hs⟩ : G) : G ⧸ K.subgroupOf G) ∈ Subgroup.zpowers (s0 : G ⧸ K.subgroupOf G) := by
    rw [← hn]; exact ⟨⟨s, hR hs⟩, hs, rfl⟩
  have h5 : (f ^ p ^ e) ((⟨s, hR hs⟩ : G) : G ⧸ K.subgroupOf G) = ((⟨s, hR hs⟩ : G) : G ⧸ K.subgroupOf G) := by
    rw [← hi]
    change (f ^ p ^ e) (_ ^ i) = _ ^ i
    rw [map_zpow, key]
  rw [hit, heq] at h5
  exact h5

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
