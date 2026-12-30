import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields

namespace ArtinSoluble.PoitouTate₃.Unram
variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup M]

theorem exists_pow_mem {U : Subgroup G} (hU : IsOpen (U : Set G)) (g : G) : ∃ n ≠ 0, g ^ n ∈ U := by
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨n, h, -, e⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite g
  exact ⟨n, h.ne', e⟩

structure IsZhat (H I : Subgroup G) (φ : G) : Prop where
  mem : φ ∈ H
  le : I ≤ H
  gen : ∀ N : OpenNormalSubgroup G, ∀ a ∈ H, ∃ k : ℕ, ∃ i ∈ I, (φ ^ k * i)⁻¹ * a ∈ N
  free : ∀ n ≠ 0, ∃ W : OpenNormalSubgroup G, I ≤ W.toSubgroup ∧ n ∣ orderOf (φ : G ⧸ W.toSubgroup)

theorem IsZhat.bd2 {H I : Subgroup G} {φ : G} (h : IsZhat H I φ) {ρ : G → M →+ M} (sρ : IsContinuousCochain1 ρ) (lρ : IsRightInvariantOneCochainOn H I ρ) {m : ℕ}
    (m0 : m ≠ 0) (hm : ∀ x : M, m • x = 0) {c} (z : Z2 ρ H c) (l : IsRightInvariantTwoCochainOn H I c) : IsContinuousCoboundary2 ρ H c := by
  obtain ⟨s, s0, s1⟩ : ∃ s : ℕ → M, s 0 = c 1 1 ∧ ∀ k, s (k + 1) = s k - c (φ ^ k) φ :=
    ⟨fun k => Nat.rec (c 1 1) (fun k x => x - c (φ ^ k) φ) k, rfl, fun _ => rfl⟩
  have pm := H.pow_mem h.mem
  have key (a b : ℕ) : c (φ ^ a) (φ ^ b) = ρ (φ ^ a) (s b) - s (a + b) + s a := by
    induction b with
    | zero => simpa [d2, s0, sub_eq_zero, eq_comm (b := c (φ ^ a) 1)] using z.cyc _ (pm a) 1 H.one_mem 1 H.one_mem
    | succ b ih =>
      have := z.cyc _ (pm a) _ (pm b) φ h.mem
      rw [d2, ih] at this
      rw [← add_assoc, s1, s1, map_sub, pow_succ, pow_add]
      linear_combination (norm := abel) this
  obtain ⟨N, fρ, fc⟩ := (sρ.ev.and z.sm.ev).exists
  obtain ⟨n, n0, hn⟩ := exists_pow_mem (U := N.toSubgroup) N.isOpen φ
  have step (k) : s (k + n) = s k + (s n - s 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [add_right_comm, s1, s1, ih, pow_add, fc.1 _ _ hn]; abel
  have per : Function.Periodic s (n * m) := fun k => by
    have (j : ℕ) : s (k + n * j) = s k + j • (s n - s 0) := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ, ← add_assoc, step, ih, succ_nsmul, add_assoc]
    rw [this, hm, add_zero]
  obtain ⟨W, hI, hW⟩ := h.free _ (mul_ne_zero n0 m0)
  obtain ⟨r, r1, r2, r3⟩ := exists_rep H (N ⊓ W)
  choose! k i hi hk using h.gen (N ⊓ W)
  have e (a) (ha : a ∈ H) : (φ ^ k (r a) * i (r a))⁻¹ * a ∈ (N ⊓ W).toSubgroup :=
    QuotientGroup.eq.1 ((QuotientGroup.eq.2 (hk _ (r2 a))).trans (r3 a ha))
  have eN (a) (ha : a ∈ H) := (QuotientGroup.eq (s := N.toSubgroup)).2 (e a ha).1
  have eW (a) (ha : a ∈ H) : (φ : G ⧸ W.toSubgroup) ^ k (r a) = a :=
    (QuotientGroup.mk_mul_of_mem (φ ^ k (r a)) (hI (hi _ (r2 a)))).symm.trans (QuotientGroup.eq.2 (e a ha).2)
  refine ⟨fun a => s (k (r a)), IsContinuousCochain1.comp ⟨_, r1⟩ fun a => s (k a), fun a ha b hb => ?_⟩
  have : k (r (a * b)) ≡ k (r a) + k (r b) [MOD n * m] :=
    .of_dvd hW (pow_eq_pow_iff_modEq.1 (by rw [pow_add, eW a ha, eW b hb, eW _ (mul_mem ha hb)]; rfl))
  rw [d1, ← per.map_mod_nat (k (r (a * b))), this, per.map_mod_nat, ← fc.eq (eN a ha) (eN b hb), ← fρ.eq (eN a ha),
    (l _ (pm _) _ (mul_mem (pm _) (h.le (hi _ (r2 b)))) _ (hi _ (r2 a))).1, (l _ (pm _) _ (pm _) _ (hi _ (r2 b))).2,
    lρ _ (pm _) _ (hi _ (r2 a)), key]

theorem exists_isZhat (v : QPlace) {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) : ∃ φ, IsZhat (v.D ⊓ U) (v.I ⊓ U) φ := by
  obtain ⟨f, hf⟩ := v.exists_isFrob
  lift f to v.D using hf.mem_D
  have : (v.I.subgroupOf v.D).Normal := ⟨fun n hn g => QPlace.conj_mem_I g.2 hn⟩
  let q := QuotientGroup.mk' (v.I.subgroupOf v.D)
  have ord {A : Type} [Group A] (S : Subgroup A) (x : A) : ∃ e : ℕ, ∀ j : ℕ, x ^ j ∈ S ↔ e ∣ j :=
    ⟨MulAction.period x ((1 : A) : A ⧸ S), fun j => by
      rw [← MulAction.pow_smul_eq_iff_period_dvd, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]⟩
  obtain ⟨e, he⟩ := ord ((U.subgroupOf v.D).map q) (q f)
  obtain ⟨φ, hφ, qφ⟩ := (he e).2 dvd_rfl
  refine ⟨φ, ⟨φ.2, hφ⟩, inf_le_inf_right _ v.I_le_D, fun N a ha => ?_, fun n hn => ?_⟩
  · obtain ⟨N', hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter N.isOpen) ⟨U.one_mem, N.one_mem⟩
    obtain ⟨j, i, hi, h⟩ := hf.generates (U := N'.toSubgroup) N'.isOpen ha.1
    lift i to v.D using v.I_le_D hi
    obtain ⟨h1, h2⟩ := hN ((QuotientGroup.eq (a := f.1 ^ j * i.1)).1 h.symm)
    have hb : f.1 ^ j * i.1 ∈ U := U.inv_mem_iff.1 ((U.mul_mem_cancel_right ha.2).1 h1)
    have qb : q (f ^ j * i) = q f ^ j := QuotientGroup.mk_mul_of_mem (f ^ j) hi
    obtain ⟨k, rfl⟩ := (he j).1 ⟨f ^ j * i, hb, qb⟩
    rw [pow_mul (q f), ← qφ, ← map_pow] at qb
    exact ⟨k, (φ.1 ^ k)⁻¹ * (f.1 ^ (e * k) * i.1), ⟨(QuotientGroup.eq (s := v.I.subgroupOf v.D) (a := φ ^ k) (b := f ^ (e * k) * i)).1 qb.symm, U.mul_mem (U.inv_mem (U.pow_mem hφ k)) hb⟩, by
      rwa [mul_inv_cancel_left]⟩
  · obtain ⟨j, j0, hj⟩ := exists_pow_mem hU f.1
    obtain ⟨W, _, o, hI, h⟩ := Cheb.exists_unram_fixed v (mul_ne_zero j0 hn)
    refine ⟨⟨⟨W, o⟩, ‹_›⟩, inf_le_left.trans hI, ?_⟩
    have k : (φ.1 : GQ ⧸ W) = (f.1 ^ e : GQ) := QuotientGroup.eq.2 (hI ((QuotientGroup.eq (a := φ) (b := f ^ e)).1 qφ))
    refine Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero j0) ((h f hf (e * orderOf (φ.1 : GQ ⧸ W)) ?_).trans
      (mul_dvd_mul_right ((he j).1 ⟨f ^ j, hj, rfl⟩) _))
    rw [← QuotientGroup.eq_one_iff, pow_mul, QuotientGroup.mk_pow, ← k, pow_orderOf_eq_one]

end ArtinSoluble.PoitouTate₃.Unram
