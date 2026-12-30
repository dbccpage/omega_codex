import Gln.AnabelianGeometry.CoveringTowers.Action.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Function Topology

variable {p : ℕ} [Fact p.Prime]

theorem pow_dvd_sum_of_invariant {S R : Type*} [Fintype S] [CommRing R] (π : Equiv.Perm S) {m n : ℕ}
    (hπ : ∀ s, π^[p ^ m] s = s) {c : S → R} (hc : ∀ s, c (π s) = c s)
    (hfree : ∀ s, π^[p ^ n] s = s → c s = 0) : (p : R) ^ n ∣ ∑ s, c s := by
  classical
  rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers π) S).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  have hconst (s : MulAction.orbit (Subgroup.zpowers π) ω.out) : c s = c ω.out := by
    obtain ⟨_, ⟨σ, hσ⟩, rfl⟩ := s
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hσ
    exact congrFun (iterate_invariant (f := π) (funext hc) j) ω.out
  change _ ∣ ∑ s : MulAction.orbit (Subgroup.zpowers π) ω.out, c s
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 (IsPeriodicPt.minimalPeriod_dvd (hπ ω.out))
  rcases le_total j n with hjn | hjn
  · simp [hfree _ (isPeriodicPt_iff_minimalPeriod_dvd.2 (hj ▸ pow_dvd_pow p hjn))]
  · rw [(MulAction.minimalPeriod_eq_card π ω.out).symm.trans hj, Nat.cast_pow]
    exact (pow_dvd_pow _ hjn).mul_right _

section Coefficients

open Iwasawa

variable {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

theorem pow_dvd_coeff_of_invariant (σ : T →ₜ* T) {N N' : OpenNormalSubgroup T}
    (hle : N'.toSubgroup ≤ N.toSubgroup) (hN : ∀ t, (σ t : T ⧸ N.toSubgroup) = t)
    (hN' : ∀ t ∈ N', σ t ∈ N') {m n : ℕ} (hm : ∀ t, (σ^[p ^ m] t : T ⧸ N'.toSubgroup) = t)
    {c : T ⧸ N.toSubgroup} (hfree : ∀ t, (σ^[p ^ n] t : T ⧸ N'.toSubgroup) = t → ↑t ≠ c)
    {a : Iwasawa p T} (ha : map p σ a = a) : (p : ℤ_[p]) ^ n ∣ (proj p N a).coeff c := by
  classical
  have := Fintype.ofFinite (T ⧸ N'.toSubgroup)
  let π := QuotientGroup.map N'.toSubgroup N'.toSubgroup σ.toMonoidHom hN'
  let q := QuotientGroup.map N'.toSubgroup N.toSubgroup (.id T) hle
  have hσ : Semiconj QuotientGroup.mk σ π := fun _ => rfl
  have hπ : ∀ s, π^[p ^ m] s = s :=
    QuotientGroup.forall_mk.2 fun t => (hσ.iterate_right _ t).symm.trans (hm t)
  have hinj : Injective π := fun s s' =>
    IsPeriodicPt.eq_of_apply_eq_same (hπ s) (hπ s') (NeZero.pos _)
  have hq : ∀ s, q (π s) = q s := QuotientGroup.forall_mk.2 hN
  have hinv : proj p N' (map p σ a) = MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] π (proj p N' a) :=
    (proj_map σ N' a).trans (apply_proj_eq _ _ (fun _ => by simp; rfl) a)
  have hsum : (proj p N a).coeff c = ∑ s, if q s = c then (proj p N' a).coeff s else 0 := by
    rw [← mapDomain_proj hle]
    simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, q]
  rw [hsum]
  refine pow_dvd_sum_of_invariant (.ofBijective π hinj.bijective_of_finite) hπ (fun s => ?_)
    (QuotientGroup.forall_mk.2 fun t ht => ite_eq_right (hfree t ((hσ.iterate_right _ t).trans ht)))
  conv_lhs => rw [Equiv.ofBijective_apply, hq, ← ha, hinv]
  simp [hinj]

end Coefficients

variable {E : ProfiniteGrp.{0}} {W : Subgroup E}

theorem iterate_act (y : Subgroup.normalizer (W : Set E)) (n : ℕ) (v : Layer W) :
    (Layer.act W y)^[n] v = Layer.act W (y ^ n) v := by
  induction n with
  | zero => rw [pow_zero, Layer.act_one]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, Layer.act_act, pow_succ']

theorem exists_stable_subset {s : Set (Layer W)} (hs : s ∈ 𝓝 1) :
    ∃ (N : OpenNormalSubgroup (Layer W)) (M : OpenNormalSubgroup E), (N : Set (Layer W)) ⊆ s ∧
      (∀ y, ∀ v ∈ N, Layer.act W y v ∈ N) ∧
      ∀ y, y.1 ∈ M → ∀ v, (Layer.act W y v : Layer W ⧸ N.toSubgroup) = v := by
  obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype (W : Set E) (1 : W) _).1 ((Layer.mk W).continuous.tendsto 1 hs)
  obtain ⟨M, hM⟩ := Profinite.exists_openNormal_subset ht
  refine ⟨⟨⟨(M.toSubgroup.subgroupOf W).map (Layer.mk W).toMonoidHom,
    (Layer.isOpenQuotientMap_mk W).isOpenMap _ (M.isOpen.preimage continuous_subtype_val)⟩,
    inferInstance⟩, M, ?_, ?_, fun y hy => (Layer.mk_surjective W).forall.2 fun x => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hts (hM hx)
  · rintro y _ ⟨x, hx, rfl⟩
    exact ⟨⟨_, (y.2 x).1 x.2⟩, M.isNormal'.conj_mem _ hx _, rfl⟩
  · refine QuotientGroup.eq.2 ⟨⟨_, (y.2 x).1 x.2⟩⁻¹ * x, ?_, rfl⟩
    refine (QuotientGroup.eq (s := M.toSubgroup) (a := y.1 * x * y.1⁻¹) (b := x)).1 ?_
    simp [(QuotientGroup.eq_one_iff (N := M.toSubgroup) y.1).2 hy]

theorem eq_algebraMap_of_invariant [CompactSpace W] {P : Subgroup E} [IsProP p P]
    {y : Subgroup.normalizer (W : Set E)} (hy : y.1 ∈ P)
    (hfree : ∀ (n : ℕ) v, Layer.act W (y ^ p ^ n) v = v → v = 1) {a : Iwasawa p (Layer W)}
    (ha : push p W W y a = a) : a = algebraMap ℤ_[p] _ (Iwasawa.augmentation p _ a) := by
  classical
  have hpow (M : OpenNormalSubgroup E) : ∃ m, y.1 ^ p ^ m ∈ M :=
    IsProP.exists_pow_mem p (U := M.toSubgroup.subgroupOf P) (M.isOpen.preimage continuous_subtype_val)
      ⟨y, hy⟩
  have hinv (n : ℕ) : Iwasawa.map p (Layer.act W (y ^ n)) a = a := by
    induction n with
    | zero => rw [pow_zero, Layer.act_one, Iwasawa.map_id]; rfl
    | succ n ih => rw [pow_succ', Layer.act_mul, ← Iwasawa.map_map, ih, ← push_eq_act, ha]
  refine Iwasawa.ext fun N₀ => ?_
  obtain ⟨N, M, hN₀, -, hM⟩ := exists_stable_subset (N₀.isOpen.mem_nhds N₀.one_mem)
  obtain ⟨m, hm⟩ := hpow M
  have hdvd {c : Layer W ⧸ N.toSubgroup} (hc : c ≠ 1) (n : ℕ) :
      (p : ℤ_[p]) ^ n ∣ (Iwasawa.proj p N a).coeff c := by
    let s := (fun v => (Layer.act W (y ^ p ^ (m + n)) v)⁻¹ * v) '' (N : Set (Layer W))ᶜ
    have hs : IsClosed s := (N.isOpen.isClosed_compl.isCompact.image (by fun_prop)).isClosed
    obtain ⟨N', M', hN', hstable, hM'⟩ := exists_stable_subset ((N.isOpen.sdiff hs).mem_nhds
      ⟨N.one_mem, fun ⟨v, hv, h⟩ => hv (hfree _ v (inv_mul_eq_one.1 h) ▸ N.one_mem)⟩)
    obtain ⟨m', hm'⟩ := hpow M'
    refine pow_dvd_coeff_of_invariant (m := m') _ (N' := N') (fun v hv => (hN' hv).1) (hM (y ^ p ^ m) hm)
      (hstable _) (fun v => ?_) ?_ (hinv _)
    · rw [iterate_act, pow_right_comm]
      exact hM' _ (pow_mem hm' _) v
    · rintro v hv rfl
      rw [iterate_act, ← pow_mul, ← pow_add] at hv
      exact (hN' (QuotientGroup.eq.1 hv)).2 ⟨v, fun h => hc ((QuotientGroup.eq_one_iff v).2 h), rfl⟩
  have hzero {c : Layer W ⧸ N.toSubgroup} (hc : c ≠ 1) : (Iwasawa.proj p N a).coeff c = 0 := by
    by_contra h
    exact FiniteMultiplicity.not_iff_forall.2 (hdvd hc) (.of_prime_left PadicInt.prime_p h)
  have := Fintype.ofFinite (Layer W ⧸ N.toSubgroup)
  refine Iwasawa.proj_eq_of_le (N := N) hN₀ ?_
  rw [AlgHom.commutes, Iwasawa.augmentation_eq_sum N, Fintype.sum_eq_single 1 fun _ => hzero]
  ext c
  by_cases hc : c = 1 <;> simp [hc, hzero]

end MainClauses.AnabelianReciprocity.Tower.Action
