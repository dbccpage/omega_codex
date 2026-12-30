import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Kernel
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Filter Topology

private theorem isUnit_of_tendsto {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] {a : R} (h : Tendsto ((1 - a) ^ ·) atTop (𝓝 0)) : IsUnit a := by
  have h' : Tendsto (1 - (1 - a) ^ ·) atTop (𝓝 1) := by simpa using h.const_sub 1
  refine isUnit_iff_exists_and_exists.2 ⟨?_, ?_⟩
  · exact (isCompact_range (continuous_const_mul a)).isClosed.mem_of_tendsto h'
      (.of_forall fun n => ⟨_, by simpa using mul_neg_geom_sum (1 - a) n⟩)
  · exact (isCompact_range (continuous_mul_const a)).isClosed.mem_of_tendsto h'
      (.of_forall fun n => ⟨_, by simpa using geom_sum_mul_neg (1 - a) n⟩)

private theorem card_dvd_sum {G R : Type*} [Group G] [Fintype G] [CommRing R] (L : Subgroup G)
    {c : G → R} (h : (∀ l ∈ L, ∀ g, c (l * g) = c g) ∨ ∀ l ∈ L, ∀ g, c (g * l) = c g) :
    (Nat.card L : R) ∣ ∑ g, c g := by
  classical
  obtain h | h := h
  · obtain ⟨s, hs, -⟩ := L.exists_isComplement_right 1
    rw [← Function.Bijective.sum_comp hs, Fintype.sum_prod_type_right]
    exact Finset.dvd_sum fun g _ => by simp [h]
  · obtain ⟨s, hs, -⟩ := L.exists_isComplement_left 1
    rw [← Function.Bijective.sum_comp hs, Fintype.sum_prod_type]
    exact Finset.dvd_sum fun g _ => by simp [h]

variable {p : ℕ} [Fact p.Prime]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [IsProP p H]

private theorem exists_fixed {J : Ideal (Iwasawa p H)} (hJ : IsOpen (J : Set (Iwasawa p H)))
    (hne : J ≠ ⊤) : ∃ v ∉ J, ∀ x, (of p x - 1) * v ∈ J := by
  have : Finite (Iwasawa p H ⧸ J) := J.toAddSubgroup.quotient_finite_of_isOpen hJ
  let φ : H →* Equiv.Perm (Iwasawa p H ⧸ J) :=
    (MulAction.toPermHom (Iwasawa p H)ˣ _).comp (of p).toHomUnits
  have hφ (x v) : φ x (J.mkQ v) = J.mkQ v ↔ (of p x - 1) * v ∈ J := by
    rw [sub_one_mul]
    exact Submodule.Quotient.eq J
  have hP : IsPGroup p φ.range := by
    rintro ⟨_, x, rfl⟩
    have : ∀ v, ∀ᶠ n in atTop, φ (x ^ p ^ n) v = v := J.mkQ_surjective.forall.2 fun v => by
      simp only [hφ]
      exact (IsProP.tendsto_pow x).eventually_mem
        ((hJ.preimage ((continuous_of.fun_sub (continuous_const (y := 1))).mul_const v)).mem_nhds (by simp))
    obtain ⟨n, hn⟩ := (eventually_all.2 this).exists
    exact ⟨n, Subtype.ext ((map_pow φ _ _).symm.trans (Equiv.ext hn))⟩
  have hdvd : p ∣ Nat.card (Iwasawa p H ⧸ J) := by
    by_contra h
    have hu : IsUnit (Nat.card (Iwasawa p H ⧸ J) : ℤ_[p]) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))
    refine hne (J.eq_top_of_isUnit_mem ?_ (hu.map (algebraMap _ _)))
    rw [map_natCast, ← nsmul_one]
    exact J.toAddSubgroup.nsmul_index_mem 1
  obtain ⟨v, hv, hv₀⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hdvd (a := J.mkQ 0)
    (by rintro ⟨_, x, rfl⟩; exact (hφ x 0).2 (by simp))
  obtain ⟨v, rfl⟩ := J.mkQ_surjective v
  exact ⟨v, fun h => hv₀ ((Submodule.Quotient.mk_eq_zero J).2 h).symm,
    fun x => (hφ x v).1 (hv ⟨_, x, rfl⟩)⟩

private theorem exists_killed {J : Ideal (Iwasawa p H)} (hJ : IsOpen (J : Set (Iwasawa p H)))
    (hne : J ≠ ⊤) : ∃ v ∉ J, ∀ a, (p : ℤ_[p]) ∣ augmentation p H a → a * v ∈ J := by
  obtain ⟨v, hv, hfix⟩ := exists_fixed hJ hne
  have hI (a) : (a - algebraMap _ _ (augmentation p H a)) * v ∈ J :=
    mem_of_augmentation_eq_zero (S := (J.restrictScalars ℤ_[p]).comap (.mulRight _ v))
      ((J.toAddSubgroup.isClosed_of_isOpen hJ).preimage (continuous_mul_const v)) hfix
      (sub_augmentation_mem a)
  have hp : Tendsto ((p : ℤ_[p]) ^ ·) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (p : ℤ_[p]) ^ n • v ∈ J) (by simpa using hv)
    ((hp.smul_const v).eventually_mem (hJ.mem_nhds (by simp))).exists
  refine ⟨_, hn, fun a ⟨c, hc⟩ => ?_⟩
  convert J.add_mem (J.smul_of_tower_mem ((p : ℤ_[p]) ^ n) (hI a)) (J.smul_of_tower_mem c hn') using 1
  rw [sub_mul, ← Algebra.smul_def, hc, mul_smul_comm]
  module

private theorem exists_pow_le {I J : Ideal (Iwasawa p H)}
    (hI : ∀ a ∈ I, (p : ℤ_[p]) ∣ augmentation p H a) (hJ : IsOpen (J : Set (Iwasawa p H))) :
    ∃ n, I ^ (n + 1) ≤ J := by
  induction hm : J.toAddSubgroup.index using Nat.strong_induction_on generalizing J with | _ m ih
  obtain rfl | hne := eq_or_ne J ⊤
  · exact ⟨0, le_top⟩
  let J' : Ideal (Iwasawa p H) :=
    { carrier := {v | ∀ a, (p : ℤ_[p]) ∣ augmentation p H a → a * v ∈ J}
      zero_mem' := by simp
      add_mem' hv hw a ha := mul_add a _ _ ▸ J.add_mem (hv a ha) (hw a ha)
      smul_mem' b v hv a ha := by
        simpa [mul_assoc] using hv (a * b) (by simpa using ha.mul_right _) }
  obtain ⟨v, hv, hv'⟩ := exists_killed hJ hne
  have hlt : J.toAddSubgroup < J'.toAddSubgroup :=
    SetLike.lt_iff_le_and_exists.2 ⟨fun _ h a _ => J.mul_mem_left a h, v, hv', hv⟩
  have := J.toAddSubgroup.quotient_finite_of_isOpen hJ
  have := J.toAddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := ih _ (hm ▸ AddSubgroup.index_strictAnti hlt) (J := J')
    (AddSubgroup.isOpen_mono hlt.le hJ) rfl
  refine ⟨n + 1, ?_⟩
  rw [Submodule.pow_succ' _ n.succ_ne_zero]
  exact Ideal.mul_le.2 fun a ha b hb => hn hb a (hI a ha)

private theorem eventually_pow_subset_of_dvd {I : Ideal (Iwasawa p H)}
    (hI : ∀ a ∈ I, (p : ℤ_[p]) ∣ augmentation p H a) {U : Set (Iwasawa p H)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ n : ℕ in atTop, ((I ^ n : Ideal (Iwasawa p H)) : Set (Iwasawa p H)) ⊆ U := by
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_zero.mem_iff.1 hU
  obtain ⟨n, hn⟩ := exists_pow_le hI (isOpen_openIdeal i.1 i.2)
  exact eventually_atTop.2 ⟨n + 1, fun m hm a ha => hi (hn (Ideal.pow_le_pow_right hm ha))⟩

theorem tendsto_pow_of_dvd_augmentation {a : Iwasawa p H} (ha : (p : ℤ_[p]) ∣ augmentation p H a) :
    Tendsto (a ^ ·) atTop (𝓝 0) := fun _ hU =>
  (eventually_pow_subset_of_dvd (I := (Ideal.span {(p : ℤ_[p])}).comap (augmentation p H))
    (fun _ => Ideal.mem_span_singleton.1) hU).mono fun n hn =>
      hn (Ideal.pow_mem_pow (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ha)) n)

theorem isUnit_iff_isUnit_augmentation (a : Iwasawa p H) : IsUnit a ↔ IsUnit (augmentation p H a) := by
  refine ⟨fun h => h.map _, fun ⟨u, hu⟩ => (isUnit_smul_iff u⁻¹ a).1 ?_⟩
  exact isUnit_of_tendsto (tendsto_pow_of_dvd_augmentation (by simp [Units.smul_def, ← hu]))

instance isLocalRing_of_isProP : IsLocalRing (Iwasawa p H) :=
  ⟨fun h => by
    simp only [isUnit_iff_isUnit_augmentation]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add, h, map_one])⟩

instance isLocalHom_map_of_isProP {H' : Type} [Group H'] [TopologicalSpace H'] (f : H →ₜ* H') :
    IsLocalHom (map p f) :=
  ⟨fun a h => (isUnit_iff_isUnit_augmentation a).2 (augmentation_map f a ▸ h.map _)⟩

theorem eventually_ideal_pow_subset {J : Ideal (Iwasawa p H)} (hJ : J ≠ ⊤) {U : Set (Iwasawa p H)}
    (hU : U ∈ 𝓝 0) : ∀ᶠ n : ℕ in atTop, ((J ^ n : Ideal (Iwasawa p H)) : Set (Iwasawa p H)) ⊆ U :=
  eventually_pow_subset_of_dvd (fun a ha => (PadicInt.norm_lt_one_iff_dvd _).1 <|
    PadicInt.mem_nonunits.1 fun h =>
      hJ (J.eq_top_of_isUnit_mem ha ((isUnit_iff_isUnit_augmentation a).2 h))) hU

variable [TotallyDisconnectedSpace H]

private theorem exists_dvd_card_map {K : Subgroup H} (hK : (K : Set H).Infinite)
    (N : OpenNormalSubgroup H) (n : ℕ) : ∃ N' : OpenNormalSubgroup H, N'.toSubgroup ≤ N.toSubgroup ∧
      p ^ n ∣ N'.toSubgroup.relIndex (N.toSubgroup ⊓ K) := by
  induction n with
  | zero => exact ⟨N, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM, hn⟩ := ih
    obtain ⟨x, hx, y, hy, hxy, h⟩ := hK.exists_ne_map_eq_of_mapsTo
      (Set.mapsTo_univ (QuotientGroup.mk : H → H ⧸ M.toSubgroup) _) Set.finite_univ
    obtain ⟨M', hM'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (M.isOpen.sdiff (isClosed_singleton (x := x⁻¹ * y)))
      ⟨one_mem _, fun h => hxy (inv_mul_eq_one.1 h.symm)⟩
    have hle : M'.toSubgroup ≤ M.toSubgroup := fun _ h => (hM' h).1
    refine ⟨M', hle.trans hM, ?_⟩
    rw [← inf_eq_left.2 hle, ← Subgroup.relIndex_inf_mul_relIndex, pow_succ']
    refine mul_dvd_mul ?_ hn
    obtain ⟨k, hk⟩ := IsProP.exists_index_eq p (U := M'.toSubgroup) M'.isOpen
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Fact.out).1
      (hk ▸ M'.toSubgroup.relIndex_dvd_index_of_normal (M.toSubgroup ⊓ (N.toSubgroup ⊓ K)))
    refine hl ▸ dvd_pow_self p ?_
    rintro rfl
    rw [QuotientGroup.eq] at h
    exact (hM' (Subgroup.relIndex_eq_one.1 hl ⟨h, hM h, K.mul_mem (K.inv_mem hx) hy⟩)).2 rfl

private theorem eq_zero_of_invariant {K : Subgroup H} (hK : (K : Set H).Infinite) {a : Iwasawa p H}
    (h : (∀ x ∈ K, of p x * a = a) ∨ ∀ x ∈ K, a * of p x = a) : a = 0 := by
  classical
  ext N y
  refine PadicInt.ext_of_toZModPow.1 fun n => Eq.trans ?_ (map_zero _).symm
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨M, hM, hn⟩ := exists_dvd_card_map (p := p) hK N n
  have := Fintype.ofFinite (H ⧸ M.toSubgroup)
  let π := QuotientGroup.map M.toSubgroup N.toSubgroup (.id H) hM
  have hπ {x : H} (hx : x ∈ N.toSubgroup) : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
  have hsum : (proj p N a).coeff y = ∑ z, if π z = y then (proj p M a).coeff z else 0 := by
    rw [← mapDomain_proj hM]
    simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, π]
  rw [← QuotientGroup.ker_mk' M.toSubgroup, Subgroup.relIndex_ker] at hn
  rw [hsum, ← Nat.cast_pow]
  refine (Nat.cast_dvd_cast hn).trans (card_dvd_sum _ (h.imp ?_ ?_)) <;>
  · rintro h _ ⟨x, hx, rfl⟩ z
    conv_lhs => rw [← h x hx.2]
    simp [hπ hx.1]

theorem eq_zero_of_forall_mul_of_eq {K : Subgroup H} (hK : (K : Set H).Infinite) {a : Iwasawa p H}
    (h : ∀ x ∈ K, a * of p x = a) : a = 0 :=
  eq_zero_of_invariant hK (.inr h)

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
