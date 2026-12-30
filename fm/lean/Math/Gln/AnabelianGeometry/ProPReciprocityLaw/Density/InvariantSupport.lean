import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Monsky

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Topology Function
open Tower (IsFree Iwasawa)

variable {p : ℕ} [Fact p.Prime]

namespace Measures

theorem dvd_sum_of_dvd_minimalPeriod {X R : Type*} [Fintype X] [CommRing R] {σ : X → X}
    (hσ : Injective σ) {c : X → R} (hc : ∀ x, c (σ x) = c x) {n : ℕ}
    (h : ∀ x, c x ≠ 0 → n ∣ minimalPeriod σ x) : (n : R) ∣ ∑ x, c x := by
  classical
  lift σ to Equiv.Perm X using hσ.bijective_of_finite
  rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers σ) X).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  have (y : MulAction.orbit (Subgroup.zpowers σ) ω.out) : c y = c ω.out := by
    obtain ⟨_, ⟨τ, hτ⟩, rfl⟩ := y
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 hτ
    exact congrFun (iterate_invariant (funext hc) i) _
  change _ ∣ ∑ y : MulAction.orbit (Subgroup.zpowers σ) ω.out, c y
  simp only [this, Finset.sum_const, Finset.card_univ, ← MulAction.minimalPeriod_eq_card, nsmul_eq_mul]
  by_cases e : c ω.out = 0
  · simp [e]
  · exact (Nat.cast_dvd_cast (h _ e)).mul_right _

open Polynomial in
theorem exists_iterate_eq_add {V : Type*} [AddCommGroup V] [IsAddTorsionFree V] (hp : p ≠ 2)
    (β : Module.End ℤ V) (hβ : ∀ x, ∃ z, p • z = β x - x) (c m : ℕ) :
    ∃ Y : V →+ V, ∀ x, β^[c * p ^ m] x = x + p ^ m • (c • (β x - x) + p • Y (β x - x)) := by
  have prime : p.Prime := Fact.out
  choose D hD using hβ
  obtain ⟨δ, hδ⟩ : ∃ δ : Module.End ℤ V, p * δ = β - 1 :=
    ⟨(AddMonoidHom.mk' D fun x y => nsmul_right_injective prime.ne_zero <| by
      simp only [nsmul_add, hD, map_add, add_sub_add_comm]).toIntLinearMap, LinearMap.ext hD⟩
  let u : ℤ[X] := (p : ℤ[X]) * X
  obtain ⟨q, hq⟩ := sq_dvd_add_pow_sub_sub u 1 c
  obtain ⟨r, hr⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := u) prime (dvd_mul_right _ _)
    (.trans ⟨X ^ 2, by ring⟩ (pow_dvd_pow (m := 3) _ (prime.two_le.lt_of_ne' hp))) (c + u * q) m
  obtain ⟨Y, this⟩ : ∃ Y, (1 + u) ^ (c * p ^ m) = 1 + p ^ m • (c • u + p • (Y * u)) := by
    use X * q + r
    rw [pow_mul, show (1 + u) ^ c = 1 + u * (c + u * q) by linear_combination hq, hr]
    simp only [nsmul_eq_mul, Nat.cast_pow]
    ring
  replace := congrArg (aeval δ) this
  simp only [u, map_pow, map_add, map_one, map_nsmul, map_mul, map_natCast, aeval_X, hδ,
    add_sub_cancel] at this
  exact ⟨(aeval δ Y).toAddMonoidHom, fun x => by rw [← Module.End.pow_apply, this]; rfl⟩

variable {T : Type} [CommGroup T] [TopologicalSpace T]

def iterate (β : T →ₜ* T) (n : ℕ) : T →ₜ* T :=
  ⟨.mk' β^[n] (iterate_map_mul β n), (map_continuous β).iterate n⟩

theorem coe_iterate (β : T →ₜ* T) (n : ℕ) : ⇑(iterate β n) = β^[n] := rfl

theorem map_iterate_mul {β : T →ₜ* T} {n : ℕ} {a : Iwasawa p T}
    (h : Tower.Iwasawa.map p (iterate β n) a = a) (k : ℕ) :
    Tower.Iwasawa.map p (iterate β (n * k)) a = a := by
  induction k with
  | zero => exact Tower.Iwasawa.map_eq_self (fun _ => rfl) a
  | succ k ih =>
    have : iterate β (n * (k + 1)) = (iterate β (n * k)).comp (iterate β n) :=
      DFunLike.coe_injective (iterate_add β (n * k) n)
    rw [this, ← Tower.Iwasawa.map_map, h, ih]

variable [IsFree p T] [IsTopologicalGroup T]

variable (p T) in
def powers (j : ℕ) : OpenNormalSubgroup T where
  toSubgroup := (powMonoidHom (p ^ j)).range
  isOpen' := by
    let e := (IsFree.isBasis p T).equiv
    have : Tendsto (fun x => (e x).toAdd) (𝓝 1) (𝓝 0) :=
      (continuous_toAdd.comp (map_continuous e)).tendsto' _ _ (by simp)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [this (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-j)))]
      with x hx
    choose z hz using fun i => Ideal.mem_span_singleton.1 <|
      (PadicInt.norm_le_pow_iff_mem_span_pow _ j).1 <|
        (norm_le_pi_norm (e x).toAdd i).trans (mem_closedBall_zero_iff.1 hx)
    exact ⟨e.symm (.ofAdd z), e.injective (Multiplicative.toAdd.injective (funext fun i => by simp [hz]))⟩

theorem mem_powers {j : ℕ} {x : T} : x ∈ powers p T j ↔ ∃ z, z ^ p ^ j = x := Iff.rfl

theorem powers_antitone : Antitone (powers p T) :=
  antitone_nat_of_succ_le fun j _ ⟨z, h⟩ => mem_powers.2 ⟨z ^ p, by rwa [← pow_mul, ← pow_succ']⟩

variable (p) in
theorem eventually_powers_subset {U : Set T} (hU : U ∈ 𝓝 1) : ∀ᶠ j in atTop, ↑(powers p T j) ⊆ U :=
  (IsFree.eventually_pow_mem (p := p) hU).mono fun _ h _ ⟨z, e⟩ => e ▸ h z

variable (p) in
theorem exists_notMem_powers [T1Space T] {x : T} (hx : x ≠ 1) : ∃ j, x ∉ powers p T j :=
  (eventually_powers_subset p (compl_singleton_mem_nhds hx.symm)).exists.imp fun _ h hx => h hx rfl

variable (p) in
def reduce (β : T →ₜ* T) (j : ℕ) : T ⧸ (powers p T j).toSubgroup →* T ⧸ (powers p T j).toSubgroup :=
  QuotientGroup.map _ _ β.toMonoidHom fun _ ⟨z, h⟩ => h ▸ ⟨β z, (map_pow β z _).symm⟩

theorem isPeriodicPt_reduce_iterate {β : T →ₜ* T} {j n k : ℕ} {x : T} :
    IsPeriodicPt (reduce p (iterate β n) j) k x ↔ β^[n * k] x / x ∈ powers p T j := by
  have : Semiconj QuotientGroup.mk β^[n] (reduce p (iterate β n) j) := fun _ => rfl
  rw [IsPeriodicPt, IsFixedPt, ← this.iterate_right k x, iterate_mul]
  exact QuotientGroup.eq_iff_div_mem

theorem coeff_proj_map (β : T →ₜ* T) (j : ℕ) (a : Iwasawa p T) :
    ((a.map p β).proj p (powers p T j)).coeff =
      (a.proj p (powers p T j)).coeff.mapDomain (reduce p β j) := by
  rw [Tower.Iwasawa.proj_map, Tower.Iwasawa.apply_proj_eq _
    (MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] (reduce p β j)) fun _ => by simp; rfl]
  rfl

section congruence
variable (hp : p ≠ 2) {β : T →ₜ* T} (hβ : ∀ x, β x / x ∈ powers p T 1)
include hp hβ

theorem exists_iterate_eq_mul (c m : ℕ) :
    ∃ Y : T →* T, ∀ x, β^[c * p ^ m] x = x * ((β x / x) ^ c * Y (β x / x) ^ p) ^ p ^ m := by
  have := IsFree.isMulTorsionFree p T
  simp only [mem_powers, pow_one] at hβ
  obtain ⟨Y, hY⟩ := exists_iterate_eq_add hp β.toMonoidHom.toAdditive.toIntLinearMap hβ c m
  exact ⟨MonoidHom.toAdditive.symm Y, hY⟩

theorem iterate_div_mem_powers (c m : ℕ) (x : T) : β^[c * p ^ m] x / x ∈ powers p T m := by
  obtain ⟨Y, hY⟩ := exists_iterate_eq_mul hp hβ c m
  rw [hY, mul_div_cancel_left]
  exact ⟨_, rfl⟩

variable [T2Space T]

theorem apply_eq_of_iterate_eq {n : ℕ} (hn : n ≠ 0) {x : T} (h : β^[n] x = x) : β x = x := by
  have prime : p.Prime := Fact.out
  have := IsFree.isMulTorsionFree p T
  obtain ⟨m, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p prime.ne_one
  obtain ⟨Y, hY⟩ := exists_iterate_eq_mul hp hβ c m
  rw [mul_comm, hY, mul_eq_left, pow_eq_one_iff_left (NeZero.ne _), mul_eq_one_iff_eq_inv] at h
  rw [← div_eq_one]
  generalize β x / x = w at h
  refine not_not.1 fun ne => (exists_notMem_powers p ne).elim fun j => not_not.2 ?_
  induction j with
  | zero => exact ⟨w, pow_one w⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := mem_powers.1 ih
    refine (QuotientGroup.eq_one_iff (N := (powers p T (j + 1)).toSubgroup) w).1 <|
      (pow_eq_one_iff_of_coprime (prime.coprime_pow_of_not_dvd (m := j + 1) hc)).1
      ⟨(QuotientGroup.eq_one_iff (w ^ c)).2 (mem_powers.2 ⟨(Y z)⁻¹, ?_⟩),
        (QuotientGroup.eq_one_iff _).2 ⟨w, rfl⟩⟩
    rw [h, ← hz, map_pow, inv_pow, pow_succ, pow_mul]

variable [CompactSpace T]

theorem eventually_iterate_div_notMem {j n : ℕ} (hn : n ≠ 0) {q : T ⧸ (powers p T j).toSubgroup}
    (hq : reduce p β j q ≠ q) : ∀ᶠ l in atTop, ∀ x : T, ↑x = q → β^[n] x / x ∉ powers p T l := by
  have : IsCompact ((fun x => β^[n] x / x) '' {x : T | ↑x = q}) :=
    (isClosed_eq QuotientGroup.continuous_mk continuous_const).isCompact.image
      (((map_continuous β).iterate n).div' continuous_id)
  refine (eventually_powers_subset p (this.isClosed.compl_mem_nhds ?_)).mono
    fun l h x hx mem => h mem ⟨x, hx, rfl⟩
  rintro ⟨x, rfl, h⟩
  exact hq (congrArg QuotientGroup.mk (apply_eq_of_iterate_eq hp hβ hn (div_eq_one.1 h)))

theorem coeff_proj_eq_zero {a : Iwasawa p T} {j n : ℕ} (hn : n ≠ 0) (ha : a.map p (iterate β n) = a)
    {q : T ⧸ (powers p T j).toSubgroup} (hq : reduce p β j q ≠ q) :
    (a.proj p (powers p T j)).coeff q = 0 := by
  classical
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, ← Nat.cast_pow]
  obtain ⟨l, le, hl⟩ := ((eventually_ge_atTop j).and (eventually_iterate_div_notMem hp hβ
    (n := n * p ^ j * p ^ k) (by simp [hn, NeZero.ne p]) hq)).exists
  have := Fintype.ofFinite (T ⧸ (powers p T l).toSubgroup)
  let σ := reduce p (iterate β (n * p ^ j)) l
  let ρ := QuotientGroup.map (powers p T l).toSubgroup (powers p T j).toSubgroup (.id T)
    (powers_antitone le)
  let c := (a.proj p (powers p T l)).coeff
  have periodic : ∀ x, IsPeriodicPt σ (p ^ l) x := QuotientGroup.forall_mk.2 fun x =>
    isPeriodicPt_reduce_iterate.2 (iterate_div_mem_powers hp hβ _ l x)
  have hσ : Injective σ := fun x y => (periodic x).eq_of_apply_eq_same (periodic y) (NeZero.pos _)
  have hρ : ∀ x, ρ (σ x) = ρ x := QuotientGroup.forall_mk.2 fun x =>
    QuotientGroup.eq_iff_div_mem.2 (iterate_div_mem_powers hp hβ n j x)
  have hc (x) : c (σ x) = c x := by
    rw [← Finsupp.mapDomain_apply_of_injective hσ c x, ← coeff_proj_map, map_iterate_mul ha]
  have : (a.proj p (powers p T j)).coeff q = ∑ x, if ρ x = q then c x else 0 := by
    rw [← Tower.Iwasawa.mapDomain_proj (N := powers p T l) (powers_antitone le)]
    change c.mapDomain ρ q = _
    simp [Finsupp.mapDomain_apply, Finsupp.sum_fintype, Finsupp.single_apply]
  rw [this]
  refine dvd_sum_of_dvd_minimalPeriod hσ (fun x => by rw [hρ, hc])
    (QuotientGroup.forall_mk.2 fun x hx => ?_)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 (periodic x).minimalPeriod_dvd
  exact hi ▸ pow_dvd_pow p (le_of_not_ge fun h => hl x (ite_ne_right_iff.1 hx).1 <|
    isPeriodicPt_reduce_iterate.1 (isPeriodicPt_iff_minimalPeriod_dvd.2 (hi.dvd.trans (pow_dvd_pow p h))))

end congruence

theorem eval_eq_eval_one [T2Space T] [CompactSpace T] (hp : p ≠ 2) {ι : Type*} {β : ι → T →ₜ* T}
    (hβ : ∀ i x, β i x / x ∈ powers p T 1) {a : Iwasawa p T}
    (ha : ∀ i, ∃ n ≠ 0, a.map p (iterate (β i) n) = a) {χ : T →* PadicAlgCl p}
    (hχ : IsOpen (χ.ker : Set T)) (h : ∀ x, (∀ i, β i x = x) → χ x = 1) :
    a.eval p χ hχ = a.eval p 1 (by simp) := by
  let O (j : ℕ) := ⋃ i, {x | β i x / x ∉ powers p T j}
  have mono : Monotone O := fun j l le => Set.iUnion_mono fun i x hx h => hx (powers_antitone le h)
  obtain ⟨j, hj⟩ := hχ.isClosed_compl.isCompact.elim_directed_cover O
    (fun j => isOpen_iUnion fun i =>
      (powers p T j).isClosed.isOpen_compl.preimage ((map_continuous (β i)).div' continuous_id))
    (fun x hx => by
      obtain ⟨i, hi⟩ := not_forall.1 (mt (h x) hx)
      obtain ⟨j, hj⟩ := exists_notMem_powers p (div_ne_one.2 hi)
      exact Set.mem_iUnion₂.2 ⟨j, i, hj⟩) mono.directed_le
  obtain ⟨l, le, hl⟩ := ((eventually_ge_atTop j).and
    (eventually_powers_subset p (hχ.mem_nhds χ.ker.one_mem))).exists
  have := Fintype.ofFinite (T ⧸ (powers p T l).toSubgroup)
  rw [Tower.Iwasawa.eval_eq_sum χ _ (powers p T l) hl,
    Tower.Iwasawa.eval_eq_sum 1 _ (powers p T l) fun _ _ => rfl]
  refine Fintype.sum_congr _ _ fun q => ?_
  by_cases e : χ q.out = 1
  · rw [e, MonoidHom.one_apply]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (mono le (hj e))
  obtain ⟨n, hn, ha⟩ := ha i
  have : reduce p (β i) l q.out ≠ q.out := mt QuotientGroup.eq_iff_div_mem.1 hi
  rw [QuotientGroup.out_eq'] at this
  simp [coeff_proj_eq_zero hp (hβ i) hn ha this]

end Measures

open Measures in
theorem invariantSupport {g : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P) (hp : p ≠ 2) :
    InvariantSupport p P := by
  intro f t A hf ht cont trivial invariant h
  obtain ⟨π, hπ⟩ := exists_isHomology hP
  obtain ⟨a, ha⟩ := exists_measure π hf
  obtain ⟨χ, hχ, rfl⟩ := hπ.exists_inflate_eq ht
  choose β hβ using fun α : A => hπ.exists_semiconj (cont α α.2)
  rw [← ha χ hχ, show 1 = inflate (p := p) π 1 from rfl, ← ha 1 (by simp)]
  refine eval_eq_eval_one (β := β) hp (fun α => hπ.surjective.forall.2 fun y => by_contra fun hy => ?_)
    (fun α => ?_) hχ (hπ.surjective.forall.2 fun y hy => inflate_apply_eq_one.1 <| h y fun α hα =>
      hπ.fixesClass_iff.2 ((hβ ⟨α, hα⟩ y).trans (hy _)))
  · obtain ⟨ψ, hψ, le, ne⟩ := Tower.Iwasawa.exists_character_of_notMem p (powers p _ 1).isClosed hy
    rw [← hβ α y, ← map_div, Ne, ← inflate_apply_eq_one, map_div, div_eq_one] at ne
    refine ne (DFunLike.congr_fun (trivial α α.2 _ (isOpen_ker_inflate hψ) (MonoidHom.ext fun z => ?_)) y)
    exact (map_pow _ z p).symm.trans (inflate_apply_eq_one.2 (le (mem_powers.2 ⟨π z, by simp⟩)))
  · obtain ⟨n, hn, e⟩ := invariant α α.2
    refine ⟨n, hn.ne', Tower.Iwasawa.ext_eval fun ψ hψ => ?_⟩
    rw [Tower.Iwasawa.eval_map, ha, ha, ← e _ (isOpen_ker_inflate hψ)]
    have := (hβ α).iterate_right n
    rw [← hom_coe_pow (fun α : MulAut P => ⇑α) rfl fun _ _ => rfl] at this
    exact congrArg f (MonoidHom.ext fun y => Units.ext (congrArg ψ (this y).symm))

end MainClauses.AnabelianReciprocity.ProP.Density
