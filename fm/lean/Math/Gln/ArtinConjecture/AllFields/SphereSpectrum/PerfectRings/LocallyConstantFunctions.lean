import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.KroneckerFunctionDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical
set_option linter.unusedSectionVars false
variable {U U' X k : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U] [AddCommGroup U'] [TopologicalSpace U'] [Tate U'] [TopologicalSpace X]
  [Field k] [TopologicalSpace k] [DiscreteTopology k]

instance : Tate (U × U') where
  small N h := by
    obtain ⟨a, ha, b, hb, s⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨L, l⟩ := Tate.small a ha
    obtain ⟨M, m⟩ := Tate.small b hb
    exact ⟨L.prod M, (Set.prod_mono l m).trans s⟩
  large C c := by
    obtain ⟨L, a, l⟩ := Tate.large _ (c.image continuous_fst)
    obtain ⟨M, b, m⟩ := Tate.large _ (c.image continuous_snd)
    exact ⟨L.prod M, a.prod b, fun y h => ⟨l ⟨y, h, rfl⟩, m ⟨y, h, rfl⟩⟩⟩

def piGrp {J : Type} [Finite J] (L : J → OpenAddSubgroup U) : OpenAddSubgroup (J → U) :=
  ⟨.pi .univ fun i => L i, isOpen_set_pi Set.finite_univ fun i _ => (L i).isOpen⟩

instance {J : Type} [Finite J] : Tate (J → U) where
  small N h := by
    rw [nhds_pi, Filter.mem_pi] at h
    obtain ⟨I, -, t, ht, s⟩ := h
    choose L l using fun i => Tate.small _ (ht i)
    exact ⟨piGrp L, fun y h => s fun i _ => l i (h i trivial)⟩
  large C c := by
    choose L a l using fun i => Tate.large _ (c.image (continuous_apply i))
    exact ⟨piGrp L, isCompact_univ_pi a, fun y h i _ => l i ⟨y, h, rfl⟩⟩

theorem exists_small {Q : U → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ L : OpenAddSubgroup U, IsCompact (L : Set U) ∧ ∀ t ∈ L, Q t := by
  obtain ⟨L, l⟩ := Tate.small _ h
  obtain ⟨K, c, -⟩ := Tate.large (∅ : Set U) isCompact_empty
  exact ⟨K ⊓ L, c.inter_right L.isClosed, fun t h => l h.2⟩

theorem finite_quot {K : AddSubgroup U} (c : IsCompact (K : Set U)) (L : OpenAddSubgroup U) : Finite (K ⧸ L.toAddSubgroup.addSubgroupOf K) :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 c
  AddSubgroup.quotient_finite_of_isOpen _ (L.isOpen.preimage continuous_subtype_val)

theorem absorb {C : Set U} (c : IsCompact C) {Q : U → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ n : ℕ, n ≠ 0 ∧ ∀ y ∈ C, Q (n • y) := by
  obtain ⟨L, l⟩ := Tate.small _ h
  obtain ⟨K, c, s⟩ := Tate.large C c
  have := finite_quot (K := K) c L
  exact ⟨_, AddSubgroup.index_ne_zero_of_finite (H := L.toAddSubgroup.addSubgroupOf K), fun y h => l (L.toAddSubgroup.nsmul_relIndex_mem (K := K) (s h))⟩

theorem absorb_one (y : U) {Q : U → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ n : ℕ, n ≠ 0 ∧ Q (n • y) := by simpa using absorb (isCompact_singleton (x := y)) h

def IsPer {A : Type} (f : U → A) : Prop := ∀ᶠ t in 𝓝 0, Periodic f t

theorem isPer_of {A : Type} {f : U → A} (L : OpenAddSubgroup U) (h : ∀ t ∈ L, Periodic f t) : IsPer f := eventually_of_mem L.mem_nhds_zero h

theorem IsPer.const {A : Type} {f : U → A} (h : IsPer f) : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
  rw [← map_add_left_nhds_zero y, eventually_map]; exact Eventually.mono h fun t h => h y

theorem eventually_eq_on {Y : Type} [TopologicalSpace Y] {ψ : X → Y → k} (h : Continuous fun y : X × Y => ψ y.1 y.2) {C : Set Y} (c : IsCompact C) (x : X) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ C, ψ t y = ψ x y :=
  c.eventually_forall_of_forall_eventually fun _ _ => ((isOpen_discrete {a : k × k | a.1 = a.2}).preimage
    (h.prodMk (h.comp ((continuous_const (y := x)).prodMk continuous_snd)))).mem_nhds rfl

variable {φ ψ : U → k} {L : OpenAddSubgroup U} {a t y : U}

theorem IsSch.grp (h : IsSch φ) {C : Set U} (c : IsCompact C) : ∃ K : OpenAddSubgroup U, IsCompact (K : Set U) ∧ C ⊆ K ∧ ∀ y ∉ K, φ y = 0 :=
  (Tate.large _ (c.union h.supp)).imp fun _ h => ⟨h.1, fun _ m => h.2 (.inl m), fun _ n => image_eq_zero_of_notMem_tsupport fun m => n (h.2 (.inr m))⟩

theorem IsSch.of {C : Set U} (h : Continuous φ) (c : IsCompact C) (z : ∀ y ∉ C, φ y = 0) : IsSch φ := ⟨h, .intro c z⟩

theorem IsSch.per (h : IsSch φ) : IsPer φ := by
  obtain ⟨K, c, -, z⟩ := h.grp isCompact_empty
  have := h.cont
  filter_upwards [K.mem_nhds_zero, eventually_eq_on (ψ := fun t y : U => φ (y + t)) (by fun_prop) c 0] with t m e y
  by_cases n : y ∈ K
  · simpa using e y n
  · rw [z y n, z _ fun h => n ((add_mem_cancel_right m).1 h)]

theorem IsSch.zero : IsSch (0 : U → k) := ⟨continuous_const, .zero⟩
theorem IsSch.add (h : IsSch φ) (g : IsSch ψ) : IsSch (φ + ψ) := ⟨h.1.add g.1, h.2.add g.2⟩
theorem IsSch.sub (h : IsSch φ) (g : IsSch ψ) : IsSch (φ - ψ) := ⟨h.1.sub g.1, h.2.sub g.2⟩
theorem IsSch.mul (h : IsSch φ) (g : Continuous ψ) : IsSch fun y => φ y * ψ y := ⟨h.1.mul g, h.2.mul_right⟩
theorem IsSch.smul (h : IsSch φ) (c : k) : IsSch (c • φ) := ⟨continuous_const.mul h.1, h.2.mul_left (f := fun _ => c)⟩

theorem IsSch.comp (h : IsSch φ) (f : U' → U) (g : U → U') (e : ∀ y, g (f y) = y := by simp) (cf : Continuous f := by fun_prop) (cg : Continuous g := by fun_prop) :
    IsSch fun y => φ (f y) := ⟨h.1.comp cf, h.2.comp_isClosedEmbedding (LeftInverse.isClosedEmbedding e cg cf)⟩

theorem IsSch.move (h : IsSch φ) (t : U) : IsSch fun y => φ (y + t) := h.comp (· + t) (· - t)
protected theorem IsSch.dif (h : IsSch φ) (t : U) : IsSch (dif t φ) := (h.move t).sub h

protected theorem IsSch.prod {ψ : U' → k} (h : IsSch φ) (g : IsSch ψ) : IsSch fun y : U × U' => φ y.1 * ψ y.2 :=
  .of (h.1.fst'.mul g.1.snd') (IsCompact.prod h.2 g.2) fun _ n => by_contra fun z =>
    n ⟨subset_tsupport _ (left_ne_zero_of_mul z), subset_tsupport _ (right_ne_zero_of_mul z)⟩

theorem dif_eq_zero : dif t φ = 0 ↔ Periodic φ t := by simp [funext_iff, dif, sub_eq_zero]

variable (k L a y) in
def cs : k := if y - a ∈ L then 1 else 0

theorem cs_per (h : t ∈ L) : Periodic (cs k L a) t := fun y => by simp only [cs, add_sub_right_comm, add_mem_cancel_right h]
@[fun_prop] theorem continuous_cs : Continuous (cs k L a) := (isPer_of L fun _ => cs_per).const.continuous
theorem cs_zero (h : y ∈ L) : cs k L 0 y = 1 := by simp [cs, h]
theorem isSch_cs (c : IsCompact (L : Set U)) (a : U) : IsSch (cs k L a) :=
  .of continuous_cs (c.image (continuous_id.add (continuous_const (y := a)))) fun y n => if_neg fun h => n ⟨_, h, by simp⟩

variable (k L) in
theorem exists_part {C : Set U} (c : IsCompact C) : ∃ s : Finset U, ∀ y ∈ C, ∀ f : U → k, (∀ t ∈ L, f (y + t) = f y) → f y = ∑ a ∈ s, f a * cs k L a y := by
  have := QuotientAddGroup.discreteTopology L.isOpen
  have fin := (c.image (QuotientAddGroup.continuous_mk (N := L.toAddSubgroup))).finite_of_discrete
  refine ⟨fin.toFinset.image fun q : U ⧸ L.toAddSubgroup => q.out, fun y h f e => ?_⟩
  have key (q : U ⧸ L.toAddSubgroup) : y - q.out ∈ L ↔ y = q := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' q]
    exact QuotientAddGroup.eq_iff_sub_mem.symm
  rw [Finset.sum_image (g := fun q : U ⧸ L.toAddSubgroup => q.out) Quotient.out_injective.injOn, Finset.sum_eq_single_of_mem (y : U ⧸ L.toAddSubgroup) (fin.mem_toFinset.2 ⟨y, h, rfl⟩)]
  · rw [cs, if_pos ((key _).2 rfl), ← e _ (neg_mem ((key _).2 rfl))]; simp
  · intro q _ n; rw [cs, if_neg (mt (key q).1 n.symm), mul_zero]

theorem exists_sep {ψ : U → X → k} (h : Continuous fun y : U × X => ψ y.1 y.2) {C : Set U} {C' : Set X} (c : IsCompact C) (c' : IsCompact C') :
    ∃ (L : OpenAddSubgroup U) (s : Finset U), ∀ y ∈ C, ∀ z ∈ C', ψ y z = ∑ a ∈ s, ψ a z * cs k L a y := by
  obtain ⟨L, -, e⟩ := exists_small (eventually_eq_on (ψ := fun (t : U) (y : U × X) => ψ (y.1 + t) y.2)
    (h.comp (f := fun y : U × U × X => (y.2.1 + y.1, y.2.2)) (by fun_prop)) (c.prod c') 0)
  obtain ⟨s, hs⟩ := exists_part k L c
  exact ⟨L, s, fun y m z n => hs y m (ψ · z) fun t h => by simpa using e t h (y, z) ⟨m, n⟩⟩

theorem IsSch.sep {φ : U × U' → k} (h : IsSch φ) : ∃ (s : Finset U) (f : U → U → k) (g : U → U' → k), (∀ a, IsSch (f a) ∧ IsSch (g a)) ∧
    ∀ y z, φ (y, z) = ∑ a ∈ s, f a y * g a z := by
  obtain ⟨K, c, m⟩ := Tate.large _ (IsCompact.image h.2 continuous_fst)
  obtain ⟨L, s, e⟩ := exists_sep (ψ := fun y z => φ (y, z)) h.1 c (IsCompact.image h.2 continuous_snd)
  refine ⟨s, fun a y => cs k K 0 y * cs k L a y, fun a z => φ (a, z), fun a => ⟨(isSch_cs c 0).mul continuous_cs, h.comp (a, ·) Prod.snd⟩, fun y z => ?_⟩
  by_cases hy : y ∈ K
  · by_cases hz : z ∈ Prod.snd '' tsupport φ
    · simpa [cs_zero hy, mul_comm] using e y hy z hz
    · have (a : _) : φ (a, z) = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, rfl⟩
      simp [this]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (m ⟨_, h, rfl⟩)]; simp [cs, hy]

variable (k) in
def Wild (u : U) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ η : U → k, Continuous η ∧ ∀ y, η (y + n • u) = η y + 1

theorem Wild.comap {u : U} (ξ : U →ₜ+ U') (h : Wild k (ξ u)) : Wild k u := fun n n0 => by
  obtain ⟨η, c, e⟩ := h n n0
  exact ⟨η ∘ ξ, c.comp ξ.continuous, by simp [e]⟩

theorem IsSch.exists_dif' (h : IsSch φ) {u : U} (ξ : U →ₜ+ U') (w : Wild k (ξ u)) : ∃ ψ, IsSch ψ ∧ dif u ψ = φ ∧ ∀ t, ξ t = 0 → Periodic φ t → Periodic ψ t := by
  obtain ⟨n, n0, per⟩ := absorb_one u h.per
  obtain ⟨η, c, e⟩ := w n n0
  let f (i : ℕ) (y : U) := φ (y + i • u) * η (ξ (y + i • u))
  refine ⟨∑ i ∈ .range n, f i, Finset.sum_induction _ _ (fun _ _ => IsSch.add) .zero fun i _ => (h.mul (c.comp ξ.continuous)).move _, funext fun y => ?_, fun t z q y => ?_⟩
  · have (i : _) : f i (y + u) = f (i + 1) y := by simp only [f, succ_nsmul', add_assoc]
    simp only [dif, Finset.sum_apply, ← Finset.sum_sub_distrib, this]
    rw [Finset.sum_range_sub (f · y)]; simp [f, per y, e, mul_add]
  · simp only [Finset.sum_apply, f, add_right_comm y t, q _, map_add, z, add_zero]

theorem IsSch.exists_dif (h : IsSch φ) {u : U} (w : Wild k u) : ∃ ψ, IsSch ψ ∧ dif u ψ = φ := (h.exists_dif' (.id U) w).imp fun _ h => ⟨h.1, h.2.1⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] {E : Type} [Field E] [CharZero E] [Module E U] [ContinuousConstSMul E U] [One U]

variable (k) in
theorem IsLine.wild (h : IsLine p E U) {a : E} (a0 : a ≠ 0) : Wild k (a • (1 : U)) := by
  suffices ∃ η : U → k, Continuous η ∧ ∀ y, η (y + 1) = η y + 1 by
    obtain ⟨η, c, e⟩ := this
    refine fun n n0 => ⟨fun y => η ((n • a)⁻¹ • y), by fun_prop, fun y => ?_⟩
    simp only [smul_add, ← smul_assoc n a, inv_smul_smul₀ (smul_ne_zero n0 a0), e]
  obtain ⟨L, -, one, ne, cyc⟩ := h.lattice
  choose i z m e using fun y : U => cyc (y - (y : U ⧸ L.toAddSubgroup).out) (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)
  have key (y) (j : ℤ) (t) (ht : t ∈ L) : (i (y + (j • 1 + p • t)) : k) = i y + j := by
    have e₁ := e (y + (j • 1 + p • t))
    rw [QuotientAddGroup.mk_add_of_mem y (add_mem (zsmul_mem one j) (nsmul_mem ht p))] at e₁
    set y' := y + (j • 1 + p • t) with hy
    rw [← sub_eq_zero, ← Int.cast_add, ← Int.cast_sub, CharP.intCast_eq_zero_iff k p]
    by_contra n
    obtain ⟨u, v, c⟩ := (Nat.prime_iff_prime_int.1 hp.1).irreducible.coprime_iff_not_dvd.2 n
    refine ne (u • 1 + v • (z y + t - z y')) (add_mem (zsmul_mem one _) (zsmul_mem (sub_mem (add_mem (m _) ht) (m _)) _)) ?_
    linear_combination (norm := module) v • e₁ - v • e y - v • hy + c • (1 : U)
  refine ⟨fun y => i y, (IsPer.const ?_).continuous, fun y => by simpa using key y 1 0 (zero_mem _)⟩
  filter_upwards [(continuous_const_smul (p : E)⁻¹).tendsto' (0 : U) 0 (smul_zero _) L.mem_nhds_zero] with t ht y
  simpa [← Nat.cast_smul_eq_nsmul E, hp.1.ne_zero] using key y 0 _ ht

end ArtinAllFields.SphereSpectrum.PerfectRings
