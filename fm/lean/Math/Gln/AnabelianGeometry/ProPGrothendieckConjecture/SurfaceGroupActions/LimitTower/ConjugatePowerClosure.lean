import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical Topology
open scoped Matrix

theorem exists_seq_injective_of_not_countable {X C I : Type*} [Countable I] (S : Set X) (t : X → C) (P : I → X → Prop) (hS : ¬ (t '' S).Countable)
    (hP : ∀ x ∈ S, ∃ i, P i x) : ∃ (i : I) (V : ℕ → X), (∀ n, V n ∈ S ∧ P i (V n)) ∧ Function.Injective fun n => t (V n) := by
  have h : ∃ i, (t '' {x ∈ S | P i x}).Infinite := by
    by_contra hc
    push Not at hc
    refine hS ((Set.countable_iUnion fun i => (hc i).countable).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hP x hx
    exact Set.mem_iUnion.2 ⟨i, x, ⟨hx, hi⟩, rfl⟩
  obtain ⟨i, hi⟩ := h
  let f := hi.natEmbedding
  choose V hV hV' using fun n => (f n).2
  refine ⟨i, V, hV, fun m n hmn => f.injective (Subtype.ext ?_)⟩
  simpa only [hV'] using hmn

theorem mem_zpowers_of_orderOf_eq₂ {G : Type*} [Group G] [Finite G] {a b c : G} (ha : a ∈ Subgroup.zpowers c) (hb : b ∈ Subgroup.zpowers c)
    (h : orderOf a = orderOf b) : a ∈ Subgroup.zpowers b := by
  let C := Subgroup.zpowers c
  letI := Fintype.ofFinite C
  let a' : C := ⟨a, ha⟩
  let b' : C := ⟨b, hb⟩
  have hn : 0 < orderOf b' := orderOf_pos b'
  have h1 := IsCyclic.card_pow_eq_one_le (α := C) hn
  have h2 : (Subgroup.zpowers b' : Set C).toFinset ⊆ Finset.univ.filter fun x : C => x ^ orderOf b' = 1 := by
    intro x hx
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hx
    simpa [← orderOf_dvd_iff_pow_eq_one] using orderOf_dvd_of_mem_zpowers hx
  have h3 : (Subgroup.zpowers b' : Set C).toFinset.card = orderOf b' := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers b'
  have h4 := Finset.eq_of_subset_of_card_le h2 (h3 ▸ h1)
  have h5 : a' ∈ (Subgroup.zpowers b' : Set C).toFinset := by
    rw [h4]
    have : orderOf a' = orderOf b' := by
      rw [← Subgroup.orderOf_coe a', ← Subgroup.orderOf_coe b']; exact h
    simp [← this, pow_orderOf_eq_one]
  simp only [Set.mem_toFinset, SetLike.mem_coe] at h5
  obtain ⟨n, hn⟩ := h5
  exact ⟨n, congrArg Subtype.val hn⟩

section
variable {Q G G' : Type} [Group Q] [Group G] [Group G']
def isPowerOfConjModKer (f : Q →* G) (y z : Q) : Prop := ∃ u, f z ∈ Subgroup.zpowers (f (u * y * u⁻¹))
theorem map_eq_of_ker_le_of_map_eq {f : Q →* G} {f' : Q →* G'} (h : f.ker ≤ f'.ker) {a b : Q} (e : f a = f b) : f' a = f' b := by
  have : a⁻¹ * b ∈ f.ker := by simp [MonoidHom.mem_ker, e]
  have := h this
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  exact this
theorem mem_zpowers_of_ker_le {f : Q →* G} {f' : Q →* G'} (h : f.ker ≤ f'.ker) {a b : Q} (e : f a ∈ Subgroup.zpowers (f b)) :
    f' a ∈ Subgroup.zpowers (f' b) := by
  obtain ⟨n, hn⟩ := e
  refine ⟨n, ?_⟩
  simp only [← map_zpow] at hn ⊢
  exact map_eq_of_ker_le_of_map_eq h hn
theorem isPowerOfConjModKer_mono {f : Q →* G} {f' : Q →* G'} (h : f.ker ≤ f'.ker) {y z : Q} (e : isPowerOfConjModKer f y z) : isPowerOfConjModKer f' y z :=
  e.imp fun _ => mem_zpowers_of_ker_le h
theorem isPowerOfConjModKer_map {f : Q →* G} (φ : MulAut Q) (h : ∀ q, f q = 1 → f (φ q) = 1) {y z : Q} (e : isPowerOfConjModKer f y z) : isPowerOfConjModKer f (φ y) (φ z) := by
  obtain ⟨u, hu⟩ := isPowerOfConjModKer_mono (f' := f.comp φ.toMonoidHom) (fun q hq => h q hq) e
  exact ⟨φ u, by simpa using hu⟩
theorem isPowerOfConjModKer_refl (f : Q →* G) (y : Q) : isPowerOfConjModKer f y y := ⟨1, by simp⟩
theorem isPowerOfConjModKer_trans {f : Q →* G} {x y z : Q} (h : isPowerOfConjModKer f x y) (h' : isPowerOfConjModKer f y z) : isPowerOfConjModKer f x z := by
  obtain ⟨u, m, hm⟩ := h
  obtain ⟨v, n, hn⟩ := h'
  refine ⟨v * u, m * n, ?_⟩
  simp only [map_mul, map_inv] at hm hn ⊢
  rw [← hn, ← hm, zpow_mul, ← conj_zpow]
  congr 2
  group
theorem isPowerOfConjModKer_ord [Finite G] {f : Q →* G} {x y z : Q} (h : isPowerOfConjModKer f x y) (h' : isPowerOfConjModKer f x z) (e : orderOf (f z) = orderOf (f y)) :
    isPowerOfConjModKer f y z := by
  obtain ⟨u, m, hm⟩ := h
  obtain ⟨v, hn⟩ := h'
  refine ⟨v * u⁻¹, mem_zpowers_of_orderOf_eq₂ hn ⟨m, ?_⟩ ?_⟩
  · simp only [map_mul, map_inv] at hm ⊢
    rw [← hm, ← conj_zpow]
    congr 1
    group
  · rw [e, map_mul, map_mul, map_inv]
    exact ((MulAut.conj (f (v * u⁻¹))).orderOf_eq (f y)).symm
variable [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem eventually_nhds_map_eq_of_isOpen_ker {f : Q →* G} (h : IsOpen (f.ker : Set Q)) (x : Q) : ∀ᶠ y in 𝓝 x, f y = f x := by
  have : Continuous fun y => x⁻¹ * y := by fun_prop
  filter_upwards [(h.preimage this).mem_nhds (x := x) (by simp)] with y hy
  have hy : f (x⁻¹ * y) = 1 := hy
  rw [map_mul, map_inv, inv_mul_eq_one] at hy
  exact hy.symm
theorem finite_of_surjective_of_isOpen_ker [CompactSpace Q] {f : Q →* G} (hs : Function.Surjective f) (h : IsOpen (f.ker : Set Q)) : Finite G := by
  have := ((IsLocallyConstant.iff_eventually_eq f).2 (eventually_nhds_map_eq_of_isOpen_ker h)).range_finite
  rw [hs.range_eq] at this
  exact Set.finite_univ_iff.1 this
end
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {G : ℕ → Type} [∀ l, Group (G l)] {r : ∀ l, Q →* G l}
theorem eventually_ker_le_ker_of_cf (hr : KernelsFormBasis r) (l : ℕ) : ∀ᶠ l' in atTop, (r l').ker ≤ (r l).ker := hr.2 ⟨_, (hr.1 l).2⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_ker_subset_of_isOpen (hr : KernelsFormBasis r) {W : Set Q} (hW : IsOpen W) (h1 : 1 ∈ W) : ∃ l, ((r l).ker : Set Q) ⊆ W := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  obtain ⟨l, hl⟩ := (hr.2 N.toOpenSubgroup).exists
  exact ⟨l, fun q hq => hN (hl hq)⟩
theorem exists_apply_ne_one_of_cf (hr : KernelsFormBasis r) {x : Q} (hx : x ≠ 1) : ∃ l, r l x ≠ 1 := by
  obtain ⟨l, hl⟩ := exists_ker_subset_of_isOpen hr (W := {x}ᶜ) isOpen_compl_singleton (Ne.symm hx)
  exact ⟨l, fun h => hl (a := x) h rfl⟩
theorem exists_mem_closure_zpowers_conj (hr : KernelsFormBasis r) {y z : Q} (h : ∀ l, isPowerOfConjModKer (r l) y z) : ∃ u, z ∈ (Subgroup.zpowers (u * y * u⁻¹)).topologicalClosure := by
  choose u hu using h
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u) (by simp)
  refine ⟨v, mem_closure_iff.2 fun W hW hz => ?_⟩
  have : Continuous fun y => z * y := by fun_prop
  obtain ⟨l, hl⟩ := exists_ker_subset_of_isOpen hr (hW.preimage this) (by simpa using hz)
  obtain ⟨l', h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hv _ (eventually_nhds_map_eq_of_isOpen_ker (hr.1 l).2 v)).and_eventually (eventually_ker_le_ker_of_cf hr l)).exists
  have h1 : r l (u l') = r l v := h1
  obtain ⟨n, hn⟩ := mem_zpowers_of_ker_le h2 (hu l')
  refine ⟨(v * y * v⁻¹) ^ n, ?_, n, rfl⟩
  have := hl (a := z⁻¹ * (v * y * v⁻¹) ^ n) (by
    simp only [map_mul, map_inv, h1] at hn
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, inv_mul_cancel])
  simpa using this
end
end ProPGrothendieck.SurfaceActionLimitTower.C
