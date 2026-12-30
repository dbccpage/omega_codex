import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.GroupRingAugmentation₂
variable {R : Type} [CommRing R] [TopologicalSpace R] {p : ℕ}

structure Good (p : ℕ) (R : Type) [CommRing R] [TopologicalSpace R] : Prop where
  prime : p.Prime
  reg : ∀ x : R, (p : R) * x = 0 → x = 0
  nil : Tendsto (fun k => (p : R) ^ k) atTop (𝓝 0)
  opn : IsOpen (Ideal.span {(p : R)} : Set R)

theorem reg_pow (h : Good p R) : ∀ (k : ℕ) (x : R), (p : R) ^ k * x = 0 → x = 0
  | 0, x, e => by simpa using e
  | k + 1, x, e => reg_pow h k x (h.reg _ (by rw [← mul_assoc, ← pow_succ']; exact e))

theorem expand (t : R) : ∀ m : ℕ, ∃ c, (1 + t) ^ m = 1 + (m : R) * t + t ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | m + 1 => by
    obtain ⟨c, hc⟩ := expand t m
    exact ⟨(m : R) + c + t * c, by rw [pow_succ, hc]; push_cast; ring⟩

theorem step (m : ℕ) (a : R) :
    ∃ d, (1 + (p : R) ^ (2 + m) * a) ^ p = 1 + (p : R) ^ (3 + m) * (a * (1 + p * d)) := by
  obtain ⟨c, hc⟩ := expand ((p : R) ^ (2 + m) * a) p
  exact ⟨(p : R) ^ m * a * c, by rw [hc]; ring⟩

theorem exists_one_add_pow_prime_pow_eq (a : R) : ∀ k : ℕ, ∃ b, (1 + (p : R) ^ 2 * a) ^ p ^ k = 1 + (p : R) ^ (2 + k) * (a + p * b)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨b, hb⟩ := exists_one_add_pow_prime_pow_eq a k
    obtain ⟨d, hd⟩ := step (p := p) k (a + p * b)
    refine ⟨b + (a + p * b) * d, ?_⟩
    rw [pow_succ (p : ℕ) k, pow_mul, hb, hd]; ring

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R]

theorem small (h : Good p R) {s : Set R} (hs : s ∈ 𝓝 (0 : R)) : ∃ k, ∀ y, (p : R) ^ k * y ∈ s := by
  have h1 : ∀ᶠ x in 𝓝 (0 : R), ∀ y ∈ (Set.univ : Set R), x * y ∈ s := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    exact continuous_mul.continuousAt.preimage_mem_nhds (show s ∈ 𝓝 ((0 : R) * y) by rwa [zero_mul])
  obtain ⟨k, hk⟩ := (h.nil.eventually h1).exists
  exact ⟨k, fun y => hk y trivial⟩

theorem unit_one_add (h : Good p R) (d : R) : IsUnit (1 + (p : R) * d) := by
  have hc : IsClosed (Set.range fun y => (1 + (p : R) * d) * y) :=
    (isCompact_range (continuous_const.mul continuous_id)).isClosed
  have hl : Tendsto (fun k => (1 + (p : R) * d) * ∑ i ∈ Finset.range k, (-((p : R) * d)) ^ i) atTop (𝓝 1) := by
    intro s hs
    have h0 : (fun x : R => 1 - x) ⁻¹' s ∈ 𝓝 (0 : R) :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs)
    obtain ⟨k, hk⟩ := small h h0
    refine eventually_atTop.2 ⟨k, fun j hj => ?_⟩
    have e := mul_neg_geom_sum (-((p : R) * d)) j
    rw [sub_neg_eq_add] at e
    show (1 + (p : R) * d) * ∑ i ∈ Finset.range j, (-((p : R) * d)) ^ i ∈ s
    rw [e]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have : (-((p : R) * d)) ^ (k + i) = (p : R) ^ k * ((p : R) ^ i * (-d) ^ (k + i)) := by
      rw [show -((p : R) * d) = p * -d by ring, mul_pow, pow_add]; ring
    rw [this]; exact hk _
  obtain ⟨y, hy⟩ := hc.mem_of_tendsto hl (.of_forall fun k => ⟨_, rfl⟩)
  exact .of_mul_eq_one y hy

theorem open_sq (h : Good p R) : IsOpen (Ideal.span {(p : R) ^ 2} : Set R) := by
  have hc : Continuous fun x : R => (p : R) * x := continuous_const.mul continuous_id
  have hi : Function.Injective fun x : R => (p : R) * x := fun x y e =>
    sub_eq_zero.1 (h.reg _ (by rw [mul_sub, sub_eq_zero]; exact e))
  have hr : Set.range (fun x : R => (p : R) * x) = (Ideal.span {(p : R)} : Set R) := by
    ext x; simp [Ideal.mem_span_singleton, dvd_def, eq_comm]
  have he : IsOpenEmbedding fun x : R => (p : R) * x :=
    ⟨(hc.isClosedEmbedding hi).isEmbedding, hr ▸ h.opn⟩
  have e : (Ideal.span {(p : R) ^ 2} : Set R) = (fun x : R => (p : R) * x) '' (Ideal.span {(p : R)} : Set R) := by
    ext x
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_image, dvd_def]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨p * y, ⟨y, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
  exact e ▸ he.isOpenMap _ h.opn

def U2 (p : ℕ) (R : Type) [CommRing R] : Subgroup Rˣ := (Units.map (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})).toMonoidHom).ker

theorem mem_U2 {g : Rˣ} : g ∈ U2 p R ↔ ∃ a, (g : R) = 1 + (p : R) ^ 2 * a := by
  rw [U2, MonoidHom.mem_ker, Units.ext_iff]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_one]
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [← ha]; ring⟩
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; ring⟩

theorem U2_open (h : Good p R) : IsOpen (U2 p R : Set Rˣ) := by
  have e : (U2 p R : Set Rˣ) = (fun g : Rˣ => (g : R) - 1) ⁻¹' (Ideal.span {(p : R) ^ 2} : Set R) := by
    ext g
    simp only [SetLike.mem_coe, mem_U2, Set.mem_preimage, Ideal.mem_span_singleton, dvd_def, sub_eq_iff_eq_add']
  rw [e]; exact (open_sq h).preimage (Units.continuous_val.sub continuous_const)

theorem U2_compact [CompactSpace Rˣ] (h : Good p R) : CompactSpace (U2 p R) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (U2_open h)).isCompact

theorem units_small [CompactSpace Rˣ] (h : Good p R) {g : Rˣ} {s : Set Rˣ} (hs : s ∈ 𝓝 g) :
    ∃ k, ∀ g' : Rˣ, (∃ y, (g' : R) = g + (p : R) ^ k * y) → g' ∈ s := by
  rw [(Units.continuous_val.isClosedEmbedding Units.val_injective).isInducing.nhds_eq_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  have h0 : (fun x : R => (g : R) + x) ⁻¹' t ∈ 𝓝 (0 : R) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨k, hk⟩ := small h h0
  refine ⟨k, fun g' ⟨y, hy⟩ => hts ?_⟩
  show (g' : R) ∈ t
  rw [hy]; exact hk y

theorem U2_pow_mem [CompactSpace Rˣ] (h : Good p R) (U : OpenSubgroup (U2 p R)) (g : U2 p R) :
    ∃ n, g ^ p ^ n ∈ U := by
  obtain ⟨s, hs, e⟩ := isOpen_induced_iff.1 U.isOpen
  have h1 : (1 : Rˣ) ∈ s := by
    have : (1 : U2 p R) ∈ (Subtype.val ⁻¹' s) := e ▸ U.one_mem
    exact this
  obtain ⟨k, hk⟩ := units_small h (hs.mem_nhds h1)
  obtain ⟨a, ha⟩ := mem_U2.1 g.2
  obtain ⟨b, hb⟩ := exists_one_add_pow_prime_pow_eq (p := p) a k
  refine ⟨k, SetLike.mem_coe.1 (?_ : g ^ p ^ k ∈ (U : Set (U2 p R)))⟩
  rw [← e]
  refine hk _ ⟨(p : R) ^ 2 * (a + p * b), ?_⟩
  rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, ha, hb, Units.val_one]; ring

theorem U2_fg [CompactSpace Rˣ] (h : Good p R) :
    ∃ s : Finset (U2 p R), Dense (Subgroup.closure (s : Set (U2 p R)) : Set (U2 p R)) := by
  classical
  have : Finite (R ⧸ Ideal.span {(p : R)}) :=
    AddSubgroup.quotient_finite_of_isOpen (Ideal.span {(p : R)}).toAddSubgroup h.opn
  have := Fintype.ofFinite (R ⧸ Ideal.span {(p : R)})
  have hu : ∀ a : R, IsUnit (1 + (p : R) ^ 2 * a) := fun a => by
    rw [pow_two, mul_assoc]; exact unit_one_add h _
  let g : R ⧸ Ideal.span {(p : R)} → U2 p R := fun q => ⟨(hu q.out).unit, mem_U2.2 ⟨q.out, IsUnit.unit_spec _⟩⟩
  refine ⟨Finset.univ.image g, fun x => ?_⟩
  have key : ∀ k, ∃ z ∈ Subgroup.closure ((Finset.univ.image g : Finset (U2 p R)) : Set (U2 p R)),
      ∃ y, ((z : Rˣ) : R) = ((x : Rˣ) : R) + (p : R) ^ (2 + k) * y := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := mem_U2.1 x.2
      exact ⟨1, one_mem _, -a, by rw [ha]; simp⟩
    | succ k ih =>
      obtain ⟨z, hz, y, hy⟩ := ih
      let q : R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _ (-y)
      obtain ⟨b, hb⟩ := exists_one_add_pow_prime_pow_eq (p := p) q.out k
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out q))
      obtain ⟨a, ha⟩ := mem_U2.1 z.2
      refine ⟨z * g q ^ p ^ k,
        mul_mem hz (pow_mem (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_univ q)))) _),
        e + b + (p : R) * a * (q.out + p * b), ?_⟩
      rw [Subgroup.coe_mul, Units.val_mul, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val,
        show ((g q : Rˣ) : R) = 1 + (p : R) ^ 2 * q.out from IsUnit.unit_spec _, hb]
      rw [sub_neg_eq_add] at he
      linear_combination hy + (q.out + (p : R) * b) * (p : R) ^ (2 + k) * ha + (p : R) ^ (2 + k) * he
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_subtype, mem_comap] at ht
  obtain ⟨t', ht', hts⟩ := ht
  obtain ⟨k, hk⟩ := units_small h ht'
  obtain ⟨z, hz, y, hy⟩ := key k
  exact ⟨z, hts (hk _ ⟨(p : R) ^ 2 * y, by rw [hy]; ring⟩), hz⟩

theorem totallyDisconnectedSpace_units₃ [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace Rˣ :=
  ⟨fun _ _ ht x hx y hy => Units.val_injective (TotallyDisconnectedSpace.isTotallyDisconnected_univ _
    (Set.subset_univ _) (ht.image _ Units.continuous_val.continuousOn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩

theorem isFiniteZpModule_unitSubgroup [CompactSpace Rˣ] [TotallyDisconnectedSpace R] (h : Good p R) : ArtinSoluble.IsFiniteZpModule p (U2 p R) where
  prime := h.prime
  isTopologicalGroup := inferInstance
  compactSpace := U2_compact h
  totallyDisconnectedSpace := by
    have := totallyDisconnectedSpace_units₃ (R := R)
    infer_instance
  pow_mem := U2_pow_mem h
  fg := U2_fg h

theorem U2_torsion [CompactSpace Rˣ] [TotallyDisconnectedSpace R] (h : Good p R) {g : Rˣ} (hg : g ∈ U2 p R)
    (hf : IsOfFinOrder g) : g = 1 := by
  have : Fact p.Prime := ⟨h.prime⟩
  have := isFiniteZpModule_unitSubgroup h
  have hp : ∀ z ∈ U2 p R, z ^ p = 1 → z = 1 := by
    intro z hz e
    obtain ⟨a, ha⟩ := mem_U2.1 hz
    obtain ⟨d, hd⟩ := step (p := p) 0 a
    have e' : (1 + (p : R) ^ 2 * a) ^ p = 1 := by rw [← ha, ← Units.val_pow_eq_pow_val, e, Units.val_one]
    rw [add_zero, e'] at hd
    have h0 : a * (1 + p * d) = 0 := reg_pow h _ _ (left_eq_add.1 hd)
    rw [(unit_one_add h d).mul_left_eq_zero] at h0
    exact Units.ext (by simp [ha, h0])
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p h.prime.ne_one
  have hq : ∀ x : U2 p R, x ^ m = 1 → x = 1 := by
    intro x hx
    obtain ⟨f, hf⟩ := ArtinSoluble.IsFiniteZpModule.exists_zpow x
    have hu : IsUnit (m : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd h.prime).2 hm
    have e : ∀ y : ℤ_[p], f (.ofAdd ((m : ℤ_[p]) * y)) = 1 := by
      refine fun y => congrFun (PadicInt.denseRange_natCast.equalizer
        ((map_continuous f).comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))) continuous_const (funext fun j => ?_)) y
      show f (.ofAdd ((m : ℤ_[p]) * (j : ℤ_[p]))) = 1
      rw [show (m : ℤ_[p]) * j = (m * j) • (1 : ℤ_[p]) by simp, ofAdd_nsmul, map_pow, hf, pow_mul, hx, one_pow]
    obtain ⟨u, hu⟩ := hu
    rw [← hf, show (1 : ℤ_[p]) = (m : ℤ_[p]) * ↑u⁻¹ by rw [← hu]; simp, e]
  have h1 : g ^ p ^ a = 1 := congrArg Subtype.val
    (hq ⟨g ^ p ^ a, pow_mem hg _⟩ (Subtype.ext (by simpa [← pow_mul] using he)))
  clear he hq
  induction a with
  | zero => simpa using h1
  | succ a ih =>
    exact ih (Nat.mul_pos (pow_pos h.prime.pos _) (Nat.pos_of_mul_pos_left hn)) (hp _ (pow_mem hg _) (by rw [← pow_mul, ← pow_succ]; exact h1))

theorem tors_finite [CompactSpace Rˣ] [TotallyDisconnectedSpace R] (h : Good p R) :
    {g : Rˣ | IsOfFinOrder g}.Finite := by
  have : Finite (Rˣ ⧸ U2 p R) := Subgroup.quotient_finite_of_isOpen _ (U2_open h)
  refine Set.Finite.of_finite_image (f := fun g => (g : Rˣ ⧸ U2 p R)) (Set.toFinite _) fun x hx y hy e => ?_
  exact inv_mul_eq_one.1 (U2_torsion h (QuotientGroup.eq.1 e) (hx.inv.mul hy))

theorem isFiniteZpModule_of_surjective_units [CompactSpace Rˣ] [TotallyDisconnectedSpace R] (h : Good p R) {Q : Type} [CommGroup Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (π : Rˣ →ₜ* Q) (hs : Function.Surjective π)
    (hk : ∀ g, IsOfFinOrder g → π g = 1) : ArtinSoluble.IsFiniteZpModule p Q := by
  classical
  have : Fact p.Prime := ⟨h.prime⟩
  have := isFiniteZpModule_unitSubgroup h
  have : Finite (Rˣ ⧸ U2 p R) := Subgroup.quotient_finite_of_isOpen _ (U2_open h)
  have := totallyDisconnectedSpace_units₃ (R := R)
  have : (U2 p R).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hom : IsOpenMap π := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := π)
    ((map_continuous π).isClosedMap.isQuotientMap (map_continuous π) hs)).isOpenMap
  refine ⟨h.prime, inferInstance, hs.compactSpace (map_continuous π), ?_, fun V x => ?_, ?_⟩
  · have : NonarchimedeanGroup Q := ⟨fun s hs' => by
      obtain ⟨t, ht, hto, h1⟩ := mem_nhds_iff.1 ((map_continuous π).tendsto' 1 1 (map_one π) hs')
      obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hto h1
      exact ⟨⟨W.toSubgroup.map π.toMonoidHom, hom _ W.isOpen'⟩, Set.image_subset_iff.2 fun x hx => ht (hW hx)⟩⟩
    infer_instance
  · obtain ⟨g, rfl⟩ := hs x
    obtain ⟨a, m, hm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := (U2 p R).index)
      Subgroup.FiniteIndex.index_ne_zero p h.prime.ne_one
    have hg : g ^ (p ^ a * m) ∈ U2 p R := hN ▸ (U2 p R).pow_index_mem g
    obtain ⟨f, hf⟩ := ArtinSoluble.IsFiniteZpModule.exists_zpow (⟨_, hg⟩ : U2 p R)
    obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd h.prime).2 hm
    let z : U2 p R := f (.ofAdd (↑u⁻¹ : ℤ_[p]))
    have hz : (z : Rˣ) ^ m = g ^ (p ^ a * m) := by
      have : z ^ m = ⟨_, hg⟩ := by
        rw [← hf, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← hu, Units.mul_inv]
      simpa using congrArg Subtype.val this
    have he : π (g ^ p ^ a) = π z := by
      have := hk (g ^ p ^ a * (z : Rˣ)⁻¹) (isOfFinOrder_iff_pow_eq_one.2
        ⟨m, Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p), by rw [mul_pow, inv_pow, hz, ← pow_mul]; simp⟩)
      rwa [map_mul, map_inv, mul_inv_eq_one] at this
    obtain ⟨n, hn⟩ := U2_pow_mem h (V.comap (π.toMonoidHom.comp (U2 p R).subtype)
      ((map_continuous π).comp continuous_subtype_val)) z
    refine ⟨a + n, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, he]
    simpa using hn
  · obtain ⟨t, ht⟩ := ArtinSoluble.IsFiniteZpModule.fg (p := p) (G := U2 p R)
    have := Fintype.ofFinite (Rˣ ⧸ U2 p R)
    let r : Finset Rˣ := t.image Subtype.val ∪ Finset.univ.image (Quotient.out : Rˣ ⧸ U2 p R → Rˣ)
    refine ⟨r.image π, ?_⟩
    rw [Finset.coe_image, show (π : Rˣ → Q) = π.toMonoidHom from rfl, ← MonoidHom.map_closure]
    refine hs.denseRange.dense_image (map_continuous π) fun g => ?_
    have h1 : ∀ z : U2 p R, (z : Rˣ) ∈ (Subgroup.closure (r : Set Rˣ)).topologicalClosure := by
      have hc : IsClosed {z : U2 p R | (z : Rˣ) ∈ (Subgroup.closure (r : Set Rˣ)).topologicalClosure} :=
        (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
      refine fun z => hc.closure_subset_iff.2 ?_ (ht z)
      refine (Subgroup.closure_le ((Subgroup.closure (r : Set Rˣ)).topologicalClosure.comap (U2 p R).subtype)).2
        fun y hy => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)
      simp only [r, Finset.coe_union, Finset.coe_image]
      exact Or.inl ⟨y, hy, rfl⟩
    have h2 := mul_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (k := (r : Set Rˣ))
      (show (g : Rˣ ⧸ U2 p R).out ∈ (r : Set Rˣ) by simp [r])))
      (h1 ⟨((g : Rˣ ⧸ U2 p R).out)⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩)
    rw [mul_inv_cancel_left] at h2
    exact h2

end ArtinGaloisProofs.GroupRingAugmentation₂
