import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology DoubleCoset

variable {G H B B' : Type} [Group G] [Group H]

namespace CurveGroupOperations

theorem conjugate_one (J : Subgroup G) : conjugate 1 J = J := by ext; simp

theorem conjugate_conjugate (x y : G) (J : Subgroup G) :
    conjugate x (conjugate y J) = conjugate (x * y) J := by
  ext; simp [mul_assoc]

theorem conjugate_of_mem {x : G} {J : Subgroup G} (hx : x ∈ J) : conjugate x J = J := by
  ext; rw [mem_conjugate, J.mul_mem_cancel_right hx, J.mul_mem_cancel_left (inv_mem hx)]

theorem conjugate_le {x : G} {J D : Subgroup G} (hx : x ∈ D) (h : J ≤ D) : conjugate x J ≤ D :=
  (Subgroup.comap_mono h).trans (conjugate_of_mem hx).le

theorem conjugate_bot (x : G) : conjugate x ⊥ = ⊥ := by
  ext; simp [mul_assoc, inv_mul_eq_one]

theorem conjugate_eq_map (x : G) (J : Subgroup G) :
    conjugate x J = J.map (MulAut.conj x).toMonoidHom := by
  ext; rw [Subgroup.mem_map_equiv]; simp

theorem conjugate_inf_ker (x : G) (J : Subgroup G) (π : G →* H) :
    conjugate x J ⊓ π.ker = conjugate x (J ⊓ π.ker) := by
  ext; simp [mul_assoc, inv_mul_eq_one]

theorem map_conjugate (f : G →* H) (x : G) (J : Subgroup G) :
    (conjugate x J).map f = conjugate (f x) (J.map f) := by
  simp only [conjugate_eq_map, Subgroup.map_map]
  congr 1; ext; simp

theorem map_inf_ker {Γ : Type} [Group Γ] (f : G →* H) (π : H →* Γ) (J : Subgroup G) :
    J.map f ⊓ π.ker = (J ⊓ (π.comp f).ker).map f :=
  SetLike.coe_injective (Set.image_inter_preimage f J π.ker).symm

theorem cusp_eq_iff {U : Subgroup G} {I : B → Subgroup G} {b b' : B} {d d' : G} :
    (b', doubleCoset d' U (I b')) = (b, doubleCoset d U (I b)) ↔
      b' = b ∧ d' ∈ doubleCoset d U (I b) := by
  rw [Prod.mk.injEq]
  refine and_congr_right ?_
  rintro rfl
  exact ⟨fun h => h ▸ mem_doubleCoset_self _ _ _, doubleCoset_eq_of_mem⟩

theorem ncard_range_congr {X Y Z : Type} {f : X → Y} {g : X → Z} (h : ∀ x y, f x = f y ↔ g x = g y) :
    (Set.range f).ncard = (Set.range g).ncard :=
  Nat.card_congr <| (Setoid.quotientKerEquivRange f).symm.trans <|
    (Quotient.congrRight h).trans (Setoid.quotientKerEquivRange g)

theorem ncard_cusps_congr {U D : Subgroup G} {I : B → Subgroup G} {U' D' : Subgroup H}
    {I' : B' → Subgroup H} (β : B' → B) (θ : B' → H → G) (hmem : ∀ i, ∀ d ∈ D', θ i d ∈ D)
    (hiff : ∀ i i', ∀ d ∈ D', ∀ d' ∈ D', (β i' = β i ∧ θ i' d' ∈ doubleCoset (θ i d) U (I (β i))) ↔
      i' = i ∧ d' ∈ doubleCoset d U' (I' i))
    (hsurj : ∀ b, ∀ y ∈ D, ∃ i, ∃ d ∈ D', b = β i ∧ y ∈ doubleCoset (θ i d) U (I (β i))) :
    (cusps U D I).ncard = (cusps U' D' I').ncard := by
  have h : cusps U D I =
      Set.range fun c : B' × D' => (β c.1, doubleCoset (θ c.1 c.2) U (I (β c.1))) := by
    refine Set.Subset.antisymm ?_ (Set.range_subset_iff.2 fun c => ⟨_, hmem _ _ c.2.2, rfl⟩)
    rintro ⟨b, s⟩ ⟨y, hy, rfl : s = doubleCoset y U (I b)⟩
    obtain ⟨i, d, hd, h⟩ := hsurj b y hy
    exact ⟨(i, ⟨d, hd⟩), (cusp_eq_iff.2 h).symm⟩
  have h' : cusps U' D' I' = Set.range fun c : B' × D' => (c.1, doubleCoset c.2.1 U' (I' c.1)) :=
    Set.Subset.antisymm (fun c ⟨d, hd, h⟩ => ⟨(c.1, ⟨d, hd⟩), Prod.ext rfl h.symm⟩)
      (Set.range_subset_iff.2 fun c => ⟨_, c.2.2, rfl⟩)
  rw [h, h']
  exact ncard_range_congr fun c c' => by rw [cusp_eq_iff, cusp_eq_iff, hiff _ _ _ c'.2.2 _ c.2.2]

def doubleCosets (U D J : Subgroup G) : Set (Set G) := {s | ∃ d ∈ D, s = doubleCoset d U J}

theorem finite_doubleCosets {U D : Subgroup G} (h : U.relIndex D ≠ 0) (J : Subgroup G) :
    (doubleCosets U D J).Finite := by
  have : (U.subgroupOf D).FiniteIndex := ⟨h⟩
  refine (Set.finite_range fun c : D ⧸ U.subgroupOf D => doubleCoset (c.out : G)⁻¹ U J).subset ?_
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf D) ⟨d, hd⟩⁻¹
  exact ⟨((⟨d, hd⟩⁻¹ : D) : D ⧸ U.subgroupOf D), doubleCoset_eq_of_mem <|
    mem_doubleCoset.2 ⟨u.1.1⁻¹, U.inv_mem u.2, 1, J.one_mem, by rw [hu]; simp⟩⟩

theorem ncard_doubleCosets_bot (U D : Subgroup G) : (doubleCosets U D ⊥).ncard = U.relIndex D := by
  have h : doubleCosets U D ⊥ = Set.range fun d : D => doubleCoset (d : G)⁻¹ U (⊥ : Subgroup G) :=
    Set.Subset.antisymm (fun s ⟨d, hd, h⟩ => ⟨⟨d, hd⟩⁻¹, by simp [h]⟩)
      (Set.range_subset_iff.2 fun d => ⟨_, inv_mem d.2, rfl⟩)
  rw [h, ncard_range_congr (g := fun d : D => (d : D ⧸ U.subgroupOf D)),
    QuotientGroup.mk_surjective.range_eq, Set.ncard_univ]
  · rfl
  intro x y
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine ⟨fun h => ?_, fun h =>
    doubleCoset_eq_of_mem (mem_doubleCoset.2 ⟨_, h, 1, Subgroup.one_mem _, by simp⟩)⟩
  obtain ⟨u, hu, z, rfl : z = 1, h⟩ := mem_doubleCoset.1 (h ▸ mem_doubleCoset_self U ⊥ (x : G)⁻¹)
  simpa [h] using hu

theorem ncard_cusps_eq_sum [Fintype B] {U D : Subgroup G} (h : U.relIndex D ≠ 0)
    (I : B → Subgroup G) : (cusps U D I).ncard = ∑ b, (doubleCosets U D (I b)).ncard := by
  have := fun b => (finite_doubleCosets h (I b)).to_subtype
  exact (Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun b s =>
    s ∈ doubleCosets U D (I b))).trans (Nat.card_sigma (β := fun b => doubleCosets U D (I b)))

structure Represents (K D : Subgroup G) (I : B → Subgroup G) (β : B' → B) (x : B' → G) : Prop where
  mem : ∀ i, x i ∈ D
  surj : ∀ b, ∀ y ∈ D, ∃ i, β i = b ∧ ∃ k ∈ K, ∃ z ∈ I b, y = k * x i * z
  inj : ∀ i i', β i' = β i → ∀ k ∈ K, ∀ z ∈ I (β i), x i' = k * x i * z → i' = i

theorem Represents.surj_comap {j : H →* G} {D : Subgroup G} {I : B → Subgroup G} {β : B' → B}
    {x : B' → G} (h : Represents j.range D I β x) (hI : ∀ b, I b ≤ D) (b : B) {y : G} (hy : y ∈ D) :
    ∃ i, β i = b ∧ ∃ d ∈ D.comap j, ∃ z ∈ I b, y = j d * x i * z := by
  obtain ⟨i, hi, _, ⟨d, rfl⟩, z, hz, rfl⟩ := h.surj b y hy
  rw [D.mul_mem_cancel_right (hI b hz), D.mul_mem_cancel_right (h.mem i)] at hy
  exact ⟨i, hi, d, hy, z, hz, rfl⟩

theorem represents_equiv {D : Subgroup G} (I : B → Subgroup G) (β : B' ≃ B) {x : B' → G}
    (hx : ∀ i, x i ∈ D) : Represents (MonoidHom.id G).range D I β x :=
  ⟨hx, fun b y _ => ⟨β.symm b, by simp, y * (x (β.symm b))⁻¹, ⟨_, rfl⟩, 1, one_mem _, by simp⟩,
    fun _ _ h _ _ _ _ _ => β.injective h⟩

def twist (x : G) (j : H →* G) : H →* G := (MulAut.conj x⁻¹).toMonoidHom.comp j

@[simp] theorem twist_apply (x : G) (j : H →* G) (h : H) : twist x j h = x⁻¹ * j h * x := by
  simp [twist]

variable [TopologicalSpace G] [TopologicalSpace H]

section Homs
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem indicator_comp_mem_homs {f : G →* H} (hf : Continuous f) {U : Subgroup H} {S : Set G}
    {T : Set H} (D : Subgroup G) (hS : S.MapsTo f T) {φ : H → A} (h : φ ∈ homs A U T) :
    (D : Set G).indicator (φ ∘ f) ∈ homs A (U.comap f ⊓ D) S := by
  refine ⟨(h.1.comp hf.continuousOn fun _ hx => hx.1).congr fun x hx => Set.indicator_of_mem hx.2 _,
    fun x hx y hy => ?_, fun x hx => Set.indicator_apply_eq_zero.2 fun hD =>
      h.2.2.1 _ fun hU => hx ⟨hU, hD⟩,
    fun x hx => Set.indicator_apply_eq_zero.2 fun _ => h.2.2.2 _ (hS hx)⟩
  have hxD : x ∈ D := hx.2
  have hyD : y ∈ D := hy.2
  simpa [hxD, hyD, mul_mem hxD hyD] using h.2.1 _ hx.1 _ hy.1

omit [TopologicalSpace G] in
theorem eq_zero_of_indicator_comp {f : G →* H} {U : Subgroup H} {T : Set H} {D : Subgroup G}
    (hU : U ≤ D.map f) {φ : H → A} (h : φ ∈ homs A U T) (h0 : (D : Set G).indicator (φ ∘ f) = 0) :
    φ = 0 := by
  funext y
  by_cases hy : y ∈ U
  · obtain ⟨x, hx, rfl⟩ := hU hy
    exact (Set.indicator_of_mem hx (φ ∘ f)).symm.trans (congrFun h0 x)
  · exact h.2.2.1 y hy

theorem extend_eq_zero {X Y Z : Type} [Zero Z] {j : X → Y} (hj : j.Injective) {φ : X → Z} {y : Y}
    (h : ∀ x, j x = y → φ x = 0) : j.extend φ 0 y = 0 := by
  by_cases hy : ∃ x, j x = y
  · obtain ⟨x, rfl⟩ := hy
    exact (hj.extend_apply _ _ _).trans (h x rfl)
  · exact Function.extend_apply' _ _ _ hy

theorem extend_mem_homs {j : H →* G} (hj : IsEmbedding j) {U : Subgroup H} {S : Set G} {T : Set H}
    (hS : j ⁻¹' S ⊆ T) {φ : H → A} (h : φ ∈ homs A U T) :
    Function.extend j φ 0 ∈ homs A (U.map j) S := by
  refine ⟨?_, ?_, fun y hy => extend_eq_zero hj.injective fun x hx =>
    h.2.2.1 x fun hU => hy ⟨x, hU, hx⟩, fun y hy => extend_eq_zero hj.injective fun x hx =>
      h.2.2.2 x (hS (by rwa [← hx] at hy))⟩
  · rw [Subgroup.coe_map, hj.isInducing.continuousOn_image_iff, Function.extend_comp hj.injective]
    exact h.1
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [← map_mul, hj.injective.extend_apply] using h.2.1 x hx y hy

theorem apply_one_of_mem_homs {U : Subgroup G} {S : Set G} {φ : G → A} (h : φ ∈ homs A U S) :
    φ 1 = 0 := by
  simpa using h.2.1 1 U.one_mem 1 U.one_mem

end Homs

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem isClosed_conjugate (x : G) {J : Subgroup G} (h : IsClosed (J : Set G)) :
    IsClosed (conjugate x J : Set G) :=
  h.preimage (IsTopologicalGroup.continuous_conj x⁻¹)

omit [IsTopologicalGroup H] in
theorem isOpenEmbedding_twist (x : G) {j : H →* G} (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (twist x j) :=
  ((Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x⁻¹⁻¹)).isOpenEmbedding.comp hj

theorem isOpenIn_iff {U D : Subgroup G} : IsOpenIn U D ↔ U ≤ D ∧ ∀ᶠ x in 𝓝 1, x ∈ D → x ∈ U := by
  have h : (U.subgroupOf D : Set D) ∈ 𝓝 1 ↔ ∀ᶠ x in 𝓝 1, x ∈ D → x ∈ U :=
    (eventually_nhds_subtype_iff (D : Set G) (1 : D) (· ∈ U)).trans eventually_nhdsWithin_iff
  exact ⟨fun hU => ⟨hU.le, h.1 (hU.isOpen.mem_nhds (one_mem _))⟩,
    fun hU => ⟨hU.1, Subgroup.isOpen_of_mem_nhds _ (h.2 hU.2)⟩⟩

theorem relIndex_ne_zero {U D : Subgroup G} (hD : IsCompact (D : Set G))
    (h : IsOpen (U.subgroupOf D : Set D)) : U.relIndex D ≠ 0 := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have := Subgroup.quotient_finite_of_isOpen _ h
  exact Subgroup.index_ne_zero_of_finite

theorem isOpenIn_comap {f : G →* H} (hf : Continuous f) {U : Subgroup H} {D : Subgroup G}
    (h : IsOpenIn U (D.map f)) : IsOpenIn (U.comap f ⊓ D) D :=
  isOpenIn_iff.2 ⟨inf_le_right, ((hf.tendsto' 1 1 f.map_one).eventually (isOpenIn_iff.1 h).2).mono
    fun x hx hD => ⟨hx ⟨x, hD, rfl⟩, hD⟩⟩

theorem isOpenIn_map {j : H →* G} (hj : IsOpenEmbedding j) {U : Subgroup H} {D : Subgroup G}
    (h : IsOpenIn U (D.comap j)) : IsOpenIn (U.map j) D := by
  refine isOpenIn_iff.2 ⟨Subgroup.map_le_iff_le_comap.2 h.le, ?_⟩
  rw [← j.map_one, ← hj.map_nhds_eq, eventually_map]
  exact (isOpenIn_iff.1 h).2.mono fun x hx hD => ⟨x, hx hD, rfl⟩

theorem procyclicClosure_comap {j : H →* G} (hj : IsOpenEmbedding j) (y : G) :
    ∃ z, (Subgroup.zpowers y).topologicalClosure.comap j = (Subgroup.zpowers z).topologicalClosure := by
  have : IsCyclic ((Subgroup.zpowers y).comap j) :=
    isCyclic_of_injective (j.subgroupComap _) fun a b h =>
      Subtype.ext (hj.injective (congrArg Subtype.val h))
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).1 this
  exact ⟨z, hz ▸ SetLike.coe_injective
    (hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous _)⟩

open Pointwise in
theorem eventually_lift_mem {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] {π : G →* Γ}
    (hπ : Continuous π) {N K : Subgroup G} (hN : IsCompact (N : Set G)) (hK : IsOpen (K : Set G)) :
    ∀ᶠ σ in 𝓝 1, (∃ e ∈ N, π e = σ) → ∃ e ∈ N ⊓ K, π e = σ := by
  have hc := ((hN.diff (hK.mul_right (t := (N ⊓ π.ker : Subgroup G)))).image hπ).isClosed
  filter_upwards [hc.compl_mem_nhds (x := 1) fun ⟨e, he, h⟩ =>
    he.2 ⟨1, K.one_mem, e, ⟨he.1, h⟩, one_mul e⟩] with σ hσ ⟨e, he, h⟩
  obtain ⟨k, hk, z, ⟨hz, hz1 : π z = 1⟩, rfl⟩ : e ∈ (K : Set G) * (N ⊓ π.ker : Subgroup G) :=
    not_not.1 fun hn => hσ ⟨e, ⟨he, hn⟩, h⟩
  exact ⟨k, ⟨(N.mul_mem_cancel_right hz).1 he, hk⟩, by simpa [hz1] using h⟩

end CurveGroupOperations

open CurveGroupOperations

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {m : ℤ}

namespace IsCurveGroup
variable {D : Subgroup G} {I : B → Subgroup G}

theorem map [CompactSpace G] [T2Space H] (h : IsCurveGroup D I m) {f : G →* H} (hf : Continuous f) :
    IsCurveGroup (D.map f) (fun b => (I b).map f) m := by
  have hcoset (U : Subgroup H) (b : B) {d d' : G} (hd : d ∈ D) (hd' : d' ∈ D) :
      f d' ∈ doubleCoset (f d) U ((I b).map f) ↔
        d' ∈ doubleCoset d (U.comap f ⊓ D : Subgroup G) (I b) := by
    rw [mem_doubleCoset, mem_doubleCoset]
    constructor
    · rintro ⟨u, hu, _, ⟨z, hz, rfl⟩, e⟩
      exact ⟨d' * z⁻¹ * d⁻¹, ⟨by simpa [e] using hu,
        D.mul_mem (mul_mem hd' (inv_mem (h.le b hz))) (inv_mem hd)⟩, z, hz, by simp⟩
    · rintro ⟨u, hu, z, hz, rfl⟩
      exact ⟨f u, hu.1, f z, ⟨z, hz, rfl⟩, by simp⟩
  have hconj {b : B} {d y : G} (hy : y ∈ conjugate d (I b)) : f y ∈ conjugate (f d) ((I b).map f) :=
    map_conjugate f d (I b) ▸ Subgroup.mem_map_of_mem f hy
  refine ⟨fun b => Subgroup.map_mono (h.le b), fun b => ?_, fun U hU => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h.procyclicClosure b
    refine ⟨f y, ?_⟩
    rw [hy, ← f.map_zpowers]
    exact SetLike.coe_injective (hf.isClosedMap.closure_image_eq_of_continuous hf _).symm
  · obtain ⟨γ, hγ, hrank⟩ := h.hurwitz _ (isOpenIn_comap hf hU)
    refine ⟨γ, ?_, fun ℓ _ => le_trans ?_ (hrank ℓ)⟩
    · rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap] at hγ
      rw [← hγ]
      congr 2
      refine ncard_cusps_congr id (fun _ => f) (fun _ _ => Subgroup.mem_map_of_mem f)
        (fun b _ d hd d' hd' => and_congr_right' (hcoset U b hd hd')) ?_
      rintro b _ ⟨d, hd, rfl⟩
      exact ⟨b, d, hd, rfl, mem_doubleCoset_self _ _ _⟩
    · let T : (H → ZMod ℓ) →ₗ[ZMod ℓ] G → ZMod ℓ :=
        { toFun φ := (D : Set G).indicator (φ ∘ f)
          map_add' φ ψ := Set.indicator_add' _ (φ ∘ f) (ψ ∘ f)
          map_smul' c φ := Set.indicator_const_smul _ c (φ ∘ f) }
      have hS : (conjugates D I).MapsTo f (conjugates (D.map f) fun b => (I b).map f) :=
        fun y ⟨b, d, hd, hy⟩ => ⟨b, f d, ⟨d, hd, rfl⟩, hconj hy⟩
      refine LinearMap.rank_le_of_injective
        (T.restrict fun φ hφ => indicator_comp_mem_homs hf D hS hφ) ?_
      exact (injective_iff_map_eq_zero _).2 fun φ hφ =>
        Subtype.ext (eq_zero_of_indicator_comp hU.le φ.2 (congrArg Subtype.val hφ))
  · rintro U hU n _ φ hφ b _ ⟨d, hd, rfl⟩ hv y hy
    rw [← map_conjugate] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine (Set.indicator_of_mem (s := D) (conjugate_le hd (h.le b) hy) (φ ∘ f)).symm.trans <|
      h.residue _ (isOpenIn_comap hf hU) n _ (indicator_comp_mem_homs hf D (Set.mapsTo_empty _ _) hφ)
        b d hd (fun b' d' hd' hne z hz => ?_) y hy
    exact Set.indicator_apply_eq_zero.2 fun _ =>
      hv b' (f d') ⟨d', hd', rfl⟩ (by rwa [hcoset U b hd hd']) _ (hconj hz)

theorem comap (h : IsCurveGroup D I m) {j : H →* G} (hj : IsOpenEmbedding j) {β : B' → B} {x : B' → G}
    (hx : Represents j.range D I β x) :
    IsCurveGroup (D.comap j) (fun i => (conjugate (x i) (I (β i))).comap j)
      (j.range.relIndex D * m) := by
  have hcoset (U : Subgroup H) (i i' : B') (d d' : H) :
      (β i' = β i ∧ j d' * x i' ∈ doubleCoset (j d * x i) (U.map j) (I (β i))) ↔
        i' = i ∧ d' ∈ doubleCoset d U ((conjugate (x i) (I (β i))).comap j) := by
    rw [mem_doubleCoset, mem_doubleCoset]
    constructor
    · rintro ⟨hi, _, ⟨u, hu, rfl⟩, z, hz, e⟩
      obtain rfl := hx.inj i i' hi _ ⟨d'⁻¹ * u * d, rfl⟩ z hz
        (by simp [eq_inv_mul_of_mul_eq e, mul_assoc])
      exact ⟨rfl, u, hu, (u * d)⁻¹ * d', by simpa [mul_assoc, e] using hz, by group⟩
    · rintro ⟨rfl, u, hu, z, hz, rfl⟩
      exact ⟨rfl, j u, ⟨u, hu, rfl⟩, _, mem_conjugate.1 hz, by simp [mul_assoc]⟩
  have hconj {i : B'} {d y : H} {z : G} (hz : z ∈ I (β i))
      (hy : j y ∈ conjugate (j d * x i * z) (I (β i))) :
      y ∈ conjugate d ((conjugate (x i) (I (β i))).comap j) := by
    rw [← conjugate_conjugate, conjugate_of_mem hz] at hy
    simpa [mul_assoc] using hy
  refine ⟨fun i => Subgroup.comap_mono (conjugate_le (hx.mem i) (h.le _)), fun i => ?_,
    fun U hU => ?_, fun U hU n _ φ hφ i d hd hv y hy => ?_⟩
  · obtain ⟨y, hy⟩ := h.procyclicClosure (β i)
    rw [hy]
    exact procyclicClosure_comap (isOpenEmbedding_twist (x i) hj) y
  · obtain ⟨γ, hγ, hrank⟩ := h.hurwitz _ (isOpenIn_map hj hU)
    refine ⟨γ, ?_, fun ℓ _ => le_trans ?_ (hrank ℓ)⟩
    · rw [← Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono hU.le) (D.map_comap_le j),
        Subgroup.relIndex_map_map_of_injective _ _ hj.injective, Subgroup.map_comap_eq,
        Subgroup.inf_relIndex_right, Nat.cast_mul, mul_assoc] at hγ
      rw [← hγ]
      congr 2
      refine (ncard_cusps_congr β (fun i d => j d * x i) (fun i d hd => D.mul_mem hd (hx.mem i))
        (fun i i' d _ d' _ => hcoset U i i' d d') fun b y hy => ?_).symm
      obtain ⟨i, rfl, d, hd, z, hz, rfl⟩ := hx.surj_comap h.le b hy
      exact ⟨i, d, hd, rfl, mem_doubleCoset.2 ⟨1, Subgroup.one_mem _, z, hz, by simp⟩⟩
    · have hS : j ⁻¹' conjugates D I ⊆
          conjugates (D.comap j) fun i => (conjugate (x i) (I (β i))).comap j := by
        rintro w ⟨b, y, hy, hw⟩
        obtain ⟨i, rfl, d, hd, z, hz, rfl⟩ := hx.surj_comap h.le b hy
        exact ⟨i, d, hd, hconj hz hw⟩
      refine LinearMap.rank_le_of_injective ((Function.ExtendByZero.linearMap (ZMod ℓ) j).restrict
        fun φ hφ => extend_mem_homs hj.isEmbedding hS hφ) fun φ ψ e => ?_
      exact Subtype.ext (Function.extend_injective hj.injective 0 (congrArg Subtype.val e))
  · rw [← hj.injective.extend_apply φ 0]
    refine h.residue _ (isOpenIn_map hj hU) n _ (extend_mem_homs hj.isEmbedding subset_rfl hφ) (β i)
      (j d * x i) (D.mul_mem hd (hx.mem i)) (fun b y' hy' hne w hw => ?_) _
      (by simpa [mul_assoc] using hy)
    obtain ⟨i', rfl, d', hd', z, hz, rfl⟩ := hx.surj_comap h.le b hy'
    refine extend_eq_zero hj.injective ?_
    rintro w rfl
    refine hv i' d' hd' (fun e => hne ?_) w (hconj hz hw)
    obtain ⟨hi, e⟩ := (hcoset U i i' d d').2 e
    rw [← doubleCoset_eq_of_mem e]
    exact ⟨hi, mem_doubleCoset.2 ⟨1, Subgroup.one_mem _, z, hi ▸ hz, by simp⟩⟩

theorem conj [CompactSpace G] [T2Space G] (h : IsCurveGroup D I m) (x : G) :
    IsCurveGroup (conjugate x D) (fun b => conjugate x (I b)) m := by
  simp only [conjugate_eq_map]
  exact h.map (IsTopologicalGroup.continuous_conj x)

theorem reindex_conj (h : IsCurveGroup D I m) (β : B' ≃ B) {I' : B' → Subgroup G}
    (hI : ∀ i, ∃ x ∈ D, I' i = conjugate x (I (β i))) : IsCurveGroup D I' m := by
  choose x hx hI using hI
  have := h.comap (j := .id G) .id (represents_equiv I β hx)
  rw [MonoidHom.range_eq_top.2 Function.surjective_id] at this
  simpa [← hI] using this

theorem reindex (h : IsCurveGroup D I m) (β : B' ≃ B) {I' : B' → Subgroup G}
    (hI : ∀ i, I' i = I (β i)) : IsCurveGroup D I' m :=
  h.reindex_conj β fun i => ⟨1, D.one_mem, by rw [conjugate_one, hI]⟩

theorem drop [Finite B] (h : IsCurveGroup D I m) (hD : IsCompact (D : Set G)) (β : B' ↪ B)
    (hI : ∀ b ∉ Set.range β, I b = ⊥) :
    IsCurveGroup D (fun i => I (β i)) (m - Nat.card B + Nat.card B') := by
  have hcases {b : B} {d y : G} (hy : y ∈ conjugate d (I b)) : b ∈ Set.range β ∨ y = 1 :=
    or_iff_not_imp_left.2 fun hb => by rwa [hI b hb, conjugate_bot] at hy
  refine ⟨fun _ => h.le _, fun _ => h.procyclicClosure _, fun U hU => ?_, fun U hU n _ φ hφ i d hd hv => ?_⟩
  · obtain ⟨γ, hγ, hrank⟩ := h.hurwitz U hU
    refine ⟨γ, ?_, fun ℓ _ => le_trans (Submodule.rank_mono fun φ hφ => ?_) (hrank ℓ)⟩
    · have := Fintype.ofFinite B
      have := Fintype.ofInjective β β.injective
      rw [ncard_cusps_eq_sum (relIndex_ne_zero hD hU.isOpen), Nat.cast_sum] at hγ ⊢
      have hsum := Fintype.sum_of_injective β β.injective _
        (fun b => ((doubleCosets U D (I b)).ncard : ℤ) - U.relIndex D)
        (fun b hb => by rw [hI b hb, ncard_doubleCosets_bot, sub_self]) fun _ => rfl
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card] at hsum
      linear_combination hγ + hsum
    · refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun y ⟨b, d, hd, hy⟩ => ?_⟩
      obtain ⟨i, rfl⟩ | rfl := hcases hy
      exacts [hφ.2.2.2 y ⟨i, d, hd, hy⟩, apply_one_of_mem_homs hφ]
  · refine h.residue U hU n φ hφ (β i) d hd fun b d' hd' hne y hy => ?_
    obtain ⟨i', rfl⟩ | rfl := hcases hy
    exacts [hv i' d' hd' (by rwa [← β.injective.eq_iff]) y hy, apply_one_of_mem_homs hφ]

end IsCurveGroup

namespace IsComponent
variable {q : ℕ} [Fact q.Prime] {π : G →* LocalGalois q} {N : Subgroup G} {M : B → Subgroup G}

theorem map [CompactSpace G] [T2Space H] {f : G →* H} {π : H →* LocalGalois q}
    (h : IsComponent (π.comp f) N M m) (hf : Continuous f) :
    IsComponent π (N.map f) (fun b => (M b).map f) m where
  isClosed := hf.isClosedMap _ h.isClosed
  isClosed_flag b := hf.isClosedMap _ (h.isClosed_flag b)
  curve := by simpa only [map_inf_ker] using h.curve.map hf
  lifts := h.lifts.mono fun _ ⟨e, he, hσ⟩ => ⟨f e, ⟨e, he, rfl⟩, hσ⟩
  lifts_flag b := (h.lifts_flag b).mono fun _ ⟨e, he, hσ⟩ => ⟨f e, ⟨⟨e, he.1, rfl⟩, e, he.2, rfl⟩, hσ⟩
  inertia := h.inertia.mono fun σ hσ hi => by
    obtain ⟨e, he, hσ, hc⟩ := hσ hi
    refine ⟨f e, ⟨e, he, rfl⟩, hσ, ?_⟩
    rintro _ ⟨⟨d, hd, rfl⟩, hd1⟩
    exact (hc d ⟨hd, hd1⟩).map f
  frobenius := by
    rintro U hU _ ⟨e, he, rfl⟩ Q hQ hres ℓ _ φ hφ hinv
    rw [map_inf_ker] at hU
    refine eq_zero_of_indicator_comp hU.le hφ (h.frobenius _ (isOpenIn_comap hf hU) e he Q hQ hres ℓ _
      (indicator_comp_mem_homs hf _ (Set.mapsTo_empty _ _) hφ) fun x => ?_)
    refine Set.indicator_eq_indicator ?_ (by simpa using hinv (f x))
    simp [N.mul_mem_cancel_right (N.inv_mem he), N.mul_mem_cancel_left he]

theorem conj [CompactSpace G] [T2Space G] (h : IsComponent π N M m) {x : G} (hx : x ∈ π.ker) :
    IsComponent π (conjugate x N) (fun b => conjugate x (M b)) m := by
  have e : π.comp (MulAut.conj x).toMonoidHom = π := MonoidHom.ext fun y => by simp [π.mem_ker.1 hx]
  simp only [conjugate_eq_map]
  exact map (by rwa [e]) (IsTopologicalGroup.continuous_conj x)

theorem lifts_conjugate (h : IsComponent π N M m) (b : B) {x : G} (hx : x ∈ N ⊓ π.ker) :
    ∀ᶠ σ in 𝓝 1, ∃ e ∈ N ⊓ conjugate x (M b), π e = σ :=
  (h.lifts_flag b).mono fun _ ⟨e, he, hσ⟩ =>
    ⟨x * e * x⁻¹, ⟨N.mul_mem (N.mul_mem hx.1 he.1) (N.inv_mem hx.1), by simpa [mul_assoc] using he.2⟩,
      by simp [π.mem_ker.1 hx.2, hσ]⟩

theorem reindex_conj (h : IsComponent π N M m) (β : B' ≃ B) {M' : B' → Subgroup G}
    (hM : ∀ i, ∃ x ∈ N ⊓ π.ker, M' i = conjugate x (M (β i))) : IsComponent π N M' m := by
  choose x hx hM using hM
  exact { h with
    isClosed_flag i := hM i ▸ isClosed_conjugate _ (h.isClosed_flag _)
    curve := h.curve.reindex_conj β fun i => ⟨x i, hx i, by rw [hM, conjugate_inf_ker]⟩
    lifts_flag i := hM i ▸ h.lifts_conjugate _ (hx i) }

theorem reindex (h : IsComponent π N M m) (β : B' ≃ B) {M' : B' → Subgroup G}
    (hM : ∀ i, M' i = M (β i)) : IsComponent π N M' m :=
  h.reindex_conj β fun i => ⟨1, one_mem _, by rw [conjugate_one, hM]⟩

theorem congr_near (h : IsComponent π N M m) {M' : B → Subgroup G}
    (hc : ∀ b, IsClosed (M' b : Set G))
    (hM : ∀ b, ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → (e ∈ M' b ↔ e ∈ M b)) : IsComponent π N M' m :=
  { h with
    isClosed_flag := hc
    curve := h.curve.reindex (.refl B) fun b =>
      Subgroup.ext fun e => and_congr_left ((hM b).self_of_nhds e)
    lifts_flag b := by
      filter_upwards [h.lifts_flag b, hM b] with σ ⟨e, he, hσ⟩ hiff
      exact ⟨e, ⟨he.1, (hiff e hσ).2 he.2⟩, hσ⟩ }

theorem isCompact_geometric [CompactSpace G] (h : IsComponent π N M m) (hπ : Continuous π) :
    IsCompact ((N ⊓ π.ker : Subgroup G) : Set G) :=
  (h.isClosed.inter ((isClosed_singleton (x := 1)).preimage hπ)).isCompact

theorem drop [CompactSpace G] [Finite B] (h : IsComponent π N M m) (hπ : Continuous π) (β : B' ↪ B)
    (hM : ∀ b ∉ Set.range β, M b ⊓ π.ker = ⊥) :
    IsComponent π N (fun i => M (β i)) (m - Nat.card B + Nat.card B') :=
  { h with
    isClosed_flag _ := h.isClosed_flag _
    curve := h.curve.drop (h.isCompact_geometric hπ) β hM
    lifts_flag _ := h.lifts_flag _ }

theorem comap [CompactSpace G] [T2Space G] (h : IsComponent π N M m) (hπ : Continuous π) {j : H →* G}
    (hj : IsOpenEmbedding j) {β : B' → B} {x : B' → G}
    (hx : Represents j.range (N ⊓ π.ker) (fun b => M b ⊓ π.ker) β x) :
    IsComponent (π.comp j) (N.comap j) (fun i => (conjugate (x i) (M (β i))).comap j)
      (j.range.relIndex (N ⊓ π.ker) * m) := by
  have hlift (J : Subgroup G) (hJ : IsClosed (J : Set G)) :
      ∀ᶠ σ in 𝓝 1, (∃ e ∈ J, π e = σ) → ∃ e ∈ J.comap j, π.comp j e = σ := by
    filter_upwards [eventually_lift_mem (K := j.range) hπ hJ.isCompact hj.isOpen_range] with σ hσ he
    obtain ⟨_, ⟨he, e, rfl⟩, hσ⟩ := hσ he
    exact ⟨e, he, hσ⟩
  have hclosed (i : B') := isClosed_conjugate (x i) (h.isClosed_flag (β i))
  refine ⟨h.isClosed.preimage hj.continuous, fun i => (hclosed i).preimage hj.continuous, ?_,
    h.lifts.mp (hlift N h.isClosed),
    fun i => (h.lifts_conjugate (β i) (hx.mem i)).mp (hlift _ (h.isClosed.inter (hclosed i))), ?_, ?_⟩
  · simpa only [← conjugate_inf_ker, Subgroup.comap_inf, MonoidHom.comap_ker] using h.curve.comap hj hx
  · filter_upwards [h.inertia, hlift (N ⊓ .centralizer (N ⊓ π.ker : Subgroup G))
      (h.isClosed.inter (Set.isClosed_centralizer _))] with σ hσ hl hi
    obtain ⟨e, he, hσ, hc⟩ := hσ hi
    obtain ⟨e, he, hσ⟩ := hl ⟨e, ⟨he, fun d hd => (hc d hd).symm⟩, hσ⟩
    exact ⟨e, he.1, hσ, fun d hd => Commute.of_map hj.injective (he.2 (j d) hd).symm⟩
  · intro U hU e he Q hQ hres ℓ _ φ hφ hinv
    rw [← Function.extend_comp hj.injective φ 0,
      h.frobenius _ (isOpenIn_map (D := N ⊓ π.ker) hj hU) (j e) he Q hQ hres ℓ _
        (extend_mem_homs hj.isEmbedding subset_rfl hφ) fun y => ?_]
    · rfl
    by_cases hy : ∃ w, j w = y
    · obtain ⟨w, rfl⟩ := hy
      simp only [← map_inv, ← map_mul, hj.injective.extend_apply, hinv]
    · rw [Function.extend_apply' _ _ _ hy]
      exact Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hy ⟨e⁻¹ * w * e, by simp [hw, mul_assoc]⟩

end IsComponent

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
