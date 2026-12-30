import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris.Potentials

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
open Module CurveGroupOperations DoubleCoset

variable {G B L A : Type} [Group G] [Field A]

theorem finrank_le_add {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {K : Submodule A M} (K' : Submodule A M) [FiniteDimensional A N] [FiniteDimensional A K']
    (r : K →ₗ[A] N) (h : ∀ f, r f = 0 → f.1 ∈ K') :
    FiniteDimensional A K ∧ finrank A K ≤ finrank A N + finrank A K' := by
  have : Module.rank A K ≤ (finrank A N + finrank A K' : ℕ) := by
    rw [← r.rank_range_add_rank_ker, Nat.cast_add, finrank_eq_rank, finrank_eq_rank]
    exact add_le_add (Submodule.rank_le _) (LinearMap.rank_le_of_injective
      (K.subtype.restrict (p := LinearMap.ker r) h) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun x : K' => x.1) e)))
  exact ⟨finite_of_rank_le this, finrank_le_of_rank_le this⟩

def Kills (f : G → A) (J : Subgroup G) : Prop := ∀ y ∈ J, f y = 0

theorem kills_conjugate {f : G → A} {x : G} {J : Subgroup G} :
    Kills f (conjugate x J) ↔ ∀ z ∈ J, f (x * z * x⁻¹) = 0 := by
  rw [conjugate_eq_map]
  exact Set.forall_mem_image

def restriction (x : G) (D : Subgroup G) : (G → A) →ₗ[A] G → A where
  toFun f := (D : Set G).indicator fun z => f (x * z * x⁻¹)
  map_add' _ _ := Set.indicator_add' _ _ _
  map_smul' c _ := Set.indicator_const_smul _ c _

theorem restriction_apply (x : G) {D : Subgroup G} (f : G → A) {z : G} (hz : z ∈ D) :
    restriction x D f z = f (x * z * x⁻¹) :=
  Set.indicator_of_mem hz fun z => f (x * z * x⁻¹)

theorem kills_restriction {f : G → A} {x : G} {J D : Subgroup G} (h : J ≤ D) :
    Kills (restriction x D f) J ↔ Kills f (conjugate x J) := by
  rw [kills_conjugate]
  exact forall₂_congr fun z hz => by rw [restriction_apply x f (h hz)]

variable [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalRing A] {U P : Subgroup G}
  {X : Set G} {f : G → A} {I : B → Subgroup G}

theorem kills_rep (hf : f ∈ homs A U X) (b : B) (x : P) :
    Kills f (conjugate (rep (coset U I b x) : G) (I b)) ↔ Kills f (conjugate (x : G) (I b)) := by
  obtain ⟨u, hu, z, hz, h⟩ := rep_coset U I b x
  rw [h, ← conjugate_conjugate, conjugate_of_mem hz, ← conjugate_conjugate, kills_conjugate]
  simp only [apply_conj hf hu, Kills]

theorem kills_of_mem (hf : f ∈ homs A U (conjugates P I)) (b : B) (x : P) :
    Kills f (conjugate (x : G) (I b)) := fun y hy => hf.2.2.2 y ⟨b, x, x.2, hy⟩

theorem mem_of_kills (hf : f ∈ homs A U X) (h : ∀ b (x : P), Kills f (conjugate (x : G) (I b))) :
    f ∈ homs A U (conjugates P I) :=
  mem_homs_of_vanishing hf fun y ⟨b, x, hx, hy⟩ => h b ⟨x, hx⟩ y hy

variable [IsTopologicalGroup G] {q : ℕ} [Fact q.Prime] {π : G →* LocalGalois q}
  {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m) [hU : IsGaloisCover U P]

theorem restriction_mem (hf : f ∈ homs A U X) (x : P) (D : Subgroup G) :
    restriction (x : G) D f ∈ homs A (U ⊓ D) ∅ := by
  have h : U.comap (MulAut.conj (x : G)).toMonoidHom = U := by
    simpa [conjugate] using hU.conjugate_eq x⁻¹
  rw [← h]
  exact indicator_comp_mem_homs (f := (MulAut.conj (x : G)).toMonoidHom)
    (IsTopologicalGroup.continuous_conj _) D (Set.mapsTo_empty _ _) hf

omit [TopologicalSpace A] [IsTopologicalRing A] in
theorem kills_flag {v : S.V} (b) (x : P) {d : P} (hd : (d : G) ∈ S.vertexGroup v) :
    Kills (restriction (x : G) (S.vertexGroup v) f) (conjugate (d : G) (S.flagGroup v b)) ↔
      Kills f (conjugate ((x * d * S.t b : P) : G) (inertiaGroup S b)) := by
  rw [kills_restriction (conjugate_le hd ((isCurveGroup S v).le b)), flagGroup_eq,
    conjugate_conjugate, conjugate_conjugate]
  rfl

variable (U A)

theorem exists_edgeGenerators [T1Space A] : ∃ y : Edge S U → G, ∀ f ∈ homs A U ∅, ∀ e (x : P),
    f (y (coset U _ e x)) = 0 ↔ Kills f (conjugate (x : G) (S.edgeGroup e)) := by
  have h b (x : P) : ∃ y, ∀ f ∈ homs A U ∅,
      f y = 0 ↔ Kills f (conjugate (x : G) (inertiaGroup S b)) := by
    obtain ⟨x, rfl⟩ := mul_right_surjective (S.t b) x
    have hle := (isCurveGroup S _).le ⟨b, rfl⟩
    obtain ⟨y, hy, h⟩ := exists_generator (A := A) (isGaloisCover_vertex S U _).isOpenIn hle
      ((isCurveGroup S _).procyclicClosure _)
    refine ⟨x * y * (x : G)⁻¹, fun f hf => ?_⟩
    rw [Subgroup.coe_mul, ← conjugate_conjugate, ← flagGroup_eq S _ ⟨b, rfl⟩, ← kills_restriction hle,
      ← restriction_apply _ f (hle hy)]
    exact ⟨h _ (restriction_mem hf x _), fun h => h y hy⟩
  choose y hy using h
  exact ⟨fun c => y (.inl (c.1.1, true)) (rep c), fun f hf e x =>
    (hy _ _ f hf).trans (kills_rep (I := S.edgeGroup) hf e x)⟩

def vertexClasses (c : Vertex S U) : Submodule A (G → A) :=
  (homs A U (conjugates P (inertiaGroup S))).map (restriction (rep c : G) (S.vertexGroup c.1.1))

theorem vertexClasses_le (c : Vertex S U) : vertexClasses A U S c ≤
    homs A (U ⊓ S.vertexGroup c.1.1) (conjugates (S.vertexGroup c.1.1) (S.flagGroup c.1.1)) := by
  rintro _ ⟨f, hf, rfl⟩
  exact mem_of_kills (restriction_mem hf _ _) fun b d =>
    (kills_flag S b _ (d := ⟨d, S.vertex_le _ d.2⟩) d.2).2 (kills_of_mem hf _ _)

structure IsSharp : Prop where
  finite : FiniteDimensional A (homs A U (conjugates P fun l => C l ⊓ π.ker))
  total : (finrank A (homs A U (conjugates P fun l => C l ⊓ π.ker)) +
    (cusps U P fun l => C l ⊓ π.ker).ncard : ℤ) = 2 + U.relIndex P * m
  graph : finrank A (homs A U (conjugates P S.vertexGroup)) + Nat.card (Vertex S U) =
    Nat.card (Edge S U) + 1
  vertex : ∀ c, (finrank A (vertexClasses A U S c) + valence S U c.1.1 : ℤ) =
    2 + U.relIndex (S.vertexGroup c.1.1) * S.weight c.1.1
  bridge : ∀ e, IsBridge (ends S U) (coset U _ e 1) ↔
    ∀ f ∈ homs A U (conjugates P fun l => C l ⊓ π.ker), Kills f (S.edgeGroup e)

section
variable {U A} (hA : ∀ v,
  IsCurveCover A (U ⊓ S.vertexGroup v) (S.vertexGroup v) (S.flagGroup v) (S.weight v))
include hA

theorem hasNoLeaf (hf : f ∈ homs A U (conjugates P fun l => C l ⊓ π.ker)) {r : Edge S U → A}
    (hr : ∀ e (x : P), r (coset U _ e x) = 0 ↔ Kills f (conjugate (x : G) (S.edgeGroup e))) :
    HasNoLeaf (ends S U) r := by
  rintro ⟨c, s⟩ hc
  obtain ⟨e, x, rfl⟩ := exists_coset c
  obtain ⟨x, rfl⟩ := mul_right_surjective (S.t (.inl (e, s))) x
  by_contra! hn
  refine hc ((hr _ _).2 ?_)
  have h := kills_flag S (f := f) ⟨.inl (e, s), rfl⟩ x (d := 1) (one_mem _)
  rw [mul_one, Subgroup.coe_one, conjugate_one] at h
  refine h.1 ((hA _).residue _ (restriction_mem hf x _) _ fun b d hd hne => ?_)
  lift d to P using S.vertex_le _ hd
  refine (kills_flag S b x hd).2 ?_
  obtain ⟨⟨e', s'⟩ | l, hb⟩ := b
  swap
  · exact kills_of_mem hf l _
  refine (hr e' _).1 (hn (coset U _ e' _, s') (fun heq => hne ?_) ?_)
  · obtain ⟨heq, rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, u, hu, z, hz, heq⟩ := coset_eq_iff.1 heq
    refine ⟨rfl, mem_doubleCoset.2 ⟨_, Subgroup.mem_inf.2 ⟨?_,
      mul_mem hd (inv_mem (conj_mem_vertexGroup S (.inl (e', s')) hz))⟩, _,
      conj_mem_flagGroup S (.inl (e', s')) hz, by group⟩⟩
    convert hU.conj_mem _ (inv_mem x.2) u hu using 1
    simp only [Subgroup.coe_mul] at heq
    rw [eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq heq)]
    group
  · simp only [ends_coset, mul_inv_cancel_right, hb]
    exact coset_mul _ x hd

theorem isSharp [Finite L] [TotallySeparatedSpace A]
    (h : FiniteDimensional A (homs A U (conjugates P fun l => C l ⊓ π.ker)) →
      2 + U.relIndex P * m ≤ (finrank A (homs A U (conjugates P fun l => C l ⊓ π.ker)) +
        (cusps U P fun l => C l ⊓ π.ker).ncard : ℤ)) : IsSharp A U S := by
  have := finite_graphClasses S U A
  have hv c : FiniteDimensional A (vertexClasses A U S c) ∧
      (finrank A (vertexClasses A U S c) + valence S U c.1.1 : ℤ) ≤
        2 + U.relIndex (S.vertexGroup c.1.1) * S.weight c.1.1 := by
    obtain ⟨γ, hγ, hr⟩ := (hA c.1.1).hurwitz
    replace hr := (Submodule.rank_mono (vertexClasses_le A U S c)).trans hr
    refine ⟨finite_of_rank_le hr, ?_⟩
    rw [← Subgroup.inf_relIndex_right, ← hγ]
    exact add_le_add (mod_cast finrank_le_of_rank_le hr) le_rfl
  have := fun c => (hv c).1
  obtain ⟨_, h₁⟩ := finrank_le_add (K := homs A U (conjugates P (inertiaGroup S)))
    (N := ∀ c, vertexClasses A U S c) (homs A U (conjugates P S.vertexGroup))
    (LinearMap.pi fun c => LinearMap.submoduleMap _ _) fun f hf => mem_of_kills f.2 fun v x =>
      (kills_rep f.2 v x).1 <| (kills_restriction le_rfl).1 fun y _ =>
        congrArg (fun a => (a (coset U _ v x)).1 y) hf
  obtain ⟨y, hy⟩ := exists_edgeGenerators A U S
  let R := (homs A U (conjugates P fun l => C l ⊓ π.ker)).map (LinearMap.funLeft A A y)
  have hR : ∀ r ∈ R, HasNoLeaf (ends S U) r := by
    rintro _ ⟨f, hf, rfl⟩
    exact hasNoLeaf S hA hf (hy f (mem_homs_empty hf))
  obtain ⟨hfin, h₂⟩ := finrank_le_add (K := homs A U (conjugates P fun l => C l ⊓ π.ker)) (N := R)
    (homs A U (conjugates P (inertiaGroup S))) (LinearMap.submoduleMap _ _) fun f hf =>
      mem_of_kills f.2 <| Sum.forall.2 ⟨fun b x => (hy f (mem_homs_empty f.2) b.1 x).1
        (congrArg (fun a : R => a.1 (coset U _ b.1 x)) hf), kills_of_mem f.2⟩
  have h₃ := finrank_le_of_hasNoLeaf hR (connects S U)
  have h₄ := finrank_graphClasses_le S U A
  have h₅ := Finset.sum_le_sum (s := .univ) fun c _ => (hv c).2
  have h₆ := Finset.sum_eq_sum_iff_of_le (s := .univ) fun c _ => (hv c).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_valence, sum_weight, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, ← Nat.cast_sum] at h₅ h₆
  rw [finrank_pi_fintype] at h₁
  specialize h hfin
  refine ⟨hfin, by omega, by omega, fun c => h₆.1 (by omega) c (Finset.mem_univ c), fun e => ?_⟩
  rw [isBridge_iff_of_hasNoLeaf hR (connects S U) (by omega)]
  refine Set.forall_mem_image.trans (forall₂_congr fun f hf => ?_)
  simpa only [Subgroup.coe_one, conjugate_one, LinearMap.funLeft_apply] using hy f (mem_homs_empty hf) e 1

end

variable [CompactSpace G] [Finite L] (hP : HasSurfaceRanks q P (fun l => C l ⊓ π.ker) m) (ℓ : ℕ)
  [Fact ℓ.Prime] (hℓ : ℓ ≠ q)
include hP hℓ

theorem isSharp_padic (hπ : Continuous π) : IsSharp ℚ_[ℓ] U S :=
  isSharp S (fun v => isCurveCover_padic ℓ (isCurveGroup S v) ((S.component v).isCompact_geometric hπ)
    (isGaloisCover_vertex S U v).isOpenIn) fun _ => hP U hU.isOpenIn ℓ hℓ

theorem isSharp_zmod : IsSharp (ZMod ℓ) U S :=
  isSharp S (fun v => isCurveCover_zmod ℓ (isCurveGroup S v) (isGaloisCover_vertex S U v).isOpenIn)
    fun _ => (hP U hU.isOpenIn ℓ hℓ).trans <| add_le_add (Nat.cast_le.2 <| finrank_le_of_rank_le <|
      rank_le_of_reduction (isCompact_of_isOpenIn S.isClosed.isCompact hU.isOpenIn) _
        fun _ => reduction_mem_homs _) le_rfl

theorem exists_primitive_of_not_isBridge {e : S.E} (he : ¬ IsBridge (ends S U) (coset U _ e 1)) :
    ∃ y ∈ S.edgeGroup e, ∃ f ∈ homs ℤ_[ℓ] U ∅, f y = 1 := by
  have h := isSharp_zmod U S hP ℓ hℓ
  have := h.finite
  by_contra! hn
  refine he ((h.bridge e).2 fun f hf y hy => ?_)
  have hle := finrank_le_of_rank_le <| rank_le_of_reduction (X := conjugates P fun l => C l ⊓ π.ker)
    (isCompact_of_isOpenIn S.isClosed.isCompact hU.isOpenIn)
    (homs (ZMod ℓ) U (conjugates P fun l => C l ⊓ π.ker) ⊓ LinearMap.ker (LinearMap.proj y))
    fun g hg => ⟨reduction_mem_homs _ hg, PadicInt.ker_toZMod.ge fun hu =>
      hu.exists_left_inv.elim fun a => hn y hy _ (Submodule.smul_mem _ a (mem_homs_empty hg))⟩
  have := h.total
  have := hP U hU.isOpenIn ℓ hℓ
  exact ((Submodule.eq_of_le_of_finrank_le inf_le_left (le_trans (by omega) hle)).ge hf).2

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
