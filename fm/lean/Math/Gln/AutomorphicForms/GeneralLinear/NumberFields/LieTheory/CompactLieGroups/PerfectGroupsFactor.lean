import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

open Function Subgroup Topology
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie (IsLie IsSimple)
open scoped commutatorElement Pointwise

noncomputable section
namespace GeneralLinearForms.Unique.FactorP

def IsTopologicallyPerfect (K : Type) [Group K] [TopologicalSpace K] : Prop := ∀ C : Subgroup K, IsClosed (C : Set K) → (∀ a b : K, ⁅a, b⁆ ∈ C) → C = ⊤
structure Top {K : Type} [Group K] [TopologicalSpace K] (m : Subgroup K) : Prop where
  normal : m.Normal
  closed : IsClosed (m : Set K)
  ne : m ≠ ⊤
  max : ∀ N : Subgroup K, N.Normal → IsClosed (N : Set K) → m ≤ N → N = m ∨ N = ⊤
abbrev ClosedCommutatorWith {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (m : Subgroup K) : Subgroup K := ⁅(⊤ : Subgroup K), m⁆.topologicalClosure
instance {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (m : Subgroup K) [m.Normal] : (ClosedCommutatorWith m).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem IsTopologicallyPerfect.eq {K L : Type} [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L] [T2Space L] (p : IsTopologicallyPerfect K) (α β : K →* L) (a : Continuous α) (b : Continuous β)
    (h : ∀ x, α x * (β x)⁻¹ ∈ center L) (x : K) : α x = β x := by
  have := p (α.eqLocus β) (isClosed_eq a b) fun x y => by
    show α _ = β _
    obtain ⟨c, hc, e⟩ : ∃ c ∈ center L, α x = c * β x := ⟨_, h x, by simp⟩
    obtain ⟨d, hd, f⟩ : ∃ c ∈ center L, α y = c * β y := ⟨_, h y, by simp⟩
    rw [map_commutatorElement, map_commutatorElement, e, f, commutatorElement_mul_left_eq_conj_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hd (β x)), commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hc _).symm,
      ← mem_center_iff.1 hc, one_mul, ← mem_center_iff.1 hd]
    simp
  exact (this.ge (mem_top x) : x ∈ α.eqLocus β)

variable {K : Cpt} {m n A B : Subgroup K}

theorem closed_sup [A.Normal] (a : IsClosed (A : Set K)) (b : IsClosed (B : Set K)) : IsClosed ((A ⊔ B : Subgroup K) : Set K) := by
  rw [normal_mul]; exact (a.isCompact.mul b.isCompact).isClosed

theorem Top.sup (h : Top m) [A.Normal] (a : IsClosed (A : Set K)) (l : ¬A ≤ m) : A ⊔ m = ⊤ := by
  have := h.normal
  exact (h.max _ inferInstance (closed_sup a h.closed) le_sup_right).resolve_left fun e => l (e ▸ le_sup_left)

theorem Top.comm (p : IsTopologicallyPerfect K) (h : Top m) [A.Normal] [B.Normal] (a : IsClosed (A : Set K)) (b : IsClosed (B : Set K)) (l : ¬A ≤ m) (k : ¬B ≤ m) : ¬⁅A, B⁆ ≤ m := fun c => by
  have := h.normal
  refine h.ne (p m h.closed fun x y => ?_)
  obtain ⟨x, hx, x', hx', rfl⟩ := mem_sup_of_normal_left.1 ((h.sup a l).ge (mem_top x))
  obtain ⟨y, hy, y', hy', rfl⟩ := mem_sup_of_normal_left.1 ((h.sup b k).ge (mem_top y))
  have := (QuotientGroup.eq_one_iff _).2 (c (commutator_mem_commutator hx hy))
  rw [← QuotientGroup.eq_one_iff]
  simpa [commutatorElement_def, (QuotientGroup.eq_one_iff _).2 hx', (QuotientGroup.eq_one_iff _).2 hy'] using this

theorem Top.not_le (p : IsTopologicallyPerfect K) (h : Top m) (k : Top n) (e : n ≠ m) : ¬ClosedCommutatorWith n ≤ m := fun l => by
  have := k.normal
  refine h.comm p (A := ⊤) (B := n) isClosed_univ k.closed (fun t => h.ne (top_unique t)) (fun t => ?_) ((le_topologicalClosure _).trans l)
  exact (k.max m h.normal h.closed t).elim (fun t => e t.symm) h.ne

theorem central [m.Normal] {x : K} (h : x ∈ m) : (x : K ⧸ ClosedCommutatorWith m) ∈ center (K ⧸ ClosedCommutatorWith m) := mem_center_iff.2 (QuotientGroup.forall_mk.2 fun a => by
  have := (QuotientGroup.eq_one_iff (N := ClosedCommutatorWith m) _).2 (le_topologicalClosure _ (commutator_mem_commutator (mem_top a) h))
  exact commutatorElement_eq_one_iff_mul_comm.1 this)

theorem Top.sup_Nn (p : IsTopologicallyPerfect K) (h : Top m) [B.Normal] (b : IsClosed (B : Set K)) (k : ¬B ≤ m) : B ⊔ ClosedCommutatorWith m = ⊤ := by
  have := h.normal
  refine p _ (closed_sup b (isClosed_topologicalClosure _)) fun x y => ?_
  obtain ⟨y, hy, y', hy', rfl⟩ := mem_sup_of_normal_left.1 ((h.sup b k).ge (mem_top y))
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc, ← mul_assoc y]
  exact mul_mem_sup (commutator_le_right ⊤ B (commutator_mem_commutator (mem_top x) hy))
    (Normal.conj_mem inferInstance _ (le_topologicalClosure _ (commutator_mem_commutator (mem_top x) hy')) y)

theorem Top.exists_inf (p : IsTopologicallyPerfect K) (h : Top m) {ι : Type} (n : ι → Subgroup K) (s : Finset ι) (hs : ∀ i ∈ s, Top (n i) ∧ n i ≠ m) :
    ∃ B : Subgroup K, B.Normal ∧ IsClosed (B : Set K) ∧ ¬B ≤ m ∧ ∀ i ∈ s, B ≤ ClosedCommutatorWith (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, isClosed_univ, fun t => h.ne (top_unique t), by simp⟩
  | insert i s _ ih =>
    obtain ⟨B, _, b, l, k⟩ := ih fun j t => hs j (Finset.mem_insert_of_mem t)
    obtain ⟨t, e⟩ := hs i (Finset.mem_insert_self _ _)
    have := t.normal
    refine ⟨ClosedCommutatorWith (n i) ⊓ B, inferInstance, (isClosed_topologicalClosure _).inter b, fun c => ?_, ?_⟩
    · exact h.comm p (isClosed_topologicalClosure _) b (h.not_le p t e) l ((commutator_le_inf _ _).trans c)
    · simpa using fun j u => inf_le_of_right_le (k j u)

theorem Top.split (h45 : St_centre) [ConnectedSpace K] (p : IsTopologicallyPerfect K) (h : Top m) {ι : Type} (n : ι → Subgroup K) (s : Finset ι) (hs : ∀ i ∈ s, Top (n i) ∧ n i ≠ m)
    {z : K} (hz : z ∈ center K) : ∃ z₁ ∈ center K, z₁⁻¹ * z ∈ ClosedCommutatorWith m ∧ ∀ i ∈ s, z₁ ∈ ClosedCommutatorWith (n i) := by
  obtain ⟨B, _, b, l, k⟩ := h.exists_inf p n s hs
  have := h.normal
  have t := h.sup_Nn p b l
  have s : Surjective ((proj (ClosedCommutatorWith m)).prod (proj B)) := by
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    obtain ⟨u, hu, v, hv, e⟩ := mem_sup_of_normal_left.1 (t.ge (mem_top (y⁻¹ * x)))
    refine ⟨y * u, Prod.ext (QuotientGroup.eq.2 ?_) (QuotientGroup.eq.2 (by simpa using hu))⟩
    rwa [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]
  have c : ((z : K ⧸ ClosedCommutatorWith m), (1 : K ⧸ B)) ∈ center ((K ⧸ ClosedCommutatorWith m) × (K ⧸ B)) := mem_center_iff.2 <| by
    rintro ⟨⟨x⟩, y⟩
    exact Prod.ext (congrArg QuotientGroup.mk (mem_center_iff.1 hz x)) (by simp)
  obtain ⟨z₁, h₁, e⟩ := (h45.1 K ((K.quot _ (isClosed_topologicalClosure _)).prod (K.quot B b)) _ s).ge c
  exact ⟨z₁, h₁, QuotientGroup.eq.1 (congrArg Prod.fst e), fun i u => k i u ((QuotientGroup.eq_one_iff _).1 (congrArg Prod.snd e))⟩

theorem Top.simple (p : IsTopologicallyPerfect K) [m.Normal] (h : Top m) : IsSimple (K ⧸ m) := by
  refine ⟨?_, fun N _ c => ?_⟩
  · by_contra! a
    exact h.ne (p m h.closed fun x y => (QuotientGroup.eq_one_iff _).1 (commutatorElement_eq_one_iff_mul_comm.2 (a x y)))
  · refine (h.max (N.comap (QuotientGroup.mk' m)) inferInstance (c.preimage QuotientGroup.continuous_mk) fun x t => ?_).imp (fun e => ?_) fun e => ?_
    · exact mem_comap.2 (((QuotientGroup.eq_one_iff x).2 t).symm ▸ N.one_mem : (x : K ⧸ m) ∈ N)
    · exact (eq_bot_iff_forall _).2 (QuotientGroup.forall_mk.2 fun x t => (QuotientGroup.eq_one_iff x).2 (e.le t))
    · exact top_unique fun y _ => by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact e.ge (mem_top x)

theorem simple_faithful {L : Cpt} (h : IsSimple L) : ∃ (d : ℕ) (ρ : Rep L d), Injective ρ := by
  obtain ⟨a, b, e⟩ := h.noncomm
  have a1 : (1 : L) ≠ a := fun t => e (by simp [← t])
  obtain ⟨d, ρ, k⟩ := exists_small L (isOpen_compl_singleton.mem_nhds a1)
  refine ⟨d, ρ, (MonoidHom.ker_eq_bot_iff ρ.toMonoidHom).1 ((h.normal _ inferInstance (isClosed_continuousHomKer ρ)).resolve_right fun t => ?_)⟩
  exact k (t.ge (mem_top a)) rfl

section
variable {G : Cpt}
abbrev DerivedCompactGroup (G : Cpt) : Cpt := G.sub (Der G) (isClosed_topologicalClosure _)

theorem mem_closure_sub (H : Subgroup G) (S : Subgroup H) (x : H) : x ∈ S.topologicalClosure ↔ x.1 ∈ (S.map H.subtype).topologicalClosure := by
  show x ∈ _root_.closure (S : Set H) ↔ _
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]; rfl

theorem mem_Nn {m : Subgroup G} (l : m ≤ Der G) (x : Der G) : x ∈ ClosedCommutatorWith (m.subgroupOf (Der G)) ↔ x.1 ∈ ⁅Der G, m⁆.topologicalClosure := by
  rw [mem_closure_sub, map_commutator, map_subgroupOf_eq_of_le l, ← MonoidHom.range_eq_map, range_subtype]

theorem pf (h45 : St_centre) : IsTopologicallyPerfect (Der G) := fun C c h => top_unique fun x _ => by
  have : x ∈ ClosedCommutatorWith ((Der G).subgroupOf (Der G)) := (mem_Nn le_rfl x).2 ((h45.2 G).2.2.2.2.2.1.ge x.2)
  exact topologicalClosure_minimal _ (commutator_le.2 fun a _ b _ => h a b) c this

theorem conn (h45 : St_centre) : ConnectedSpace (Der G) := isConnected_iff_connectedSpace.1 (h45.2 G).2.2.2.2.1

theorem normal_iff {H : Subgroup G} (N : Subgroup H) : ⁅H, N.map H.subtype⁆ ≤ N.map H.subtype ↔ N.Normal := by
  rw [← commutator_top_left_le_iff, ← map_le_map_iff_of_injective H.subtype_injective, map_commutator, ← MonoidHom.range_eq_map, range_subtype]

theorem closed_iff (N : Subgroup (Der G)) : IsClosed ((N.map (Der G).subtype : Subgroup G) : Set G) ↔ IsClosed (N : Set (Der G)) :=
  ((isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).symm

theorem lt_iff {H : Subgroup G} (N : Subgroup H) : N.map H.subtype < H ↔ N ≠ ⊤ := by
  conv_lhs => rhs; rw [← range_subtype H, MonoidHom.range_eq_map]
  rw [map_lt_map_iff_of_injective H.subtype_injective, lt_top_iff_ne_top]

theorem map_subtype_mem_maximalSubgroups_iff (N : Subgroup (Der G)) : N.map (Der G).subtype ∈ Mx G ↔ Top N := by
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨(normal_iff N).1 c, (closed_iff N).1 a, (lt_iff N).1 b, fun M u v w => or_iff_not_imp_right.2 fun t => le_antisymm ?_ w⟩
    exact (map_le_map_iff_of_injective (Der G).subtype_injective).1 (d ⟨(closed_iff M).2 v, (lt_iff M).2 t, (normal_iff M).2 u⟩ (map_mono w))
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨(closed_iff N).2 b, (lt_iff N).2 c, (normal_iff N).2 a⟩, fun M ⟨u, v, w⟩ l => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M' : Subgroup (Der G), M'.map (Der G).subtype = M := ⟨_, map_subgroupOf_eq_of_le v.le⟩
    rw [map_le_map_iff_of_injective (Der G).subtype_injective] at l ⊢
    exact ((d M ((normal_iff M).1 w) ((closed_iff M).1 u) l).resolve_right ((lt_iff M).1 v)).le

theorem top_of_mem {m : Subgroup G} (h : m ∈ Mx G) : Top (m.subgroupOf (Der G)) :=
  (map_subtype_mem_maximalSubgroups_iff _).1 (by rwa [map_subgroupOf_eq_of_le h.1.2.1.le])

theorem mem_center (h45 : St_centre) (x : Der G) : x ∈ center (Der G) ↔ x.1 ∈ IdentityComponentCentre₂ G := by
  have e := (h45.2 G).2.2.2.1
  have l : Der G ≤ G0 G := e ▸ le_sup_right
  refine ⟨fun h => ⟨l x.2, fun y hy => ?_⟩, fun h => mem_center_iff.2 fun y => Subtype.ext (h.2 y (l y.2))⟩
  have : IdentityComponentCentre₂ G ⊔ Der G ≤ centralizer {x.1} := sup_le (fun a t => mem_centralizer_singleton_iff.2 (t.2 x (l x.2)).symm)
    fun a t => mem_centralizer_singleton_iff.2 (congrArg Subtype.val (mem_center_iff.1 h ⟨a, t⟩))
  exact mem_centralizer_singleton_iff.1 (this (e.ge hy))

def InnerActingSubgroup {H : Subgroup G} [H.Normal] {L : Type} [Group L] (f : H →* L) : Subgroup G where
  carrier := {g | ∃ k : H, ∀ x, f (MulAut.conjNormal g x) = f k * f x * (f k)⁻¹}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨k, a⟩ ⟨l, b⟩
    exact ⟨k * l, fun x => by rw [map_mul, MulAut.mul_apply, a, b]; simp [mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨k, a⟩
    refine ⟨k⁻¹, fun x => ?_⟩
    have := a (MulAut.conjNormal g⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
    rw [this]; simp [mul_assoc]

theorem le_Inn {H : Subgroup G} [H.Normal] {L : Type} [Group L] (f : H →* L) : H ≤ InnerActingSubgroup f := fun g h =>
  ⟨⟨g, h⟩, fun x => by rw [← map_inv, ← map_mul, ← map_mul]; rfl⟩

theorem isOpen_Inn (h45 : St_centre) [(Der G).Normal] {L : Type} [Group L] (f : Der G →* L) {d : ℕ} (ρ : Rep (Der G) d) (k : ∀ x, ρ x = 1 → f x = 1) :
    IsOpen (InnerActingSubgroup f : Set G) := by
  obtain ⟨e, π, o, t⟩ := (h45.2 G).2.2.2.2.2.2.1 _ d ρ
  have e := (h45.2 G).2.2.2.1
  have l : Der G ≤ G0 G := e ▸ le_sup_right
  refine isOpen_mono (sup_le (e.ge.trans (sup_le (fun g h => ⟨1, fun x => ?_⟩) (le_Inn f))) fun g h => ⟨1, fun x => ?_⟩) o
  · have : MulAut.conjNormal g x = x := Subtype.ext (by rw [MulAut.conjNormal_apply, ← h.2 x (l x.2), mul_inv_cancel_right])
    simp [this]
  · have := k _ (t (MulAut.conjNormal g x * x⁻¹) (by simp [mem_continuousHomKer_iff.1 h]))
    simpa [mul_inv_eq_one] using this
end

end GeneralLinearForms.Unique.FactorP
