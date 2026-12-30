import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology DoubleCoset CurveGroupOperations

namespace Contraction

variable {q : ℕ} [Fact q.Prime] {G B L : Type} [Group G] {m : ℤ}

theorem sum_card_fibre {X Y : Type} [Finite X] [Fintype Y] (f : X → Y) :
    ∑ y, (Nat.card {x // f x = y} : ℤ) = Nat.card X := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum]

theorem ncard_doubleCosets_self (D J : Subgroup G) : (doubleCosets D D J).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨doubleCoset 1 D J, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, D.one_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨d, hd, rfl⟩
  exact doubleCoset_eq_of_mem (mem_doubleCoset.2 ⟨d, hd, 1, J.one_mem, by simp⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G]

section Curve
variable [Finite B] {D : Subgroup G} {I : B → Subgroup G}

theorem card_eq (h : IsCurveGroup D I m) (hm : m ≤ 0) (b : B) : (Nat.card B : ℤ) = 2 + m := by
  have := Fintype.ofFinite B
  have hpos : 0 < Nat.card B := Finite.card_pos_iff.2 ⟨b⟩
  obtain ⟨γ, hγ, -⟩ := h.hurwitz D ⟨le_rfl, by simp⟩
  rw [ncard_cusps_eq_sum (by simp)] at hγ
  simp only [ncard_doubleCosets_self, ← Fintype.card_eq_sum_ones, Fintype.card_eq_nat_card,
    Subgroup.relIndex_self] at hγ
  omega

theorem cover_le (h : IsCurveGroup D I m) (hD : IsCompact (D : Set G)) (hm : m ≤ 0) (b : B)
    {U : Subgroup G} (hU : IsOpenIn U D) :
    (doubleCosets U D (I b)).ncard ≤ 1 ∧ U.relIndex D * m = m := by
  have := Fintype.ofFinite B
  have hne := relIndex_ne_zero hD hU.isOpen
  obtain ⟨γ, hγ, -⟩ := h.hurwitz U hU
  rw [ncard_cusps_eq_sum hne, Nat.cast_sum] at hγ
  have hpos (c : B) : 0 ≤ ((doubleCosets U D (I c)).ncard : ℤ) - 1 := by
    have := (Set.ncard_pos (finite_doubleCosets hne (I c))).2 ⟨_, 1, D.one_mem, rfl⟩
    omega
  have hsum := Finset.single_le_sum (fun c _ => hpos c) (Finset.mem_univ b)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, card_eq h hm b] at hsum
  have hle : U.relIndex D * m ≤ 1 * m := mul_le_mul_of_nonpos_right (by omega) hm
  have := hpos b
  omega

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem le_of_doubleCosets {J : Subgroup G} (hD : IsCompact (D : Set G)) (hJ : IsClosed (J : Set G))
    (h : ∀ U, IsOpenIn U D → (doubleCosets U D J).ncard ≤ 1) : D ≤ J := by
  intro d hd
  by_contra hdJ
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hJ.isOpen_compl.preimage (f := fun u => u⁻¹ * d) (by fun_prop)) (by simpa using hdJ)
  have hU : IsOpenIn (R.toSubgroup ⊓ D) D := isOpenIn_iff.2
    ⟨inf_le_right, (R.isOpen.eventually_mem R.one_mem).mono fun _ h h' => ⟨h, h'⟩⟩
  have hmem := mem_doubleCoset_self (R.toSubgroup ⊓ D) J d
  rw [(Set.ncard_le_one (finite_doubleCosets (relIndex_ne_zero hD hU.isOpen) J)).1 (h _ hU)
    _ ⟨d, hd, rfl⟩ _ ⟨1, D.one_mem, rfl⟩] at hmem
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_doubleCoset.1 hmem
  exact hR hu.1 (by simpa using hz)

theorem inertia_eq (h : IsCurveGroup D I m) (hD : IsCompact (D : Set G)) (hm : m ≤ 0) (b : B) :
    I b = D := by
  obtain ⟨y, hy⟩ := h.procyclicClosure b
  exact (h.le b).antisymm (le_of_doubleCosets hD (hy ▸ Subgroup.isClosed_topologicalClosure _)
    fun _ hU => (cover_le h hD hm b hU).1)

theorem eq_bot (h : IsCurveGroup D I m) (hD : IsCompact (D : Set G)) (hm : m ≤ 0) (b : B)
    (hb : ∀ c, c = b) : D = ⊥ := by
  have hcard := card_eq h hm b
  rw [Nat.card_eq_one_iff_exists.2 ⟨b, hb⟩] at hcard
  obtain rfl : m = -1 := by omega
  refine le_bot_iff.1 (le_of_doubleCosets hD isClosed_singleton fun U hU => ?_)
  have := (cover_le h hD hm b hU).2
  rw [ncard_doubleCosets_bot]
  omega

theorem eventually_mem_iff {π : G →* LocalGalois q} {N : Subgroup G} {M : B → Subgroup G}
    (h : IsComponent π N M m) (hπ : Continuous π) (hm : m ≤ 0) (b : B) :
    ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → (e ∈ M b ↔ e ∈ N) := by
  filter_upwards [h.lifts_flag b] with σ ⟨a, ha, hσ⟩ e he
  rw [← (M b).mul_mem_cancel_right ((M b).inv_mem ha.2), ← N.mul_mem_cancel_right (N.inv_mem ha.1)]
  simpa [he, hσ] using
    SetLike.ext_iff.1 (inertia_eq h.curve (h.isCompact_geometric hπ) hm b) (e * a⁻¹)

end Curve

variable {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {S : Skeleton π P C m}

def decomposition (S : Skeleton π P C m) (b : S.E × Bool ⊕ L) : Subgroup G :=
  conjugate (S.t b : G) (Sum.elim (fun h => S.M h.1) C b)

structure UnstableEdge (S : Skeleton π P C m) where
  edge : S.E
  side : Bool
  ne : S.vertex (.inl (edge, !side)) ≠ S.vertex (.inl (edge, side))
  weight_le : S.weight (S.vertex (.inl (edge, side))) ≤ 0

theorem isStable (hm : 0 < m) (h : IsEmpty (UnstableEdge S)) : S.IsStable := by
  intro v
  by_contra! hv
  have hedge (e : S.E) (β : Bool) (he : S.vertex (.inl (e, β)) = v) : S.vertex (.inl (e, !β)) = v := by
    subst he
    exact not_not.1 fun hne => h.false ⟨e, β, hne, hv⟩
  have hall (w : S.V) : w = v := S.connected (fun w _ => w = v) (fun _ => .const _) (by simp)
    (fun e _ => ⟨hedge e false, hedge e true⟩) v w 1 1 rfl
  exact hm.not_ge (S.sum_weight.ge.trans (Finset.sum_nonpos fun w _ => hall w ▸ hv))

namespace UnstableEdge
variable (c : UnstableEdge S)

abbrev near : S.E × Bool ⊕ L := .inl (c.edge, c.side)

abbrev far : S.E × Bool ⊕ L := .inl (c.edge, !c.side)

def flag : {e // e ≠ c.edge} × Bool ⊕ L → S.E × Bool ⊕ L := Sum.map (Prod.map Subtype.val id) id

open Classical in
def retract (v : S.V) : {v // v ≠ S.vertex c.near} :=
  if h : v = S.vertex c.near then ⟨_, c.ne⟩ else ⟨v, h⟩

open Classical in
def transport (v : S.V) : P := if v = S.vertex c.near then S.t c.far * (S.t c.near)⁻¹ else 1

open Classical in
def place (b : {e // e ≠ c.edge} × Bool ⊕ L) : S.E × Bool ⊕ L :=
  if S.vertex (c.flag b) = S.vertex c.near then c.far else c.flag b

theorem flag_injective : c.flag.Injective :=
  (Subtype.val_injective.prodMap Function.injective_id).sumMap Function.injective_id

theorem flag_ne (b) (β : Bool) : c.flag b ≠ .inl (c.edge, β) := by
  rcases b with ⟨⟨e, he⟩, _⟩ | _ <;> simp [flag, *]

theorem exists_flag {b : S.E × Bool ⊕ L} (h : b ≠ c.near) (h' : b ≠ c.far) : ∃ a, c.flag a = b := by
  rcases b with ⟨e, β⟩ | l
  · refine ⟨.inl (⟨e, ?_⟩, β), rfl⟩
    rintro rfl
    obtain rfl | rfl := Bool.eq_or_eq_not β c.side
    exacts [h rfl, h' rfl]
  · exact ⟨.inr l, rfl⟩

theorem vertex_place (b) : S.vertex (c.place b) = c.retract (S.vertex (c.flag b)) := by
  unfold place retract
  split_ifs <;> rfl

theorem conjugate_near :
    conjugate (c.transport (S.vertex c.near) : G) (decomposition S c.near) = decomposition S c.far := by
  simp [transport, decomposition, conjugate_conjugate]

variable [Finite L]

theorem card_flags :
    (Nat.card {b // S.vertex b = S.vertex c.near} : ℤ) = 2 + S.weight (S.vertex c.near) :=
  card_eq (S.component _).curve c.weight_le ⟨c.near, rfl⟩

theorem place_injective : c.place.Injective := by
  intro a b h
  unfold place at h
  split_ifs at h with ha hb hb
  · by_contra hab
    have hthree : 2 < Nat.card {b // S.vertex b = S.vertex c.near} :=
      (Set.two_lt_ncard (s := {b | S.vertex b = S.vertex c.near})).2
        ⟨_, ha, _, hb, c.near, rfl, c.flag_injective.ne hab, c.flag_ne _ _, c.flag_ne _ _⟩
    linarith [c.card_flags, c.weight_le]
  exacts [(c.flag_ne _ _ h.symm).elim, (c.flag_ne _ _ h).elim, c.flag_injective h]

variable [CompactSpace G] [TotallyDisconnectedSpace G] (hπ : Continuous π)
include hπ

theorem far_inf_ker : decomposition S c.far ⊓ π.ker =
    conjugate (c.transport (S.vertex c.near) : G) (S.vertexGroup (S.vertex c.near)) := by
  have h := S.component (S.vertex c.near)
  rw [← conjugate_near, conjugate_inf_ker]
  exact congrArg _ (inertia_eq h.curve (h.isCompact_geometric hπ) c.weight_le ⟨c.near, rfl⟩)

theorem inf_ker_eq_bot {b : S.E × Bool ⊕ L} (hb : S.vertex b ≠ S.vertex c.near)
    (h : ∀ a, c.place a ≠ b) : decomposition S b ⊓ π.ker = ⊥ := by
  obtain rfl : b = c.far := by
    by_contra hfar
    obtain ⟨a, rfl⟩ := c.exists_flag (ne_of_apply_ne _ hb) hfar
    exact h a (by simp [place, hb])
  have hS := S.component (S.vertex c.near)
  rw [c.far_inf_ker hπ, Skeleton.vertexGroup,
    eq_bot hS.curve (hS.isCompact_geometric hπ) c.weight_le ⟨c.near, rfl⟩, conjugate_bot]
  rintro ⟨b, hv⟩
  refine Subtype.ext (not_not.1 fun hnear : b ≠ c.near => ?_)
  obtain ⟨a, rfl⟩ := c.exists_flag hnear fun hfar => hb (hfar ▸ hv)
  exact h a (by simp [place, hv])

theorem eventually_mem_place (b) : ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ →
    (e ∈ conjugate (c.transport (S.vertex (c.flag b)) : G) (decomposition S (c.flag b)) ↔
      e ∈ decomposition S (c.place b)) := by
  unfold place
  split_ifs with hb
  · have h := eventually_mem_iff (S.component (S.vertex c.near)) hπ c.weight_le
    filter_upwards [h ⟨_, hb⟩, h ⟨c.near, rfl⟩] with σ h₁ h₂ e he
    have hσ (x : P) : π ((x : G)⁻¹ * e * x) = σ := by simp [π.mem_ker.1 (S.le_ker x.2), he]
    rw [← conjugate_near, hb, mem_conjugate, mem_conjugate]
    exact (h₁ _ (hσ _)).trans (h₂ _ (hσ _)).symm
  · simp [transport, hb]

theorem transport_mem {v : S.V} {d : P} (hd : (d : G) ∈ S.N v) :
    (c.transport v * d * (c.transport v)⁻¹ : P).1 ∈ S.N (c.retract v) := by
  unfold retract
  split_ifs with hv
  · subst hv
    refine ((S.component _).curve.le ⟨c.far, rfl⟩ ((c.far_inf_ker hπ).ge ?_)).1
    simpa [mul_assoc] using And.intro hd (S.le_ker d.2)
  · simpa [transport, hv] using hd

open Classical in
def contract : Skeleton π P C m where
  V := {v // v ≠ S.vertex c.near}
  E := {e // e ≠ c.edge}
  nonempty := ⟨⟨_, c.ne⟩⟩
  vertex b := c.retract (S.vertex (c.flag b))
  N v := S.N v
  M e := S.M e
  t b := c.transport (S.vertex (c.flag b)) * S.t (c.flag b)
  weight v := S.weight v - Nat.card {b // S.vertex b = v} +
    Nat.card {b // c.retract (S.vertex (c.flag b)) = v}
  sum_weight := by
    have h := Fintype.sum_eq_add_sum_subtype_ne
      (fun v => S.weight v - Nat.card {b // S.vertex b = v}) (S.vertex c.near)
    rw [Finset.sum_sub_distrib, S.sum_weight, sum_card_fibre, c.card_flags, Nat.card_sum,
      Nat.card_prod, ← Nat.card_congr (Equiv.optionSubtypeNe c.edge), Finite.card_option] at h
    have hBool : (Nat.card Bool : ℤ) = 2 := by simp
    rw [Finset.sum_add_distrib, sum_card_fibre, Nat.card_sum, Nat.card_prod]
    push_cast at h ⊢
    linear_combination -h - hBool
  isClosed := S.isClosed
  le_ker := S.le_ker
  vertex_le v := S.vertex_le v
  component v := by
    have hiff (b) : S.vertex (c.place b) = v ↔ c.retract (S.vertex (c.flag b)) = v := by
      rw [vertex_place, Subtype.val_inj]
    have h := (S.component v).drop hπ
      (Function.Embedding.subtypeMap ⟨_, c.place_injective⟩ fun b => (hiff b).2) fun b hb =>
        c.inf_ker_eq_bot hπ (b.2.trans_ne v.2) fun a ha =>
          hb ⟨⟨a, (hiff a).1 (ha ▸ b.2)⟩, Subtype.ext ha⟩
    refine (h.congr_near (fun b => isClosed_conjugate _ ((S.component _).isClosed_flag
      ⟨c.flag b, rfl⟩)) fun b => c.eventually_mem_place hπ b).reindex (.refl _) ?_
    rintro ⟨_ | _, _⟩ <;> exact (conjugate_conjugate _ _ _).symm
  connected φ hφ hV hE v w x y := by
    have h := S.connected (fun v x => φ (c.retract v) (x * (c.transport v)⁻¹))
      (fun v => (hφ _).comp_continuous (by fun_prop))
      (fun v x d hd => by
        simpa [mul_assoc] using hV _ (x * (c.transport v)⁻¹) _ (c.transport_mem hπ hd))
      (fun e x => by
        by_cases he : e = c.edge
        · have key (β : Bool) : φ (c.retract (S.vertex (.inl (e, β))))
              (x * (S.t (.inl (e, β)))⁻¹ * (c.transport (S.vertex (.inl (e, β))))⁻¹) ↔
                φ ⟨_, c.ne⟩ (x * (S.t c.far)⁻¹) := by
            subst he
            obtain rfl | rfl := Bool.eq_or_eq_not β c.side <;>
              simp [retract, transport, c.ne, mul_assoc]
          exact (key _).trans (key _).symm
        · simpa [flag, mul_assoc] using hE ⟨e, he⟩ x) v w x y
    simpa [retract, transport, v.2, w.2] using h

end UnstableEdge
end Contraction

theorem skeletonStable : SkeletonStable := by
  intro q _ G L _ _ _ _ _ _ _ π P C m hπ hm S
  obtain ⟨S, -, hS⟩ := (measure fun S : Skeleton π P C m => Nat.card S.V).wf.has_min .univ ⟨S, trivial⟩
  exact ⟨S, Contraction.isStable hm ⟨fun c => hS (c.contract hπ) trivial
    (Finite.card_subtype_lt (p := (· ≠ S.vertex c.near)) (not_not.2 rfl))⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
