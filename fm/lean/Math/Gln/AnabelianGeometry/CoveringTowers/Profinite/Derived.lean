import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic
import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology Function Tower.Profinite

variable {E E' : Type*} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E']
  {U V P : Subgroup E}

section Derived

variable [IsTopologicalGroup E] [IsTopologicalGroup E']

@[simp]
theorem derived_zero (U : Subgroup E) : derived U 0 = U := rfl

theorem derived_succ (U : Subgroup E) (k : ℕ) :
    derived U (k + 1) = ⁅derived U k, derived U k⁆.topologicalClosure := rfl

theorem derived_derived (U : Subgroup E) (j k : ℕ) : derived (derived U j) k = derived U (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, derived_succ, derived_succ, ih]

theorem isClosed_derived_succ (U : Subgroup E) (k : ℕ) : IsClosed (derived U (k + 1) : Set E) :=
  Subgroup.isClosed_topologicalClosure _

theorem isClosed_derived (h : IsClosed (U : Set E)) : ∀ k, IsClosed (derived U k : Set E)
  | 0 => h
  | k + 1 => isClosed_derived_succ U k

instance isClosed_derived_top (k : ℕ) : IsClosed (derived (⊤ : Subgroup E) k : Set E) :=
  isClosed_derived isClosed_univ k

theorem commutator_mem_derived {x y : E} (hx : x ∈ U) (hy : y ∈ U) : x * y * x⁻¹ * y⁻¹ ∈ derived U 1 :=
  Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy)

theorem derived_one_le_iff (h : IsClosed (V : Set E)) :
    derived U 1 ≤ V ↔ ∀ x ∈ U, ∀ y ∈ U, x * y * x⁻¹ * y⁻¹ ∈ V :=
  ⟨fun h _ hx _ hy => h (commutator_mem_derived hx hy),
    fun hV => Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 hV) h⟩

theorem derived_mono (h : U ≤ V) : ∀ k, derived U k ≤ derived V k
  | 0 => h
  | k + 1 => closure_mono (Subgroup.commutator_mono (derived_mono h k) (derived_mono h k))

theorem derived_antitone (h : IsClosed (U : Set E)) : Antitone (derived U) :=
  antitone_nat_of_succ_le fun k =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_self _) (isClosed_derived h k)

theorem derived_le (h : IsClosed (U : Set E)) (k : ℕ) : derived U k ≤ U :=
  derived_antitone h k.zero_le

theorem derived_one_eq_bot_iff [T1Space E] : derived U 1 = ⊥ ↔ ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := by
  rw [← le_bot_iff, derived_one_le_iff isClosed_singleton]
  simp only [Subgroup.mem_bot, mul_inv_eq_iff_eq_mul, one_mul]

theorem derived_one_le_ker {M : Type*} [CommMonoid M] [TopologicalSpace M] [T1Space M] (f : E →ₜ* M)
    (U : Subgroup E) : derived U 1 ≤ f.toMonoidHom.ker :=
  (derived_one_le_iff (isClosed_ker f)).2 fun x _ y _ => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, mul_comm (f.toMonoidHom (x * y)), ← map_mul, ← map_mul]
    simp

theorem derived_comap_le (f : E →ₜ* E') (U' : Subgroup E') (k : ℕ) :
    derived (U'.comap f.toMonoidHom) k ≤ (derived U' k).comap f.toMonoidHom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (derived_one_le_iff (U := derived _ k) (V := (derived U' (k + 1)).comap f.toMonoidHom)
      ((isClosed_derived_succ U' k).preimage f.continuous)).2 fun x hx y hy => ?_
    simp only [Subgroup.mem_comap, map_mul, map_inv]
    exact commutator_mem_derived (U := derived U' k) (ih hx) (ih hy)

theorem map_mem_derived (f : E →ₜ* E') {U' : Subgroup E'} (h : ∀ x ∈ U, f x ∈ U') {k : ℕ} {x : E}
    (hx : x ∈ derived U k) : f x ∈ derived U' k :=
  derived_comap_le f U' k (derived_mono (V := U'.comap f.toMonoidHom) h k hx)

theorem conj_mem_derived {e : E} (h : ∀ x ∈ U, e * x * e⁻¹ ∈ V) {k : ℕ} {x : E}
    (hx : x ∈ derived U k) : e * x * e⁻¹ ∈ derived V k :=
  map_mem_derived (conjMap e) h hx

theorem normalizer_le_normalizer_derived (U : Subgroup E) (k : ℕ) :
    Subgroup.normalizer (U : Set E) ≤ .normalizer (derived U k : Set E) := fun e he x =>
  ⟨conj_mem_derived fun y => (he y).1, fun hx => by
    simpa [mul_assoc] using conj_mem_derived (V := U) (fun y => (Subgroup.inv_mem _ he y).1) hx⟩

theorem map_derived_of_isClosedMap (f : E →ₜ* E') (hf : IsClosedMap f) (U : Subgroup E) (k : ℕ) :
    (derived U k).map f.toMonoidHom = derived (U.map f.toMonoidHom) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [derived_succ, derived_succ, ← ih, ← Subgroup.map_commutator]
    exact SetLike.ext' (hf.closure_image_eq_of_continuous f.continuous _).symm

theorem map_derived [CompactSpace E] [T2Space E'] (f : E →ₜ* E') (U : Subgroup E) (k : ℕ) :
    (derived U k).map f.toMonoidHom = derived (U.map f.toMonoidHom) k :=
  map_derived_of_isClosedMap f f.continuous.isClosedMap U k

theorem map_derived_top [CompactSpace E] [T2Space E'] (f : E →ₜ* E') (hf : Surjective f) (k : ℕ) :
    (derived ⊤ k).map f.toMonoidHom = derived ⊤ k := by
  rw [map_derived, Subgroup.map_top_of_surjective _ hf]

theorem comap_derived [CompactSpace E] [T2Space E'] (f : E →ₜ* E') {U' : Subgroup E'}
    (h : U' ≤ f.toMonoidHom.range) (k : ℕ) :
    (derived U' k).comap f.toMonoidHom = derived (U'.comap f.toMonoidHom) k ⊔ f.toMonoidHom.ker := by
  rw [← Subgroup.comap_map_eq, map_derived, Subgroup.map_comap_eq_self h]

theorem map_subtype_derived (h : IsClosed (P : Set E)) (W : Subgroup P) (k : ℕ) :
    (derived W k).map P.subtype = derived (W.map P.subtype) k :=
  map_derived_of_isClosedMap (subtypeMap P) h.isClosedMap_subtype_val W k

theorem derived_subgroupOf (hP : IsClosed (P : Set E)) (h : U ≤ P) (k : ℕ) :
    derived (U.subgroupOf P) k = (derived U k).subgroupOf P := by
  apply Subgroup.map_injective P.subtype_injective
  rw [map_subtype_derived hP, Subgroup.map_subgroupOf_eq_of_le h,
    Subgroup.map_subgroupOf_eq_of_le ((derived_mono h k).trans (derived_le hP k))]

theorem mem_derived_top_iff (h : IsClosed (U : Set E)) {k : ℕ} {x : U} :
    x ∈ derived (⊤ : Subgroup U) k ↔ (x : E) ∈ derived U k := by
  rw [← U.subgroupOf_self, derived_subgroupOf h le_rfl, Subgroup.mem_subgroupOf]

end Derived

namespace IsOpenIn

theorem exists_nhds (h : IsOpenIn U P) : ∃ s ∈ 𝓝 (1 : E), ∀ x ∈ s, x ∈ P → x ∈ U := by
  obtain ⟨s, hs, hU⟩ := (mem_nhds_induced _ _ _).1 (h.isOpen.mem_nhds (U.subgroupOf P).one_mem)
  exact ⟨s, hs, fun x hx hP => hU (a := ⟨x, hP⟩) hx⟩

protected theorem refl (P : Subgroup E) : IsOpenIn P P := ⟨le_rfl, by simp⟩

theorem of_isOpen (h : IsOpen (V : Set E)) (P : Subgroup E) : IsOpenIn (V ⊓ P) P :=
  ⟨inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; exact h.preimage continuous_subtype_val⟩

theorem map_subtype {W : Subgroup P} (h : IsOpen (W : Set P)) : IsOpenIn (W.map P.subtype) P :=
  ⟨Subgroup.map_subtype_le W, by rwa [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective
    P.subtype_injective]⟩

protected theorem inf (h : IsOpenIn U P) (h' : IsOpenIn V P) : IsOpenIn (U ⊓ V) P :=
  ⟨inf_le_left.trans h.le, h.isOpen.inter h'.isOpen⟩

theorem of_le (h : IsOpenIn U P) (hU : U ≤ V) (hV : V ≤ P) : IsOpenIn U V :=
  ⟨hU, h.isOpen.preimage (continuous_inclusion hV)⟩

protected theorem comap (h : IsOpenIn U P) (f : E' →ₜ* E) :
    IsOpenIn (U.comap f.toMonoidHom) (P.comap f.toMonoidHom) :=
  ⟨Subgroup.comap_mono h.le,
    h.isOpen.preimage (restrict f (U := P.comap f.toMonoidHom) (U' := P) fun _ => id).continuous⟩

theorem isOpen_comap (h : IsOpenIn U P) (f : E' →ₜ* E) (hf : ∀ x, f x ∈ P) :
    IsOpen (U.comap f.toMonoidHom : Set E') :=
  h.isOpen.preimage (f.continuous.subtype_mk hf)

variable [IsTopologicalGroup E]

theorem of_nhds (h : U ≤ P) {s : Set E} (hs : s ∈ 𝓝 1) (hU : ∀ x ∈ s, x ∈ P → x ∈ U) : IsOpenIn U P :=
  ⟨h, Subgroup.isOpen_of_mem_nhds _ (g := 1) ((mem_nhds_induced _ _ _).2 ⟨s, hs, fun x hx => hU x hx x.2⟩)⟩

protected theorem mono (h : IsOpenIn U P) (hU : U ≤ V) (hV : V ≤ P) : IsOpenIn V P :=
  ⟨hV, Subgroup.isOpen_mono (Subgroup.comap_mono hU) h.isOpen⟩

protected theorem trans (h : IsOpenIn U V) (h' : IsOpenIn V P) : IsOpenIn U P := by
  obtain ⟨s, hs, hU⟩ := h.exists_nhds
  obtain ⟨t, ht, hV⟩ := h'.exists_nhds
  exact of_nhds (h.le.trans h'.le) (inter_mem hs ht) fun x hx hP => hU x hx.1 (hV x hx.2 hP)

protected theorem isClosed (h : IsOpenIn U P) (hP : IsClosed (P : Set E)) : IsClosed (U : Set E) := by
  rw [← Subgroup.map_subgroupOf_eq_of_le h.le]
  exact hP.isClosedMap_subtype_val _ ((U.subgroupOf P).isClosed_of_isOpen h.isOpen)

variable [CompactSpace E]

theorem finiteIndex (h : IsOpenIn U P) (hP : IsClosed (P : Set E)) : (U.subgroupOf P).FiniteIndex :=
  have := compactSpace_of_isClosed hP
  finiteIndex_of_isOpen h.isOpen

theorem relIndex_ne_zero (h : IsOpenIn U P) (hP : IsClosed (P : Set E)) : U.relIndex P ≠ 0 :=
  (h.finiteIndex hP).index_ne_zero

theorem exists_relIndex_eq (p : ℕ) [Fact p.Prime] [IsProP p P] (h : IsOpenIn U P)
    (hP : IsClosed (P : Set E)) : ∃ n, U.relIndex P = p ^ n :=
  have := compactSpace_of_isClosed hP
  IsProP.exists_index_eq p h.isOpen

protected theorem map [T2Space E'] (h : IsOpenIn U P) (hP : IsClosed (P : Set E)) (f : E →ₜ* E') :
    IsOpenIn (U.map f.toMonoidHom) (P.map f.toMonoidHom) := by
  have := compactSpace_of_isClosed hP
  refine ⟨Subgroup.map_mono h.le, isOpen_of_isOpen_comap
    (restrict f (U := P) fun _ => Subgroup.mem_map_of_mem f.toMonoidHom)
    (f.toMonoidHom.subgroupMap_surjective P) (Subgroup.isOpen_mono (fun x hx => ?_) h.isOpen)⟩
  exact ⟨x, hx, rfl⟩

variable [TotallyDisconnectedSpace E]

theorem exists_openNormal (h : IsOpenIn U P) : ∃ N : OpenNormalSubgroup E, N.toSubgroup ⊓ P ≤ U := by
  obtain ⟨s, hs, hU⟩ := h.exists_nhds
  exact (exists_openNormal_subset hs).imp fun N hN x hx => hU x (hN hx.1) hx.2

protected theorem normalCore [P.Normal] (h : IsOpenIn U P) : IsOpenIn U.normalCore P := by
  obtain ⟨N, hN⟩ := h.exists_openNormal
  exact (of_isOpen (V := N.toSubgroup) N.isOpen P).mono (Subgroup.normal_le_normalCore.2 hN)
    (U.normalCore_le.trans h.le)

theorem exists_openNormal_commutator_le [P.Normal] (h : IsOpenIn U P) :
    ∃ N : OpenNormalSubgroup E, ⁅N.toSubgroup, P⁆ ≤ U :=
  h.exists_openNormal.imp fun _ => (Subgroup.commutator_le_inf _ _).trans

theorem isOpen_normalizer [P.Normal] (h : IsOpenIn U P) :
    IsOpen (Subgroup.normalizer (U : Set E) : Set E) := by
  obtain ⟨N, hN⟩ := h.exists_openNormal_commutator_le
  have key : ∀ e ∈ N.toSubgroup, ∀ x ∈ U, e * x * e⁻¹ ∈ U := fun e he x hx =>
    (U.mul_mem_cancel_right (U.inv_mem hx)).1 (hN (Subgroup.commutator_mem_commutator he (h.le hx)))
  refine Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun e he x => ⟨key e he x, fun hx => ?_⟩) N.isOpen
  simpa [mul_assoc] using key _ (inv_mem he) _ hx

end IsOpenIn

theorem isOpenIn_top_iff : IsOpenIn U ⊤ ↔ IsOpen (U : Set E) :=
  ⟨fun h => h.isOpen_comap (.id E) fun _ => trivial, fun h => by simpa using IsOpenIn.of_isOpen h ⊤⟩

end MainClauses.AnabelianReciprocity.Tower
