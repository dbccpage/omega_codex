import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level
import Gln.AnabelianGeometry.CoveringTowers.Surface.DerivedRank
import Gln.AnabelianGeometry.CoveringTowers.Surface.FixedVectors

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Surface

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {W : Subgroup E} {x : E}

theorem isClosed_normalizer (hW : IsClosed (W : Set E)) :
    IsClosed (Subgroup.normalizer (W : Set E) : Set E) := by
  have key {e : E} (he : e ∈ (Subgroup.normalizer (W : Set E)).topologicalClosure) {w : E}
      (hw : w ∈ W) : e * w * e⁻¹ ∈ W :=
    closure_minimal (t := (fun e => e * w * e⁻¹) ⁻¹' W) (fun _ h => (h w).1 hw)
      (hW.preimage (by fun_prop)) he
  exact isClosed_of_closure_subset fun e he w =>
    ⟨key he, fun h => by simpa [mul_assoc] using key (Subgroup.inv_mem _ he) h⟩

theorem mem_derived_of_forall_isOpen [CompactSpace E] [TotallyDisconnectedSpace E]
    (h : ∀ U : Subgroup E, IsOpen (U : Set E) → W ≤ U → x ∈ derived U 1) : x ∈ derived W 1 := by
  refine Profinite.mem_of_forall_mem_sup (isClosed_derived_succ W 0) fun N => ?_
  have := derived_comap_le (Profinite.quotientMap N.toSubgroup)
    (W.map (Profinite.quotientMap N.toSubgroup).toMonoidHom) 1
  rw [← map_derived, Subgroup.comap_map_eq, Subgroup.comap_map_eq, Profinite.ker_quotientMap] at this
  exact this (h _ (Subgroup.isOpen_mono le_sup_right N.isOpen) le_sup_left)

end Surface

variable {p g k : ℕ} [Fact p.Prime]

namespace SurfaceGroup

variable {W H : Subgroup (SurfaceGroup p g)} {x y : SurfaceGroup p g} {i n : ℕ}

theorem mem_derived_of_pow_mem (hg : 2 ≤ g) (hx : x ∈ W) (hn : n ≠ 0) (h : x ^ n ∈ derived W i) :
    x ∈ derived W i := by
  induction i generalizing W with
  | zero => exact hx
  | succ i ih =>
    rw [add_comm, ← derived_derived] at h ⊢
    refine ih (Surface.mem_derived_of_forall_isOpen fun U hU hWU => ?_) h
    replace h := derived_mono hWU 1 (derived_le (isClosed_derived_succ W 0) i h)
    obtain ⟨θ, hθ, hrange⟩ := exists_embedding (by omega) hU
    obtain ⟨u, rfl⟩ := hrange.ge (hWU hx)
    have key (v) : θ.toMonoidHom v ∈ derived θ.toMonoidHom.range 1 ↔ (abelianize p _ v).toAdd = 0 := by
      rw [MonoidHom.range_eq_map, ← map_derived, Subgroup.mem_map_iff_mem hθ, ← ker_abelianize]
      rfl
    rw [hrange] at key
    rw [← map_pow, key, map_pow, toAdd_pow] at h
    exact (key u).2 ((smul_eq_zero.1 h).resolve_left hn)

theorem exists_index_eq_zero (hg : 2 ≤ g) (x y : SurfaceGroup p g) :
    ∃ H : Subgroup (SurfaceGroup p g), IsClosed (H : Set (SurfaceGroup p g)) ∧ H.index = 0 ∧
      derived ⊤ 1 ≤ H ∧ x ∈ H ∧ y ∈ H := by
  let A := Matrix.of ![(abelianize p g x).toAdd, (abelianize p g y).toAdd]
  obtain ⟨c, hc, hne⟩ : ∃ c, A.mulVecLin c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have := card_le_of_injective _ A.mulVecLin ((injective_iff_map_eq_zero _).2 h)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  let f : SurfaceGroup p g →ₜ* Multiplicative ℤ_[p] :=
    ⟨.mk' (fun u => .ofAdd ((abelianize p g u).toAdd ⬝ᵥ c)) (by simp),
      continuous_ofAdd.comp ((continuous_toAdd.comp (abelianize p g).continuous).dotProduct
        continuous_const)⟩
  refine ⟨_, Profinite.isClosed_ker f, ?_, derived_one_le_ker f ⊤, congrFun hc 0, congrFun hc 1⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h : (abelianize p g _).toAdd ⬝ᵥ c = 0 := f.toMonoidHom.ker.pow_index_mem (gen p g i)
  rw [map_pow, toAdd_pow, smul_dotProduct] at h
  exact (smul_eq_zero.1 h).resolve_right (by simpa using hi)

theorem mem_derived_of_commutator_mem (hg : 2 ≤ g) (hW : IsClosed (W : Set (SurfaceGroup p g)))
    (hH : IsClosed (H : Set (SurfaceGroup p g))) (hindex : H.index = 0) (hWH : W ≤ H) (hyH : y ∈ H)
    (hy : y ∈ Subgroup.normalizer (W : Set (SurfaceGroup p g))) (horder : ∀ n : ℕ, y ^ n ∈ W → n = 0)
    (hx : x ∈ W) (h : y * x * y⁻¹ * x⁻¹ ∈ derived W 1) : x ∈ derived W 1 := by
  have hpow (n : ℕ) : y ^ n * x * (y ^ n)⁻¹ * x⁻¹ ∈ derived W 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      convert mul_mem (conj_mem_derived (fun w => (hy w).1) ih) h using 1
      group
  refine Surface.mem_derived_of_forall_isOpen fun U hU hWU => ?_
  obtain ⟨m, hm⟩ := IsProP.exists_pow_mem p hU y
  let K := H ⊓ U ⊓ .normalizer (W : Set (SurfaceGroup p g))
  have hK : IsClosed (K : Set (SurfaceGroup p g)) :=
    (hH.inter (U.isClosed_of_isOpen hU)).inter (Surface.isClosed_normalizer hW)
  have hWK : W ≤ K := le_inf (le_inf hWH hWU) Subgroup.le_normalizer
  have := Profinite.compactSpace_of_isClosed hK
  have : (W.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right
  have hproj := isProjective (by omega) hK
    (zero_dvd_iff.1 (hindex ▸ Subgroup.index_dvd_of_le fun _ h => h.1.1))
  refine derived_mono (U := K) (fun _ h => h.1.2) 1 <| (mem_derived_top_iff hK).1 <|
    hproj.mem_derived (W := W.subgroupOf K) (x := ⟨x, hWK hx⟩)
      (y := ⟨y ^ p ^ m, ⟨H.pow_mem hyH _, hm⟩, Subgroup.pow_mem _ hy _⟩)
      (hW.preimage continuous_subtype_val) (fun n hn => ?_) hx ?_
  · exact (mul_eq_zero.1 (horder (p ^ m * n) (pow_mul y _ _ ▸ hn))).resolve_left (NeZero.ne _)
  · rw [derived_subgroupOf hK hWK]
    exact hpow _

theorem mem_derived_succ_of_commutator_mem (hg : 2 ≤ g) (hy : y ∉ derived ⊤ i) (hx : x ∈ derived ⊤ i)
    (h : y * x * y⁻¹ * x⁻¹ ∈ derived ⊤ (i + 1)) : x ∈ derived ⊤ (i + 1) := by
  have hi : 1 ≤ i := Nat.pos_of_ne_zero (by rintro rfl; exact hy trivial)
  obtain ⟨H, hH, hindex, hle, -, hyH⟩ := exists_index_eq_zero hg x y
  exact mem_derived_of_commutator_mem hg (isClosed_derived_top i) hH hindex
    ((derived_antitone isClosed_univ hi).trans hle) hyH ((Subgroup.normalizer_eq_top _).ge trivial)
    (fun n hn => by_contra fun h => hy (mem_derived_of_pow_mem hg trivial h hn)) hx h

theorem mem_derived_of_forall_commutator_mem (hg : 2 ≤ g) (hk : 2 ≤ k)
    (h : ∀ y, y * x * y⁻¹ * x⁻¹ ∈ derived ⊤ k) : x ∈ derived ⊤ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨y, -, hy⟩ := exists_mem_derived_notMem (p := p) hg i
  obtain ⟨v, hv, hv'⟩ := exists_mem_derived_notMem (p := p) hg (i + 1)
  refine mem_derived_succ_of_commutator_mem hg hy (by_contra fun hx => hv' ?_) (h y)
  exact mem_derived_succ_of_commutator_mem hg hx hv (by simpa [mul_assoc] using inv_mem (h v))

theorem center_quotient_eq_bot (hg : 2 ≤ g) (hk : 2 ≤ k) :
    Subgroup.center (SurfaceGroup p g ⧸ derived (⊤ : Subgroup (SurfaceGroup p g)) k) = ⊥ := by
  refine eq_bot_iff.2 (QuotientGroup.mk_surjective.forall.2 fun x hx => ?_)
  refine (QuotientGroup.eq_one_iff x).2 (mem_derived_of_forall_commutator_mem hg hk fun y => ?_)
  rw [← QuotientGroup.eq_one_iff]
  simp [Subgroup.mem_center_iff.1 hx y]

theorem center_eq_bot (hg : 2 ≤ g) : Subgroup.center (SurfaceGroup p g) = ⊥ := by
  rw [eq_bot_iff, ← IsProP.iInf_derived p (P := ⊤) isClosed_univ]
  exact le_iInf fun k x hx => derived_antitone isClosed_univ (k.le_add_right 2) <|
    mem_derived_of_forall_commutator_mem hg (by omega) fun y => by simp [Subgroup.mem_center_iff.1 hx y]

end SurfaceGroup

namespace Level

variable {G : ProfiniteGrp.{0}} (X : Level p g k G) {W H : Subgroup X.group} {x y : X.group} {i n : ℕ}

omit [Fact p.Prime] in
theorem marking_mem_derived_kernel_iff (hi : i ≤ k) (u : SurfaceGroup p g) :
    X.marking u ∈ derived X.kernel i ↔ u ∈ derived ⊤ i := by
  change u ∈ (derived X.kernel i).comap X.marking.toMonoidHom ↔ _
  rw [← X.range_marking, MonoidHom.range_eq_map, ← map_derived,
    Subgroup.comap_map_eq_self (X.ker_marking.le.trans (derived_antitone isClosed_univ hi))]

omit [Fact p.Prime] in
theorem marking_mem_derived_one_iff (hk : 1 ≤ k) (hW : derived X.kernel (k - 1) ≤ W)
    (hWX : W ≤ X.kernel) (u : SurfaceGroup p g) :
    X.marking u ∈ derived W 1 ↔ u ∈ derived (W.comap X.marking.toMonoidHom) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change u ∈ (derived W 1).comap X.marking.toMonoidHom ↔ _
  rw [comap_derived _ (hWX.trans X.range_marking.ge), X.ker_marking, sup_of_le_left]
  exact derived_mono (U := derived ⊤ k) (V := W.comap X.marking.toMonoidHom)
    (fun v hv => hW ((X.marking_mem_derived_kernel_iff k.le_succ v).2 hv)) 1

theorem exists_relIndex_eq_zero (hg : 2 ≤ g) (hk : 1 ≤ k) (hx : x ∈ X.kernel) (hy : y ∈ X.kernel) :
    ∃ H : Subgroup X.group, IsClosed (H : Set X.group) ∧ H ≤ X.kernel ∧ H.relIndex X.kernel = 0 ∧
      derived X.kernel 1 ≤ H ∧ x ∈ H ∧ y ∈ H := by
  rw [← X.range_marking] at hx hy ⊢
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨H, hH, hindex, hle, hx, hy⟩ := SurfaceGroup.exists_index_eq_zero hg x y
  refine ⟨_, Profinite.isClosed_map X.marking hH, H.map_le_range _, ?_, ?_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
  · rwa [← Subgroup.index_comap, Subgroup.comap_map_eq_self
      (X.ker_marking.le.trans ((derived_antitone isClosed_univ hk).trans hle))]
  · rw [MonoidHom.range_eq_map, ← map_derived]
    exact Subgroup.map_mono hle

theorem mem_derived_of_commutator_mem (hg : 2 ≤ g) (hW : IsClosed (W : Set X.group))
    (hlast : derived X.kernel (k - 1) ≤ W) (hH : IsClosed (H : Set X.group)) (hHX : H ≤ X.kernel)
    (hindex : H.relIndex X.kernel = 0) (hWH : W ≤ H) (hyH : y ∈ H)
    (hy : y ∈ Subgroup.normalizer (W : Set X.group)) (horder : ∀ n : ℕ, y ^ n ∈ W → n = 0)
    (hx : x ∈ W) (h : y * x * y⁻¹ * x⁻¹ ∈ derived W 1) : x ∈ derived W 1 := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact X.derived_kernel_eq_bot.le.trans bot_le (hHX (hWH hx))
  obtain ⟨x, rfl : X.marking x = _⟩ := X.range_marking.ge (hHX (hWH hx))
  obtain ⟨y, rfl : X.marking y = _⟩ := X.range_marking.ge (hHX hyH)
  simp only [← map_inv, ← map_mul, ← map_pow] at h horder
  rw [X.marking_mem_derived_one_iff hk hlast (hWH.trans hHX)] at h ⊢
  rw [← X.range_marking, ← Subgroup.index_comap] at hindex
  exact SurfaceGroup.mem_derived_of_commutator_mem hg (hW.preimage X.marking.continuous)
    (hH.preimage X.marking.continuous) hindex (Subgroup.comap_mono hWH) hyH
    (Subgroup.le_normalizer_comap X.marking.toMonoidHom hy) horder hx h

theorem eq_one_of_commute (hg : 2 ≤ g) (hy : y ∈ X.kernel) (hy' : y ∉ derived X.kernel (k - 1))
    (hx : x ∈ derived X.kernel (k - 1)) (h : Commute y x) : x = 1 := by
  obtain _ | k := k
  · exact (hy' hy).elim
  obtain ⟨x, rfl : X.marking x = _⟩ := X.range_marking.ge (derived_le X.isClosed_kernel _ hx)
  obtain ⟨y, rfl : X.marking y = _⟩ := X.range_marking.ge hy
  rw [X.marking_mem_derived_kernel_iff (Nat.sub_le ..)] at hx hy'
  exact X.ker_marking.ge (SurfaceGroup.mem_derived_succ_of_commutator_mem hg hy' hx
    (X.ker_marking.le (show X.marking _ = 1 by simp [h.eq])))

theorem eq_one_of_forall_commute (hg : 2 ≤ g) (hk : 2 ≤ k) (hx : x ∈ X.kernel)
    (h : ∀ y ∈ X.kernel, Commute y x) : x = 1 := by
  obtain ⟨x, rfl : X.marking x = _⟩ := X.range_marking.ge hx
  exact X.ker_marking.ge (SurfaceGroup.mem_derived_of_forall_commutator_mem hg hk fun y =>
    X.ker_marking.le (show X.marking _ = 1 by simp [(h _ (X.marking_mem y)).eq]))

theorem exists_surjective_derived (hg : 2 ≤ g) (hi : i < k) (hn : i = 0 → n ≤ 2 * g) :
    ∃ f : derived X.kernel i →ₜ* Multiplicative (Fin n → ℤ_[p]), Function.Surjective f := by
  obtain ⟨f, hf⟩ := SurfaceGroup.exists_surjective_derived (p := p) hg hn
  have := Profinite.compactSpace_of_isClosed (isClosed_derived_top (E := SurfaceGroup p g) i)
  let m := Profinite.restrict X.marking fun u => (X.marking_mem_derived_kernel_iff hi.le u).2
  have hm : Function.Surjective m := fun ⟨x, hx⟩ => by
    obtain ⟨u, rfl⟩ := X.range_marking.ge (derived_le X.isClosed_kernel _ hx)
    exact ⟨⟨u, (X.marking_mem_derived_kernel_iff hi.le u).1 hx⟩, rfl⟩
  refine ⟨Profinite.descend m hm f fun u hu => ?_, hf.forall.2 fun u => ⟨m u, Profinite.descend_apply ..⟩⟩
  exact derived_one_le_ker f ⊤ ((mem_derived_top_iff (isClosed_derived_top i)).2
    (derived_antitone (U := ⊤) isClosed_univ hi (X.ker_marking.le (congrArg Subtype.val hu))))

end Level

end MainClauses.AnabelianReciprocity.Tower
