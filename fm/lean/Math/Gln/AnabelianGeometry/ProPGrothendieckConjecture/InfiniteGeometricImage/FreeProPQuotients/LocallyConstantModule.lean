import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MeanStatements

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology
variable {p : ℕ} {B S M N : Type} [Group B] [TopologicalSpace B] [TopologicalSpace S] [MulAction B S] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N}
theorem IsSmoothPrimaryTorsion.lc [IsTopologicalGroup B] (h : IsSmoothPrimaryTorsion p ρ) {X : Type} [TopologicalSpace X] {g : X → B} {m : X → M} (cg : Continuous g) (cm : IsLocallyConstant m) : IsLocallyConstant fun x => ρ (g x) (m x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, ρ ((g x)⁻¹ * g y) (m x) = m x := ((h (m x)).1.preimage (continuous_const.mul cg)).mem_nhds (by simp)
  filter_upwards [this, cm.eventually_eq x] with y a b
  rw [b, ← a, ← Module.End.mul_apply (ρ (g x)), ← map_mul, mul_inv_cancel_left, a]
theorem isLocallyConstant_of_uncurry {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {f : X → Y → A} (h : IsLocallyConstant f.uncurry) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x) (P := fun a y => f a y = f x y) fun y _ =>
    ((h.eventually_eq (x, y)).and ((h.comp_continuous (continuous_const.prodMk continuous_snd) : IsLocallyConstant fun a : X × Y => f x a.2).eventually_eq (x, y))).mono fun _ o => o.1.trans o.2.symm
  exact this.mono fun a o => funext fun y => o y trivial
theorem isLocallyConstant_uncurry_of_apply {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y → A} (h : IsLocallyConstant f) (h' : ∀ x, IsLocallyConstant (f x)) : IsLocallyConstant f.uncurry := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨x, y⟩ => ?_
  filter_upwards [(h.eventually_eq x).prod_nhds ((h' x).eventually_eq y)] with a o
  exact (congrFun o.1 _).trans o.2
theorem isLocallyConstant_top_iff {A : Type} {u : B → A} : IsLocallyConstant (fun g : (⊤ : Subgroup B) => u g) ↔ IsLocallyConstant u :=
  ⟨fun h => h.comp_continuous (f := fun g : B => (⟨g, trivial⟩ : (⊤ : Subgroup B))) (continuous_id.subtype_mk _), fun h => h.comp_continuous continuous_subtype_val⟩
theorem z1_top {d : B → M} : Z1 ⊤ ρ d ↔ IsLocallyConstant d ∧ ∀ g h, d (g * h) = d g + ρ g (d h) := by simp [Z1, isLocallyConstant_top_iff]
theorem isCoboundaryOn_top_iff {c} {u : B → M} : IsCoboundaryOn ⊤ ρ c u ↔ IsLocallyConstant u ∧ ∀ g h, c g h = u g + ρ g (u h) - u (g * h) := by simp [IsCoboundaryOn, isLocallyConstant_top_iff]
theorem IsCoboundaryOn.le {K K' : Subgroup B} {c} {u : B → M} (h : IsCoboundaryOn K ρ c u) (l : K' ≤ K) : IsCoboundaryOn K' ρ c u := ⟨h.1.comp_continuous (continuous_inclusion l), fun g a k b => h.2 g (l a) k (l b)⟩
theorem IsSmoothPrimaryTorsion.of_surj (h : IsSmoothPrimaryTorsion p ρ) [IsTopologicalGroup B] (π : M →+ N) (s : Function.Surjective π) (e : ∀ g m, π (ρ g m) = τ g (π m)) : IsSmoothPrimaryTorsion p τ := s.forall.2 fun m =>
  ⟨by simp only [← e]; exact ((h.lc continuous_id (.const m)).comp π).isOpen_fiber (π m), (h m).2.imp fun n o => by rw [← map_nsmul, o, map_zero]⟩
theorem IsSmoothPrimaryTorsion.of_inj (h : IsSmoothPrimaryTorsion p τ) (π : M →+ N) (s : Function.Injective π) (e : ∀ g m, π (ρ g m) = τ g (π m)) : IsSmoothPrimaryTorsion p ρ := fun m =>
  ⟨by simpa only [← e, s.eq_iff] using (h (π m)).1, (h (π m)).2.imp fun n o => s (by rw [map_nsmul, o, map_zero])⟩
theorem IsSmoothPrimaryTorsion.comp {B' : Type} [Group B'] [TopologicalSpace B'] (h : IsSmoothPrimaryTorsion p ρ) (f : B' →* B) (c : Continuous f) : IsSmoothPrimaryTorsion p (ρ.comp f) := fun m => ⟨(h m).1.preimage c, (h m).2⟩
theorem sh_one (h : ∀ m : M, ∃ n, p ^ n • m = 0) : IsSmoothPrimaryTorsion p (1 : Representation ℤ B M) := fun m => ⟨by simp, h m⟩
variable [IsTopologicalGroup B]
theorem exists_obstruction_twoCocycle (h : IsSmoothPrimaryTorsion p τ) (i : M →+ N) (s : Function.Injective i) (e : ∀ g m, i (ρ g m) = τ g (i m)) {u : B → N} (lu : IsLocallyConstant u) (o : ∀ g k, u g + τ g (u k) - u (g * k) ∈ i.range) :
    ∃ c, Z2 ρ c ∧ ∀ g k, i (c g k) = u g + τ g (u k) - u (g * k) := by
  choose c hc using o
  refine ⟨c, ⟨.desc _ i ?_ s, fun g k l => s ?_⟩, hc⟩
  · convert ((lu.comp_continuous continuous_fst).add (h.lc continuous_fst (lu.comp_continuous continuous_snd))).sub (lu.comp_continuous continuous_mul) using 1
    exact funext fun x => hc x.1 x.2
  · simp only [map_add, e, hc, map_sub, map_mul, Module.End.mul_apply, mul_assoc]; abel
variable [ContinuousSMul B S] (S ρ) in
def fn : Representation ℤ B (LocallyConstant S M) where
  toFun g := { toFun := fun f => (f.comap ⟨(g⁻¹ • ·), continuous_const_smul _⟩).map (ρ g), map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
variable [ContinuousSMul B S]
@[simp] theorem fn_apply (g : B) (f : LocallyConstant S M) (s : S) : fn S ρ g f s = ρ g (f (g⁻¹ • s)) := rfl
theorem IsSmoothPrimaryTorsion.d0 (h : IsSmoothPrimaryTorsion p ρ) {w : S → M} (l : IsLocallyConstant w) : IsLocallyConstant (d0 ρ w).uncurry :=
  (h.lc continuous_fst (l.comp_continuous (continuous_fst.inv.smul continuous_snd))).sub (l.comp_continuous continuous_snd)
omit [TopologicalSpace B] [TopologicalSpace S] [IsTopologicalGroup B] [ContinuousSMul B S] in
theorem d1_d0 (w : S → M) : d1 ρ (d0 ρ w) = 0 := by ext; simp [d1, d0, mul_smul]
theorem IsSmoothPrimaryTorsion.fn [CompactSpace S] (h : IsSmoothPrimaryTorsion p ρ) : IsSmoothPrimaryTorsion p (fn S ρ) := fun f => by
  refine ⟨?_, ?_⟩
  · convert (isLocallyConstant_of_uncurry (h.d0 f.isLocallyConstant)).isOpen_fiber 0 using 3
    simp [LocallyConstant.ext_iff, funext_iff, V.d0, sub_eq_zero]
  · choose n hn using fun m => (h m).2
    obtain ⟨k, hk⟩ := (f.range_finite.image n).bddAbove
    refine ⟨k, LocallyConstant.ext fun s => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hk ⟨_, ⟨s, rfl⟩, rfl⟩)
    change p ^ _ • f s = 0
    rw [pow_add, mul_nsmul, hn, nsmul_zero]
end ProPGrothendieck.SO.V
namespace ProPGrothendieck.SO.V
open Subgroup AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B]
theorem profinite_of_isClosed₃ {U : Subgroup B} (h : IsClosed (U : Set B)) : MeasureValuedCocycles.Pf U := { toCompactSpace := isCompact_iff_compactSpace.1 h.isCompact }
theorem profinite_t2Space : T2Space B := inferInstance
theorem exists_open_normal_subset₂ {W : Set B} (o : IsOpen W) (m : 1 ∈ W) : ∃ O : Subgroup B, IsOpen (O : Set B) ∧ O.Normal ∧ ↑O ⊆ W :=
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m).elim fun O h => ⟨O.toSubgroup, O.isOpen, inferInstance, h⟩
theorem finiteIndex_of_isOpen_subgroup {U : Subgroup B} (h : IsOpen (U : Set B)) : U.FiniteIndex := @finiteIndex_of_finite_quotient _ _ _ (U.quotient_finite_of_isOpen h)
theorem pro_sub (h : ProP p B) (U : Subgroup B) : ProP p U := fun N o _ => by
  obtain ⟨W, ow, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨O, oo, no, l⟩ := exists_open_normal_subset₂ ow (show ((1 : U) : B) ∈ W from (e.symm ▸ N.one_mem : (1 : U) ∈ Subtype.val ⁻¹' W))
  obtain ⟨n, hn⟩ := h O oo no
  exact ((Nat.dvd_prime_pow Fact.out).1 (hn ▸ (index_dvd_of_le (show O.subgroupOf U ≤ N from fun x a => (e ▸ l a : x ∈ (N : Set U)))).trans (relIndex_dvd_index_of_normal O U))).imp fun _ o => o.2
theorem fg_sub {s : Finset B} (d : Dense (Subgroup.closure (s : Set B) : Set B)) {U : Subgroup B} (o : IsOpen (U : Set B)) : ∃ t : Finset U, Dense (Subgroup.closure (t : Set U) : Set U) := by
  classical
  have := finiteIndex_of_isOpen_subgroup o
  obtain ⟨t, ht⟩ := (inferInstance : Group.FG (U.subgroupOf (Subgroup.closure (s : Set B)))).out
  let f : U.subgroupOf (Subgroup.closure (s : Set B)) →* U := ((Subgroup.closure (s : Set B)).subtype.comp (Subgroup.subtype _)).codRestrict U fun x => x.2
  refine ⟨t.image f, (d.preimage o.isOpenMap_subtype_val).mono fun x m => ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, ht]
  exact ⟨⟨⟨x.1, m⟩, x.2⟩, trivial, rfl⟩
omit [Fact p.Prime] in
theorem profinite_quo (K : Subgroup B) [K.Normal] (c : IsClosed (K : Set B)) : MeasureValuedCocycles.Pf (B ⧸ K) := by
  have : TotallySeparatedSpace (B ⧸ K) := totallySeparatedSpace_iff_exists_isClopen.2 fun x y n => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨O, oo, -, l⟩ := exists_open_normal_subset₂ (c.isOpen_compl.preimage (continuous_mul_right (x⁻¹ * y))) (by simpa [QuotientGroup.eq] using n)
    have o : IsOpen (O.map (QuotientGroup.mk' K) : Set (B ⧸ K)) := QuotientGroup.isOpenMap_coe _ oo
    refine ⟨((x : B ⧸ K)⁻¹ * ·) ⁻¹' O.map (QuotientGroup.mk' K), IsClopen.preimage ⟨isClosed_of_isOpen _ o, o⟩ (continuous_const_mul _), ⟨1, one_mem _, by simp⟩, fun ⟨a, m, e⟩ => l (inv_mem m) (QuotientGroup.eq.1 e)⟩
  exact {}
variable {T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Prop} (H : AV T) {s : Finset B} (h : ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B))
include H h
theorem property_of_finite_subgroup (A : Subgroup B) [Finite A] : T p A := by
  have := profinite_of_isClosed₃ (U := A) (Set.toFinite _).isClosed
  have := Fintype.ofFinite A
  exact H p A Finset.univ (pro_sub h A) (by simp)
include d
theorem property_of_open_subgroup {U : Subgroup B} (o : IsOpen (U : Set B)) : T p U := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U o)
  exact (fg_sub d o).elim fun t ht => H p U t (pro_sub h U) ht
omit H [MeasureValuedCocycles.Pf B] [Fact p.Prime] in
theorem proP_finitelyGenerated_of_surjective {B' : Type} [Group B'] [TopologicalSpace B'] (π : B →* B') (c : Continuous π) (u : Function.Surjective π) : ProP p B' ∧ ∃ t : Finset B', Dense (Subgroup.closure (t : Set B') : Set B') := by
  classical
  refine ⟨fun N o n => by simpa [index_comap_of_surjective N u] using h (N.comap π) (o.preimage c) inferInstance, s.image π, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure]; exact u.denseRange.dense_image c d
theorem proPGroup_quo (K : Subgroup B) [K.Normal] (c : IsClosed (K : Set B)) : T p (B ⧸ K) := by
  have := profinite_quo K c
  obtain ⟨a, t, b⟩ := proP_finitelyGenerated_of_surjective h d (QuotientGroup.mk' K) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective K)
  exact H p _ t a b
end ProPGrothendieck.SO.V
