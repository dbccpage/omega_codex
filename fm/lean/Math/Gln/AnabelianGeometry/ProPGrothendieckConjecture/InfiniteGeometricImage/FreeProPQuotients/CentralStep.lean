import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime]
theorem v2_cen {P : Type} [Group P] [Finite P] (h : IsPGroup p P) (N : Subgroup P) [N.Normal] (n : N ≠ ⊥) : ∃ z ∈ N, orderOf z = p ∧ ∀ g, g * z = z * g := by
  let _ : MulAction P N := MulAction.compHom N (MulAut.conjNormal (H := N))
  have := (nontrivial_iff_ne_bot N).2 n
  obtain ⟨k, k0, hk⟩ := (h.to_subgroup N).nontrivial_iff_card.1 this
  obtain ⟨b, b1, b2⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point N (hk ▸ dvd_pow_self p k0.ne') (a := 1) (fun g => Subtype.ext (show g * 1 * g⁻¹ = 1 by simp))
  have bc : b.1 ∈ N ⊓ center P := ⟨b.2, mem_center_iff.2 fun g => mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (b1 g) : g * b.1 * g⁻¹ = b.1)⟩
  have := (nontrivial_iff_ne_bot (N ⊓ center P)).2 fun e => b2 (Subtype.ext ((mem_bot.1 (e ▸ bc)).symm))
  obtain ⟨j, j0, hj⟩ := (h.to_subgroup (N ⊓ center P)).nontrivial_iff_card.1 this
  obtain ⟨c, o⟩ := exists_prime_orderOf_dvd_card' (G := (N ⊓ center P : Subgroup P)) p (hj ▸ dvd_pow_self p j0.ne')
  exact ⟨c.1, c.2.1, (Subgroup.orderOf_coe c).trans o, fun g => mem_center_iff.1 c.2.2 g⟩
theorem v2_lc {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {φ : X → Y} (c : Continuous φ) (s : Function.Surjective φ) {f : Y → A} (h : IsLocallyConstant (f ∘ φ)) : IsLocallyConstant f :=
  fun S => (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 (h S)
omit hp in
theorem freeQuotient_bot_image {G G' : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group G'] [TopologicalSpace G'] [T2Space G'] (φ : G →* G') (c : Continuous φ) (s : Function.Surjective φ) {K : Subgroup G} (f : IsFreeProPQuotient p K)
    (k : ∀ (P : Type) [Group P] [Finite P] (t : G →* P), IsLocallyConstant t → K ≤ t.ker → φ.ker ≤ t.ker) (k' : K ≤ φ.ker) : IsFreeProPQuotient p (⊥ : Subgroup G') := by
  obtain ⟨n, x, h⟩ := f
  refine ⟨n, φ ∘ x, fun P _ _ q α => ?_⟩
  obtain ⟨t, ⟨a, b, e⟩, u⟩ := h P q α
  have l : ∀ y, φ.liftOfSurjective s ⟨t, k P t a b⟩ (φ y) = t y := fun y => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y
  refine ⟨φ.liftOfSurjective s ⟨t, k P t a b⟩, ⟨v2_lc c s (by convert a using 1; exact funext l), bot_le, funext fun i => (l _).trans (congrFun e i)⟩, fun t' o => ?_⟩
  have := u (t'.comp φ) ⟨o.1.comp_continuous c, fun y m => by simp [MonoidHom.mem_ker.1 (k' m)], o.2.2⟩
  ext y
  obtain ⟨y, rfl⟩ := s y
  rw [l, ← this]; rfl
variable {B B' : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [Group B'] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] (π : B →* B') (cπ : Continuous π) (sπ : Function.Surjective π) {W : Subgroup B} (k : π.ker ≤ W)
include sπ k in
omit [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] in
theorem apply_surjInv_eq {A : Type} {u : B → A} (c : IsRightInvariant₂ W u) (g : B) : u (Function.surjInv sπ (π g)) = u g := by
  have := c g (g⁻¹ * Function.surjInv sπ (π g)) (k (by simp [MonoidHom.mem_ker, Function.surjInv_eq sπ]))
  rwa [mul_inv_cancel_left] at this
include cπ sπ k
theorem classDyingOnMaximalSubgroups_map (om : ClassDyingOnMaximalSubgroups p W) : ClassDyingOnMaximalSubgroups p (W.map π) := by
  obtain ⟨c, z, a, b, ns, sp⟩ := om
  have e : ∀ g h, c (Function.surjInv sπ (π g)) (Function.surjInv sπ (π h)) = c g h := fun g h => by rw [apply_surjInv_eq π sπ k a g, apply_surjInv_eq π sπ k (b g) h]
  refine ⟨fun x y => c (Function.surjInv sπ x) (Function.surjInv sπ y), ⟨v2_lc (φ := Prod.map π π) (cπ.prodMap cπ) (sπ.prodMap sπ) (by convert z.1 using 1; exact funext fun x => e x.1 x.2), ?_⟩, ?_, ?_, fun u d => ?_, fun U o i => ?_⟩
  · intro x y w
    obtain ⟨x, rfl⟩ := sπ x
    obtain ⟨y, rfl⟩ := sπ y
    obtain ⟨w, rfl⟩ := sπ w
    show c _ _ + c _ _ = c _ _ + c _ _
    rw [← map_mul, ← map_mul, e, e, e, e]
    exact z.2 x y w
  · rintro x _ ⟨w, m, rfl⟩
    obtain ⟨x, rfl⟩ := sπ x
    refine funext fun y => ?_
    obtain ⟨y, rfl⟩ := sπ y
    show c _ _ = c _ _
    rw [← map_mul, e, e, a x w m]
  · rintro x y _ ⟨w, m, rfl⟩
    obtain ⟨x, rfl⟩ := sπ x
    obtain ⟨y, rfl⟩ := sπ y
    show c _ _ = c _ _
    rw [← map_mul, e, e, b x y w m]
  · rw [isCoboundaryOn_top_iff] at d
    exact ns (u ∘ π) (isCoboundaryOn_top_iff.2 ⟨d.1.comp_continuous cπ, fun g h => by
      have := d.2 (π g) (π h)
      rw [e, ← map_mul] at this
      exact this⟩)
  · obtain ⟨l, u, cu, du⟩ := sp (U.comap π) (o.preimage cπ) (by rw [index_comap_of_surjective _ sπ]; exact i)
    have e' : ∀ g, u (Function.surjInv sπ (π g)) = u g := apply_surjInv_eq π sπ k cu
    have := profinite_of_isClosed₃ (isClosed_of_isOpen (U.comap π) (o.preimage cπ))
    refine ⟨map_le_iff_le_comap.2 l, fun x => u (Function.surjInv sπ x), ?_, v2_lc (φ := fun g : U.comap π => (⟨π g, g.2⟩ : U)) ((cπ.comp continuous_subtype_val).subtype_mk _) (fun x => (sπ x.1).elim fun g t => ⟨⟨g, by simp [t]⟩, Subtype.ext t⟩)
      (by convert du.1 using 1; exact funext fun g => e' g), ?_⟩
    · rintro x _ ⟨w, m, rfl⟩
      obtain ⟨x, rfl⟩ := sπ x
      show u _ = u _
      rw [← map_mul, e', e', cu x w m]
    · intro x mx y my
      obtain ⟨x, rfl⟩ := sπ x
      obtain ⟨y, rfl⟩ := sπ y
      show c _ _ = u _ + u _ - u _
      rw [← map_mul, e, e', e', e']
      exact du.2 x mx y my
omit cπ sπ k
theorem v2_kill {C : Set B} (hC : ∀ c ∈ C, c ^ p = 1) {U : Subgroup B} (oU : IsOpen (U : Set B)) (le : (normalClosure C).topologicalClosure ≤ U) {l : B → ℂ_[p]} (hl : IsZeroExtendedHom U l) : ∀ y ∈ (normalClosure C).topologicalClosure, l y = 0 := by
  have l1 : l 1 = 0 := by simpa using hl.2.2 1 (one_mem _) 1 (one_mem _)
  have pw : ∀ x ∈ U, ∀ n : ℕ, l (x ^ n) = n * l x := fun x m n => by
    induction n with
    | zero => simp [l1]
    | succ n i => rw [pow_succ, hl.2.2 _ (pow_mem m n) _ m, i]; push_cast; ring
  have iv : ∀ x ∈ U, l x = 0 → l x⁻¹ = 0 := fun x a b => by
    have := hl.2.2 _ a _ (inv_mem a)
    rw [mul_inv_cancel, l1, b, zero_add] at this
    exact this.symm
  let K : Subgroup B :=
    { carrier := {y | y ∈ U ∧ l y = 0}
      one_mem' := ⟨one_mem _, l1⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, (hl.2.2 _ a.1 _ b.1).trans (by rw [a.2, b.2, add_zero])⟩
      inv_mem' := fun a => ⟨inv_mem a.1, iv _ a.1 a.2⟩ }
  have cK : IsClosed (K : Set B) := (isClosed_of_isOpen U oU).inter (isClosed_eq hl.1 continuous_const)
  have : normalClosure C ≤ K := (closure_le _).2 fun x m => by
    have mU : x ∈ U := le (le_topologicalClosure _ (subset_closure m))
    obtain ⟨c, mc, cj⟩ := Group.mem_conjugatesOfSet_iff.1 m
    obtain ⟨g, rfl⟩ := isConj_iff.1 cj
    have := pw _ mU p
    rw [conj_pow, hC c mc, mul_one, mul_inv_cancel, l1] at this
    exact ⟨mU, (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hp.out.ne_zero)⟩
  exact fun y m => (topologicalClosure_minimal _ this cK m).2
variable (ta : TA) {s : Finset B} (h : ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B)) (K : ∀ U : Subgroup B, IsOpen (U : Set B) → π.ker ≤ U → ∀ l : B → ℂ_[p], IsZeroExtendedHom U l → ∀ y ∈ π.ker, l y = 0)
include cπ sπ k ta h d K
theorem v2_rk (oW : IsOpen (W : Set B)) : Module.finrank ℂ_[p] (HomomorphismSpan p W) = Module.finrank ℂ_[p] (HomomorphismSpan p (W.map π)) := Nat.cast_injective (R := ℂ_[p]) (by
  obtain ⟨h', s', d'⟩ := proP_finitelyGenerated_of_surjective h d π cπ sπ
  have o' : IsOpen (W.map π : Set B') := by
    have := (comap_map_eq_self k).symm ▸ oW
    exact (cπ.isClosedMap.isQuotientMap cπ sπ).isOpen_preimage.1 this
  obtain ⟨-, a, b⟩ := ta p B' s' h' d' (W.map π) (W.map π) le_rfl o' le_normalizer
  rw [← a, ← (ta p B s h d W W le_rfl oW le_normalizer).2.1, ← (b 1 (one_mem _)).2.2.2 B π 1 cπ (by rw [MonoidHom.range_eq_top.2 sπ]; exact le_top) (map_one π) (by rw [comap_map_eq_self k]; exact K W oW k), comap_map_eq_self k])
theorem noLefschetzNumberOff_map {F V : Subgroup B} (oF : IsOpen (F : Set B)) (nF : F.Normal) (l : V ≤ W) (lz : NoLefschetzNumberOff p W F) : NoLefschetzNumberOff p (W.map π) (V.map π) := by
  intro O le o n g' hg
  obtain ⟨g, rfl⟩ := sπ g'
  obtain ⟨h', s', d'⟩ := proP_finitelyGenerated_of_surjective h d π cπ sπ
  have hg' : g ∉ W := fun m => hg ⟨g, m, rfl⟩
  have oU : IsOpen (O.comap π : Set B) := o.preimage cπ
  have lU : O.comap π ≤ W := (comap_mono (le.trans (map_mono l))).trans (comap_map_eq_self k).le
  have nU : (O.comap π).Normal := n.comap π
  rw [← ((ta p B' s' h' d' O O le_rfl o le_normalizer).2.2 (π g) (by simp [normalizer_eq_top])).2.2.2 B π g cπ (by rw [MonoidHom.range_eq_top.2 sπ]; exact le_top) rfl (K _ oU (ker_le_comap π O))]
  have oI : IsOpen ((O.comap π ⊓ F : Subgroup B) : Set B) := oU.inter oF
  have t := ((ta p B s h d (O.comap π) (O.comap π ⊓ F) inf_le_left oI (le_top.trans (normalizer_eq_top _).ge)).2.2 g ⟨(normalizer_eq_top _).ge (mem_top g), (normalizer_eq_top _).ge (mem_top g)⟩).1
  have := finiteIndex_of_isOpen_subgroup oI
  have := Fintype.ofFinite (O.comap π ⧸ (O.comap π ⊓ F).subgroupOf (O.comap π))
  have e : ∀ q : O.comap π ⧸ (O.comap π ⊓ F).subgroupOf (O.comap π), tk p (O.comap π ⊓ F) (g * q.out.1) = 1 := fun q => lz _ inf_le_right oI inferInstance (g * q.out.1) fun m => hg' ((mul_mem_cancel_right (lU q.out.2)).1 m)
  rw [finsum_congr e, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← index_eq_card, nsmul_one] at t
  exact (mul_eq_left₀ (Nat.cast_ne_zero.2 FiniteIndex.index_ne_zero)).1 t
omit cπ sπ k ta h d K [MeasureValuedCocycles.Pf B'] [TopologicalSpace B'] [Group B']
theorem v2_w1 (h : ProP p B) {F W : Subgroup B} (o : IsOpen (F : Set B)) (nF : F.Normal) (nW : W.Normal) (le : F ≤ W) (ne : F ≠ W) :
    ∃ (V : Subgroup B) (b : B), V.Normal ∧ F ≤ V ∧ V ≤ W ∧ b ∉ F ∧ F.relIndex V = p ∧ (∀ c, b⁻¹ * c ∈ F → c ∈ V) ∧ ∀ g c, b⁻¹ * c ∈ F → b⁻¹ * (g * c * g⁻¹) ∈ F := by
  have := F.quotient_finite_of_isOpen o
  have : (W.map (QuotientGroup.mk' F)).Normal := nW.map _ (QuotientGroup.mk'_surjective F)
  obtain ⟨z, zN, zo, zc⟩ := v2_cen (isPGroup_quotient_of_isOpen h o) (W.map (QuotientGroup.mk' F)) fun e => ne (le_antisymm le fun y m => (QuotientGroup.eq_one_iff y).1 (mem_bot.1 (e ▸ mem_map_of_mem _ m)))
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
  have nz : (zpowers (b : B ⧸ F)).Normal := ⟨by
    rintro _ ⟨j, rfl⟩ g
    exact ⟨j, (mul_inv_eq_iff_eq_mul.2 (Commute.zpow_right (zc g) j).eq).symm⟩⟩
  have q : ∀ c, b⁻¹ * c ∈ F ↔ (b : B ⧸ F) = c := fun c => QuotientGroup.eq.symm
  have fb : F = (⊥ : Subgroup (B ⧸ F)).comap (QuotientGroup.mk' F) := by rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  refine ⟨(zpowers (b : B ⧸ F)).comap (QuotientGroup.mk' F), b, nz.comap _, fun y m => ?_, ?_, fun m => ?_, ?_, fun c m => ?_, fun g c m => ?_⟩
  · show (y : B ⧸ F) ∈ zpowers _
    rw [(QuotientGroup.eq_one_iff y).2 m]; exact one_mem _
  · exact (comap_mono (zpowers_le.2 zN)).trans (comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact le)).le
  · rw [(QuotientGroup.eq_one_iff b).2 m, orderOf_one] at zo; exact hp.out.one_lt.ne zo
  · exact (congrArg (fun H : Subgroup B => H.relIndex _) fb).trans (by rw [relIndex_comap, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective F), relIndex_bot_left, Nat.card_zpowers, zo])
  · show (c : B ⧸ F) ∈ zpowers _
    rw [← (q c).1 m]; exact mem_zpowers _
  · rw [q] at m ⊢
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← m, zc, mul_inv_cancel_right]
omit hp [MeasureValuedCocycles.Pf B] [TopologicalSpace B] [Group B]
theorem v2_ind (ta : TA) (c1 : C1) (v1 : V1) (n : ℕ) : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] (s : Finset B), ProP p B → Dense (Subgroup.closure (s : Set B) : Set B) →
    ∀ F : Subgroup B, IsOpen (F : Set B) → F.Normal → IsFreeProPQuotient p (⊥ : Subgroup F) → F.index ≤ n → p ≠ 2 → ∀ W ≥ F, W.Normal → NoLefschetzNumberOff p W F → ClassDyingOnMaximalSubgroups p W → Module.finrank ℂ_[p] (HomomorphismSpan p W) ≤ 1 := by
  induction n with
  | zero => exact fun p _ B _ _ _ s h d F o _ _ i => absurd (Nat.le_zero.1 i) (finiteIndex_of_isOpen_subgroup o).index_ne_zero
  | succ n ih =>
    intro p hp B _ _ _ s h d F o nF f i p2 W le nW lz om
    by_cases ne : F = W
    · subst ne; exact v1 p B s h d F o nF f p2 lz om
    obtain ⟨V, b, nV, l1, l2, bF, ri, cV, cj⟩ := v2_w1 h o nF nW le ne
    have oV : IsOpen (V : Set B) := isOpen_mono l1 o
    have oW : IsOpen (W : Set B) := isOpen_mono le o
    have bV : b ∈ V := cV b (by simp)
    have := profinite_of_isClosed₃ (isClosed_of_isOpen V oV)
    have fr := property_of_open_subgroup c1 h d oV (F.subgroupOf V) (o.preimage continuous_subtype_val) inferInstance
      (freeQuotient_bot_of_mulEquiv (subgroupOfEquivOfLe l1).symm ((continuous_subtype_val.subtype_mk _).subtype_mk _) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) f) ri ⟨b, bV⟩ bF
    obtain ⟨C, hC⟩ : ∃ C : Set B, C = {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : Subgroup B, N = (normalClosure C).topologicalClosure := ⟨_, rfl⟩
    have cN : IsClosed (N : Set B) := hN ▸ isClosed_topologicalClosure _
    have nN : N.Normal := hN ▸ is_normal_topologicalClosure _
    have NV : N ≤ V := hN ▸ topologicalClosure_minimal _ (normalClosure_le_normal fun c m => cV c (hC ▸ m : c ∈ {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}).2) (isClosed_of_isOpen V oV)
    have := profinite_quo N cN
    have cπ : Continuous (QuotientGroup.mk' N) := QuotientGroup.continuous_mk
    have sπ := QuotientGroup.mk'_surjective N
    have kπ : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
    have K : ∀ U : Subgroup B, IsOpen (U : Set B) → (QuotientGroup.mk' N).ker ≤ U → ∀ l : B → ℂ_[p], IsZeroExtendedHom U l → ∀ y ∈ (QuotientGroup.mk' N).ker, l y = 0 := fun U oU lU l hl => by
      rw [kπ, hN] at lU ⊢
      exact v2_kill (fun c m => (hC ▸ m : c ∈ {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}).1) oU lU hl
    obtain ⟨h', s', d'⟩ := proP_finitelyGenerated_of_surjective h d (QuotientGroup.mk' N) cπ sπ
    have kW := kπ.le.trans (NV.trans l2)
    rw [v2_rk _ cπ sπ kW ta h d K oW]
    refine ih p (B ⧸ N) s' h' d' (V.map (QuotientGroup.mk' N)) (QuotientGroup.isOpenMap_coe _ oV) (nV.map _ sπ) ?_ ?_ p2 _ (map_mono l2) (nW.map _ sπ) (noLefschetzNumberOff_map _ cπ sπ kW ta h d K o nF l2 lz) (classDyingOnMaximalSubgroups_map _ cπ sπ kW om)
    · refine freeQuotient_bot_image ((QuotientGroup.mk' N).subgroupMap V) ((cπ.comp continuous_subtype_val).subtype_mk _) ((QuotientGroup.mk' N).subgroupMap_surjective V) fr (fun P _ _ t lt kt y my => ?_) ((closure_le _).2 fun c m => ?_)
      · have oK : IsOpen ((t.ker.map V.subtype : Subgroup B) : Set B) := oV.isOpenMap_subtype_val _ (lt.isOpen_fiber 1)
        have : N ≤ t.ker.map V.subtype := hN ▸ topologicalClosure_minimal _ ((closure_le _).2 fun x m => by
          obtain ⟨c, mc, j⟩ := Group.mem_conjugatesOfSet_iff.1 m
          obtain ⟨g, rfl⟩ := isConj_iff.1 j
          rw [hC] at mc
          have m2 := cj g c mc.2
          exact ⟨⟨g * c * g⁻¹, cV _ m2⟩, kt (subset_closure ⟨Subtype.ext (by simp [conj_pow, mc.1]), m2⟩), rfl⟩) (isClosed_of_isOpen _ oK)
        obtain ⟨y', m', e⟩ := this ((QuotientGroup.eq_one_iff y.1).1 (congrArg Subtype.val my))
        exact (Subtype.ext e : y' = y) ▸ m'
      · exact MonoidHom.mem_ker.2 (Subtype.ext ((QuotientGroup.eq_one_iff c.1).2 (hN ▸ le_topologicalClosure _ (subset_normalClosure (hC ▸ ⟨congrArg Subtype.val m.1, m.2⟩)))))
    · rw [index_map_eq V sπ (kπ.le.trans NV)]
      have a := relIndex_mul_index l1
      rw [ri] at a
      have b := Nat.mul_le_mul_right V.index hp.out.two_le
      have c := (finiteIndex_of_isOpen_subgroup oV).index_ne_zero
      omega
theorem v2_of (_ : FZ) (ta : TA) (_ : FreeProPCentralizers) (c1 : C1) (v1 : V1) : V2 := fun p _ B _ _ _ s h d F o n f p2 W le nW lz om => v2_ind ta c1 v1 F.index p B s h d F o n f le_rfl p2 W le nW lz om
end ProPGrothendieck.SO.V
