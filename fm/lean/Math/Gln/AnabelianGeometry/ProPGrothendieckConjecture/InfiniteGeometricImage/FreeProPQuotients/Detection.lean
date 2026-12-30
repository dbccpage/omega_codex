import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem commutator_pow_prime_eq_one (p2 : p ≠ 2) {G : Type} [Group G] {a w : G} {n : ℕ} {k : ℤ} (o : orderOf w = p ^ n) (ha : a ^ p = 1) (h : a * w * a⁻¹ = w ^ k) : (a * w * a⁻¹ * w⁻¹) ^ p = 1 := by
  have it : ∀ j : ℕ, a ^ j * w * (a ^ j)⁻¹ = w ^ k ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ k, mul_comm (k ^ j), zpow_mul, ← h, conj_zpow, ← i, pow_succ']; group
  have d : (p : ℤ) ^ n ∣ k ^ p - 1 ^ p := by
    have := it p
    rw [ha, one_mul, inv_one, mul_one] at this
    rw [one_pow, ← Nat.cast_pow, ← o, orderOf_dvd_iff_zpow_eq_one, zpow_sub, ← this]; simp
  rw [h, ← zpow_sub_one, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, o, Nat.cast_pow]
  rcases n with _ | n
  · simp
  have e : (p : ℤ) ∣ k - 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((dvd_pow_self _ n.succ_ne_zero).trans d)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using this
  have q := Nat.prime_iff_prime_int.1 hp.out
  rw [pow_dvd_iff_le_emultiplicity, Int.emultiplicity_pow_sub_pow hp.out (hp.out.odd_of_ne_two p2) e (fun o => q.not_dvd_one (by simpa using dvd_sub o e)), hp.out.emultiplicity_self] at d
  rwa [pow_dvd_iff_le_emultiplicity, emultiplicity_mul q, (FiniteMultiplicity.of_prime_left q q.ne_zero).emultiplicity_self]
omit hp in
theorem freeQuotient_bot_of_mulEquiv {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (e : G ≃* G') (c : Continuous e) (c' : Continuous e.symm) (h : IsFreeProPQuotient p (⊥ : Subgroup G)) : IsFreeProPQuotient p (⊥ : Subgroup G') := by
  obtain ⟨n, x, h⟩ := h
  refine ⟨n, e ∘ x, fun P _ _ q α => ?_⟩
  obtain ⟨t, ⟨a, -, b⟩, u⟩ := h P q α
  refine ⟨t.comp e.symm.toMonoidHom, ⟨a.comp_continuous c', bot_le, funext fun i => by simp [← b]⟩, fun s o => ?_⟩
  rw [← u (s.comp e.toMonoidHom) ⟨o.1.comp_continuous c, bot_le, o.2.2⟩]
  ext; simp
variable {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {s : Finset B} (h : ProP p B) (d : Dense (Subgroup.closure (s : Set B) : Set B)) {F : Subgroup B}
omit hp in
theorem v1_one {x : B} (a : ∀ O : Subgroup B, IsOpen (O : Set B) → O.Normal → x ∈ O) : x = 1 := by_contra fun n =>
  let ⟨O, o, m, l⟩ := exists_open_normal_subset₂ (isOpen_compl_singleton (x := x)) (Ne.symm n); l (a O o m) rfl
include h
omit hp [MeasureValuedCocycles.Pf B] in
theorem isPGroup_quotient_of_isOpen {O : Subgroup B} (o : IsOpen (O : Set B)) [n : O.Normal] : IsPGroup p (B ⧸ O) := (h O o n).elim fun _ e => .of_card e
theorem v1_max {H : Subgroup B} (c : IsClosed (H : Set B)) (n : H ≠ ⊤) : ∃ U : Subgroup B, IsOpen (U : Set B) ∧ U.index = p ∧ H ≤ U := by
  obtain ⟨x, m⟩ := not_forall.1 (mt (eq_top_iff' H).2 n)
  obtain ⟨O, o, _, l⟩ := exists_open_normal_subset₂ (c.isOpen_compl.preimage (continuous_mul_const x)) (by simpa using m)
  have := O.quotient_finite_of_isOpen o
  obtain ⟨f, a, b⟩ := C.exists_surjective_zmod_le_ker_of_isPGroup (isPGroup_quotient_of_isOpen h o) (H := H.map (QuotientGroup.mk' O)) fun e => by
    obtain ⟨y, u, v⟩ := e.ge (mem_top (x : B ⧸ O))
    exact l (by simpa using ‹O.Normal›.conj_mem _ (inv_mem (QuotientGroup.eq.1 v)) x : y * x⁻¹ ∈ O) (by simpa using u)
  refine ⟨(f.comp (QuotientGroup.mk' O)).ker, isOpen_mono (fun y m => by simp [(QuotientGroup.eq_one_iff y).2 m]) o, ?_, fun y m => b ⟨y, m, rfl⟩⟩
  rw [index_ker, MonoidHom.range_eq_top.2 (show Function.Surjective (f.comp (QuotientGroup.mk' O)) from a.comp (QuotientGroup.mk'_surjective O))]
  simp
theorem v1_cen (A : Subgroup B) [Finite A] (n : A ≠ ⊥) : ∃ c ∈ A, c ^ p = 1 ∧ c ≠ 1 ∧ ∀ a ∈ A, a * c = c * a := by
  obtain ⟨e, q⟩ := pro_sub h A ⊥ (isOpen_discrete _) inferInstance
  have g : IsPGroup p A := .of_card (index_bot.symm.trans q)
  have := (nontrivial_iff_ne_bot A).2 n
  have := g.center_nontrivial
  obtain ⟨k, k0, hk⟩ := (g.to_subgroup (center A)).nontrivial_iff_card.1 this
  obtain ⟨c, o⟩ := exists_prime_orderOf_dvd_card' (G := center A) p (hk ▸ dvd_pow_self p k0.ne')
  refine ⟨c.1, c.1.2, by rw [← o]; exact congrArg (fun x : center A => x.1.1) (pow_orderOf_eq_one c), fun u => hp.out.one_lt.ne' (by rw [← o, orderOf_eq_one_iff]; exact Subtype.ext (Subtype.ext u)),
    fun a m => congrArg Subtype.val (mem_center_iff.1 c.2 ⟨a, m⟩)⟩
include d
theorem exists_isCoboundaryOn_top_of_proper (dt : StabilizerDetection) (o : IsOpen (F : Set B)) (n : F.Normal) (f : IsFreeProPQuotient p (⊥ : Subgroup F)) (Z T : Set (Subgroup B)) (fT : T.Finite) (ne : Z.Nonempty) (cl : ∀ H ∈ Z, IsClosed (H : Set B)) (st : ∀ g : B, ∀ H ∈ Z, MulAut.conj g • H ∈ Z)
    (or : ∀ H ∈ Z, ∃ K ∈ T, K ∈ Z ∧ ∃ g : B, MulAut.conj g • K = H) (fx : ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! H, H ∈ Z ∧ ∀ a ∈ A, MulAut.conj a • H = H) (pr : ∀ H ∈ Z, ∃ g : B, MulAut.conj g • H ≠ H)
    {c : B → B → ZMod p} (z : Z2 1 c) (sp : ∀ H : Subgroup B, IsClosed (H : Set B) → H ≠ ⊤ → ∃ u, IsCoboundaryOn H 1 c u) : ∃ u, IsCoboundaryOn ⊤ 1 c u := by
  let _ : MulAction B Z := { smul := fun g H => ⟨_, st g _ H.2⟩, one_smul := fun H => Subtype.ext (show MulAut.conj 1 • H.1 = H.1 by simp), mul_smul := fun a b H => Subtype.ext (show MulAut.conj (a * b) • H.1 = _ by rw [map_mul, mul_smul]; rfl) }
  let φ : Z → OpenNormalSubgroup B × B → Bool := fun H y => decide (y.2 ∈ H.1 ⊔ y.1.toSubgroup)
  let _ : TopologicalSpace Z := .induced φ inferInstance
  have le : ∀ H K : Z, φ H = φ K → H.1 ≤ K.1 := fun H K e x m => by_contra fun u => by
    obtain ⟨O, a, b, l⟩ := exists_open_normal_subset₂ ((cl _ K.2).isOpen_compl.preimage (continuous_const_mul x)) (by simpa using u)
    obtain ⟨y, v, w, t, rfl⟩ := mem_sup_of_normal_right.1 ((decide_eq_decide.1 (congrFun e (⟨⟨O, a⟩, b⟩, x))).1 (mem_sup_left m))
    exact l (inv_mem t) (by simpa using v)
  have em : IsEmbedding φ := ⟨⟨rfl⟩, fun H K e => Subtype.ext (le_antisymm (le _ _ e) (le _ _ e.symm))⟩
  have := em.t2Space
  have : TotallyDisconnectedSpace Z := ⟨em.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have sm : ∀ g H (O : OpenNormalSubgroup B) x, φ (g • H) (O, x) = φ H (O, g⁻¹ * x * g) := fun g H O x => decide_eq_decide.2 (by
    show x ∈ MulAut.conj g • H.1 ⊔ O.toSubgroup ↔ _
    rw [← O.isNormal'.conj_smul_eq_self g, ← smul_sup, mem_pointwise_smul_iff_inv_smul_mem, O.isNormal'.conj_smul_eq_self g]; simp)
  have : ContinuousSMul B Z := ⟨em.continuous_iff.2 (continuous_pi fun ⟨O, x⟩ => ((IsLocallyConstant.iff_eventually_eq _).2 fun ⟨g, H⟩ => by
    have a : ∀ᶠ y in 𝓝 g, (g⁻¹ * x * g)⁻¹ * (y⁻¹ * x * y) ∈ O.toSubgroup := (O.isOpen.preimage (by fun_prop)).mem_nhds (by rw [Set.mem_preimage, inv_mul_cancel]; exact one_mem _)
    have b := (IsLocallyConstant.iff_continuous _).2 ((continuous_apply (O, g⁻¹ * x * g)).comp em.continuous)
    filter_upwards [a.prod_nhds (b.eventually_eq H)] with y u
    refine (sm _ _ _ _).trans (.trans (decide_eq_decide.2 ?_) (u.2.trans (sm _ _ _ _).symm))
    rw [← mul_mem_cancel_right (inv_mem (mem_sup_right u.1)), mul_inv_rev, inv_inv, mul_inv_cancel_left]).continuous)⟩
  have : CompactSpace Z := ⟨by
    convert (fT.preimage (f := Subtype.val (p := (· ∈ Z))) Subtype.val_injective.injOn).isCompact_biUnion fun K _ => isCompact_range (f := fun g : B => g • K) (by fun_prop) using 1
    refine (Set.eq_univ_of_forall fun H => ?_).symm
    obtain ⟨K, a, b, g, e⟩ := or _ H.2
    exact Set.mem_biUnion (x := ⟨K, b⟩) a ⟨g, Subtype.ext e⟩⟩
  refine dt p B s h d Z (ZMod p) 1 (sh_one fun m => ⟨1, by simp⟩) F o n f ne.to_subtype (fun A a b => ?_) c z fun H => sp _ (isClosed_eq (f := fun g : B => g • H) (by fun_prop) continuous_const) fun e => ?_
  · obtain ⟨H, ⟨u, v⟩, w⟩ := fx A a b
    exact ⟨⟨H, u⟩, fun x m => Subtype.ext (v x m), fun K t => Subtype.ext (w _ ⟨K.2, fun x m => congrArg Subtype.val (t m)⟩)⟩
  exact (pr _ H.2).elim fun g u => u (congrArg Subtype.val (e.ge (mem_top g)))
omit h d hp
def centralizerInf (F : Subgroup B) (z : B) : Subgroup B := centralizer {z} ⊓ F
omit [TopologicalSpace B] [MeasureValuedCocycles.Pf B] in
theorem v1_z {z y : B} : y ∈ centralizerInf F z ↔ y * z = z * y ∧ y ∈ F := and_congr_left' mem_centralizer_singleton_iff
omit [TopologicalSpace B] [MeasureValuedCocycles.Pf B] in
theorem conj_smul_centralizerInf (n : F.Normal) (g z : B) : MulAut.conj g • centralizerInf F z = centralizerInf F (g * z * g⁻¹) := Subgroup.ext fun y => by
  rw [mem_pointwise_smul_iff_inv_smul_mem, v1_z, v1_z, MulAut.smul_def, MulAut.conj_inv_apply, ← n.mem_comm_iff (a := g), mul_inv_cancel_left]
  exact and_congr_left' ((MulAut.conj g).injective.eq_iff.symm.trans (by simp [mul_assoc]))
theorem v1_cc (z : B) : IsClosed (centralizer {z} : Set B) := by
  simpa only [Set.ext_iff, SetLike.mem_coe, mem_centralizer_singleton_iff] using (show (centralizer {z} : Set B) = {y | y * z = z * y} from Set.ext fun _ => mem_centralizer_singleton_iff) ▸ isClosed_eq (by fun_prop) (by fun_prop)
theorem v1_cm {H : Subgroup B} (c : IsProcyclic H) {a b : B} (x : a ∈ H) (y : b ∈ H) : a * b = b * a := by
  obtain ⟨w, e⟩ := c
  have k : ∀ u, w * u = u * w → ∀ v ∈ H, v * u = u * v := fun u o v m => mem_centralizer_singleton_iff.1 (closure_minimal (zpowers_le.2 (mem_centralizer_singleton_iff.2 o)) (v1_cc u) (e.le m))
  exact k b (k w rfl b y).symm a x
include hp h d
variable (fc : FreeProPCentralizers) (o : IsOpen (F : Set B)) (f : IsFreeProPQuotient p (⊥ : Subgroup F))
include fc o f
theorem finrank_le_one_of_centralizerInf_normal {z : B} (m : z ∈ F) (z1 : z ≠ 1) : z ^ p ≠ 1 ∧ IsProcyclic (centralizerInf F z) ∧ ((∀ g : B, MulAut.conj g • centralizerInf F z = centralizerInf F z) → Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup F)) ≤ 1) := by
  obtain ⟨a, ⟨w, b⟩, -, c⟩ := property_of_open_subgroup fc h d o f ⟨z, m⟩ fun e => z1 (congrArg Subtype.val e)
  have e : ∀ y : F, y ∈ centralizer {(⟨z, m⟩ : F)} ↔ y.1 ∈ centralizerInf F z := fun y => by simp [v1_z, mem_centralizer_singleton_iff, Subtype.ext_iff]
  refine ⟨fun e => a (Subtype.ext e), ⟨w, ?_⟩, fun k => c ⟨fun y u g => (e _).2 (k g ▸ smul_mem_pointwise_smul _ _ _ ((e y).1 u))⟩⟩
  rw [show zpowers w.1 = (zpowers w).map F.subtype from (MonoidHom.map_zpowers F.subtype w).symm, coe_map]
  refine .trans ?_ ((isClosed_of_isOpen F o).isClosedEmbedding_subtypeVal.closure_image_eq _).symm
  erw [← b]
  exact Set.ext fun y => ⟨fun u => ⟨⟨y, u.2⟩, (e _).2 u, rfl⟩, by rintro ⟨y, u, rfl⟩; exact (e y).1 u⟩
theorem pow_prime_pow_ne_one {z : B} (m : z ∈ F) (z1 : z ≠ 1) (k : ℕ) : z ^ p ^ k ≠ 1 := by
  induction k with
  | zero => simpa
  | succ k i => rw [pow_succ, pow_mul]; exact (finrank_le_one_of_centralizerInf_normal h d fc o f (pow_mem m _) i).1
theorem centralizerInf_eq_of_mem {z y : B} (m : z ∈ F) (z1 : z ≠ 1) (u : y ∈ centralizerInf F z) (y1 : y ≠ 1) : centralizerInf F y = centralizerInf F z :=
  have k : ∀ z ∈ F, z ≠ 1 → ∀ y ∈ centralizerInf F z, centralizerInf F z ≤ centralizerInf F y := fun _ m z1 _ u _ v => v1_z.2 ⟨v1_cm (finrank_le_one_of_centralizerInf_normal h d fc o f m z1).2.1 v u, v.2⟩
  le_antisymm (k y u.2 y1 z (v1_z.2 ⟨(v1_z.1 u).1.symm, m⟩)) (k z m z1 y u)
theorem centralizerInf_le_of_conj_smul_eq (p2 : p ≠ 2) {z a : B} (m : z ∈ F) (z1 : z ≠ 1) (ha : a ^ p = 1) (k : MulAut.conj a • centralizerInf F z = centralizerInf F z) : centralizerInf F z ≤ centralizerInf F a := by
  obtain ⟨w, e⟩ := (finrank_le_one_of_centralizerInf_normal h d fc o f m z1).2.1
  have w1 : w ∈ centralizerInf F z := e.ge (_root_.subset_closure (mem_zpowers w))
  have w2 : a * w * a⁻¹ ∈ centralizerInf F z := k ▸ smul_mem_pointwise_smul _ _ _ w1
  have : a * w * a⁻¹ * w⁻¹ = 1 := by_contra fun u => (finrank_le_one_of_centralizerInf_normal h d fc o f (mul_mem w2.2 (inv_mem w1.2)) u).1 (v1_one fun O q _ => by
    obtain ⟨_, t, i, rfl⟩ := mem_closure_iff.1 (e.le w2) _ (q.preimage (continuous_const_mul (a * w * a⁻¹)⁻¹)) (by rw [Set.mem_preimage, inv_mul_cancel]; exact one_mem _)
    obtain ⟨n, r⟩ := (IsPGroup.iff_orderOf.1 (isPGroup_quotient_of_isOpen h q)) (w : B ⧸ O)
    exact (QuotientGroup.eq_one_iff _).1 (commutator_pow_prime_eq_one (G := B ⧸ O) (a := a) p2 r (congrArg (QuotientGroup.mk' O) ha) (k := i) (QuotientGroup.eq.2 t)))
  exact fun y u => ⟨closure_minimal (zpowers_le.2 (mem_centralizer_singleton_iff.2 (by rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this; exact this.symm))) (v1_cc a) (e.le u), u.2⟩
variable (fz : FZ) {c : B} (c1 : c ^ p = 1) (c2 : c ≠ 1)
include fz c1 c2
theorem v1_fr {O : Subgroup B} (l : O ≤ F) (q : IsOpen (O : Set B)) [O.Normal] {D : Subgroup B} (e : D = O ⊔ zpowers c) : IsOpen (D : Set B) ∧ IsOpen (O.subgroupOf D : Set D) ∧ IsFreeProPQuotient p (⊥ : Subgroup (O.subgroupOf D)) ∧ (O.subgroupOf D).index = p ∧
    ∀ g : D, g.1 ∈ F → g.1 ∈ O := by
  have l' : O ≤ D := e ▸ le_sup_left
  have cF : c ∉ F := fun m => (finrank_le_one_of_centralizerInf_normal h d fc o f m c2).1 c1
  have i : O.relIndex D = p := by
    rw [e, relIndex_sup_left]
    refine ((Nat.dvd_prime hp.out).1 ((relIndex_dvd_card _ _).trans (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one c1))).resolve_left fun u => cF (l (relIndex_eq_one.1 u (mem_zpowers c)))
  refine ⟨isOpen_mono l' q, q.preimage continuous_subtype_val, freeQuotient_bot_of_mulEquiv ((subgroupOfEquivOfLe l).trans (subgroupOfEquivOfLe l').symm) (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _) (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
    ((property_of_open_subgroup fz h d o f).choose_spec.choose_spec.2.2.1 _ (q.preimage continuous_subtype_val)), i, fun g m => ?_⟩
  have t : (O.subgroupOf D).relIndex (F.subgroupOf D) * (F.subgroupOf D).index = p := (relIndex_mul_index (comap_mono l)).trans i
  exact relIndex_eq_one.1 (((Nat.dvd_prime hp.out).1 (Dvd.intro _ t)).resolve_right fun u => cF (index_eq_one.1 (mul_left_cancel₀ hp.out.ne_zero ((u ▸ t).trans (mul_one p).symm)) ▸ mem_top _ :
    (⟨c, e ▸ mem_sup_right (mem_zpowers c)⟩ : D) ∈ F.subgroupOf D)) m
theorem v1_fin (d1 : D1) (n : F.Normal) : ∃ T : Set B, T.Finite ∧ ∀ x, x ^ p = 1 → c⁻¹ * x ∈ F → ∃ t ∈ T, IsConj t x := by
  obtain ⟨a1, a2, a3, a4, -⟩ := v1_fr h d fc o f fz c1 c2 le_rfl o rfl
  have m := mem_sup_right (S := F) (mem_zpowers c)
  obtain ⟨-, k, t, -, u, -⟩ := property_of_open_subgroup d1 h d a1 _ a2 inferInstance a3 a4 ⟨c, m⟩ fun m => (finrank_le_one_of_centralizerInf_normal h d fc o f m c2).1 c1
  refine ⟨Set.range fun j => (t j).1, Set.finite_range _, fun x y z => ?_⟩
  obtain ⟨j, v, -⟩ := u ⟨x, by simpa using mul_mem m (mem_sup_left z)⟩ ⟨Subtype.ext y, z⟩
  exact ⟨_, ⟨j, rfl⟩, (Subgroup.subtype _).map_isConj v⟩
theorem v1_c2 (ta : TA) (cc : C2) (lz : NoLefschetzNumberOff p F F) {O : Subgroup B} (l : O ≤ F) (q : IsOpen (O : Set B)) [n : O.Normal] :
    (∃ x, x ^ p = 1 ∧ c⁻¹ * x ∈ O ∧ ∃ z ∈ centralizerInf O x, z ≠ 1) ∧ ∃ x, x ^ p = 1 ∧ c⁻¹ * x ∈ O ∧ ∀ a ∈ centralizerInf O x, ∀ b ∈ centralizerInf O x, a * b = b * a := by
  obtain ⟨D, e⟩ : ∃ D, D = O ⊔ zpowers c := ⟨_, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := v1_fr h d fc o f fz c1 c2 l q e
  have m : c ∈ D := e ▸ mem_sup_right (mem_zpowers c)
  have l' : O ≤ D := e ▸ le_sup_left
  have := profinite_of_isClosed₃ (isClosed_of_isOpen D a1)
  have t0 := (property_of_open_subgroup ta h d a1 ⊤ ⊤ le_rfl isOpen_univ le_normalizer).2.1
  obtain ⟨-, t1, t2⟩ := property_of_open_subgroup ta h d a1 ⊤ (O.subgroupOf D) le_top a2 (normalizer_eq_top _).ge
  obtain ⟨t3, t4, -⟩ := t2 1 (one_mem _)
  have := finiteIndex_of_isOpen_subgroup a2
  have := Fintype.ofFinite ((⊤ : Subgroup D) ⧸ (O.subgroupOf D).subgroupOf ⊤)
  rw [relIndex_top_right, a4, t0, finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : (⊤ : Subgroup D) ⧸ (O.subgroupOf D).subgroupOf ⊤)), t4 _ (mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' _))), t1,
    Finset.sum_congr rfl (g := fun _ => 1) fun y u => by
      rw [one_mul]
      exact (((ta p B s h d O O le_rfl q le_normalizer).2.2 _ (by simp [normalizer_eq_top])).2.2.2 D D.subtype _ continuous_subtype_val (by simpa) rfl fun j k y v => by
        rw [(D.ker_subtype.le v : y = 1)]; simpa using k.2.2 1 (one_mem _) 1 (one_mem _)).trans (lz O l q n _ fun v => Finset.ne_of_mem_erase u ((QuotientGroup.out_eq' y).symm.trans ((QuotientGroup.eq_one_iff _).2 (a5 _ v)))),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card, ← index_eq_card, ← relIndex, relIndex_top_right, a4, nsmul_one, Nat.cast_pred hp.out.pos] at t3
  obtain ⟨⟨x, x1, x2⟩, y, y1, y2⟩ := property_of_open_subgroup cc h d a1 _ a2 inferInstance a3 a4 ⟨c, m⟩ (fun m => (finrank_le_one_of_centralizerInf_normal h d fc o f (l m) c2).1 c1) ⟨⟨c, m⟩, Subtype.ext c1, by simp⟩ (Nat.cast_injective (R := ℂ_[p]) (by push_cast; rw [t3]; ring))
  obtain ⟨z, z1⟩ := ne_bot_iff_exists_ne_one.1 x2
  refine ⟨⟨x, congrArg Subtype.val x1.1, x1.2, z.1, v1_z.2 ⟨congrArg Subtype.val (v1_z.1 z.2).1, z.2.2⟩, fun u => z1 (Subtype.ext (Subtype.ext u))⟩, y, congrArg Subtype.val y1.1, y1.2, fun a u b v => ?_⟩
  exact congrArg Subtype.val (v1_cm y2 (a := ⟨a, l' u.2⟩) (b := ⟨b, l' v.2⟩) (v1_z.2 ⟨Subtype.ext (v1_z.1 u).1, u.2⟩) (v1_z.2 ⟨Subtype.ext (v1_z.1 v).1, v.2⟩))
theorem v1_mc (p2 : p ≠ 2) (ta : TA) (d1 : D1) (cc : C2) (n : F.Normal) (lz : NoLefschetzNumberOff p F F) : ∃ z ∈ F, z ≠ 1 ∧ centralizerInf F c = centralizerInf F z := by
  obtain ⟨T, t1, t2⟩ := v1_fin h d fc o f fz c1 c2 d1 n
  have cl : IsClosed (⋃ t ∈ {t ∈ T | ¬ IsConj t c}, Set.range fun g => g * t * g⁻¹) := (t1.subset fun _ m => m.1).isClosed_biUnion fun t _ => (isCompact_range (by fun_prop)).isClosed
  obtain ⟨O, q, _, l⟩ := exists_open_normal_subset₂ ((cl.isOpen_compl.preimage (continuous_const_mul c)).inter o) ⟨by
    simp only [Set.mem_preimage, mul_one, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun t m u => m.2 (isConj_iff.2 u), one_mem _⟩
  have k : ∀ x, x ^ p = 1 → c⁻¹ * x ∈ O → ∃ g : B, MulAut.conj g • centralizerInf O x = centralizerInf O c := fun x a b => by
    obtain ⟨t, u, v⟩ := t2 x a (l b).2
    obtain ⟨g, e⟩ := isConj_iff.1 (v.symm.trans (by_contra fun w => (l b).1 (Set.mem_biUnion (x := t) ⟨u, w⟩ (by simpa using isConj_iff.1 v)) : IsConj t c))
    exact ⟨g, e ▸ conj_smul_centralizerInf ‹_› g x⟩
  obtain ⟨⟨x, x1, x2, z, z1, z2⟩, y, y1, y2, y3⟩ := v1_c2 h d fc o f fz c1 c2 ta cc lz (fun _ m => (l m).2) q
  obtain ⟨g, e⟩ := k x x1 x2
  obtain ⟨g', e'⟩ := k y y1 y2
  have cm : ∀ a ∈ centralizerInf O c, ∀ b ∈ centralizerInf O c, a * b = b * a := by
    rw [← e']
    rintro _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact (map_mul (MulAut.conj g') a b).symm.trans ((congrArg _ (y3 a u b v)).trans (map_mul _ b a))
  obtain ⟨w, w1, w2⟩ : ∃ w ∈ centralizerInf O c, w ≠ 1 := ⟨_, e ▸ smul_mem_pointwise_smul _ _ _ z1, fun u => z2 ((MulAut.conj g).map_eq_one_iff.1 u)⟩
  have wF := (l w1.2).2
  refine ⟨w, wF, w2, le_antisymm (fun a u => ?_) (centralizerInf_le_of_conj_smul_eq h d fc o f p2 wF w2 c1 (by rw [conj_smul_centralizerInf n, ← (v1_z.1 w1).1, mul_inv_cancel_right]))⟩
  by_cases a1 : a = 1
  · exact a1 ▸ one_mem _
  obtain ⟨i, r⟩ := h O q ‹_›
  have a2 : a ^ p ^ i ∈ centralizerInf O c := ⟨pow_mem u.1 _, r ▸ O.pow_index_mem a⟩
  have a3 := pow_prime_pow_ne_one h d fc o f u.2 a1 i
  rw [← centralizerInf_eq_of_mem h d fc o f wF w2 (v1_z.2 ⟨cm _ a2 _ w1, pow_mem u.2 _⟩) a3]
  exact v1_z.2 ⟨(Commute.self_pow a _).eq, u.2⟩
omit h d fc o f fz c1 c2 hp
theorem v1_of (fz : FZ) (ta : TA) (fc : FreeProPCentralizers) (dt : StabilizerDetection) (d1 : D1) (cc : C2) : V1 := by
  intro p hp B _ _ _ s h d F o n f p2 lz ⟨c, z, _, _, ns, sp⟩
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
  have r : Module.finrank ℂ_[p] (HomomorphismSpan p F) = Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup F)) := Nat.cast_injective (R := ℂ_[p]) (by
    obtain ⟨-, a, b⟩ := ta p B s h d F F le_rfl o le_normalizer
    rw [← a, ← (property_of_open_subgroup ta h d o ⊤ ⊤ le_rfl isOpen_univ le_normalizer).2.1, ← (b 1 (one_mem _)).2.2.2 F F.subtype 1 continuous_subtype_val (by simp) rfl fun j k y v => by
      rw [(F.ker_subtype.le v : y = 1)]; simpa using k.2.2 1 (one_mem _) 1 (one_mem _), ← subgroupOf, subgroupOf_self])
  rw [r]
  by_contra rk
  replace sp : ∀ H : Subgroup B, IsClosed (H : Set B) → H ≠ ⊤ → ∃ u, IsCoboundaryOn H 1 c u := fun H a b =>
    let ⟨U, u1, u2, u3⟩ := v1_max h a b; (sp U u1 u2).2.imp fun _ y => y.2.le u3
  by_cases t : ∃ x : B, x ^ p = 1 ∧ x ≠ 1
  · have := F.quotient_finite_of_isOpen o
    have : ∀ q : B ⧸ F, ∃ T : Set B, T.Finite ∧ ∀ x : B, x ^ p = 1 → x ≠ 1 → x = q → ∃ t ∈ T, IsConj t x := fun q => by
      by_cases u : ∃ x : B, x ^ p = 1 ∧ x ≠ 1 ∧ x = q
      · obtain ⟨y, y1, y2, rfl⟩ := u
        exact (v1_fin h d fc o f fz y1 y2 d1 n).imp fun T v => ⟨v.1, fun x a _ b => v.2 x a (QuotientGroup.eq.1 b.symm)⟩
      exact ⟨∅, Set.finite_empty, fun x a b e => absurd ⟨x, a, b, e⟩ u⟩
    choose T t1 t2 using this
    have cj : ∀ g x : B, x ^ p = 1 ∧ x ≠ 1 → (g * x * g⁻¹) ^ p = 1 ∧ g * x * g⁻¹ ≠ 1 := fun g x a => ⟨by rw [conj_pow, a.1]; simp, by simpa using a.2⟩
    have mc := fun x (a : x ^ p = 1 ∧ x ≠ 1) => v1_mc h d fc o f fz a.1 a.2 p2 ta d1 cc n lz
    refine (exists_isCoboundaryOn_top_of_proper h d dt o n f (centralizerInf F '' {x | x ^ p = 1 ∧ x ≠ 1}) (centralizerInf F '' ⋃ q, T q) ((Set.finite_iUnion t1).image _) (.image _ t) ?_ ?_ ?_ (fun A a b => ?_) ?_ z sp).elim ns
    · rintro _ ⟨x, -, rfl⟩
      exact (v1_cc x).inter (isClosed_of_isOpen F o)
    · rintro g _ ⟨x, a, rfl⟩
      exact ⟨_, cj g x a, (conj_smul_centralizerInf n g x).symm⟩
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨y, u, v⟩ := t2 _ x a.1 a.2 rfl
      obtain ⟨g, rfl⟩ := isConj_iff.1 v.symm
      exact ⟨_, ⟨_, Set.mem_iUnion.2 ⟨_, u⟩, rfl⟩, ⟨_, cj g x a, rfl⟩, g⁻¹, by rw [conj_smul_centralizerInf n]; congr 1; group⟩
    · obtain ⟨x, m, x1, x2, k⟩ := v1_cen h A b
      refine ⟨_, ⟨⟨x, ⟨x1, x2⟩, rfl⟩, fun g u => by rw [conj_smul_centralizerInf n, k g u, mul_inv_cancel_right]⟩, ?_⟩
      rintro _ ⟨⟨y, a, rfl⟩, v⟩
      obtain ⟨w, w1, w2, e⟩ := mc y a
      obtain ⟨w', w3, w4, e'⟩ := mc x ⟨x1, x2⟩
      rw [e] at v ⊢
      rw [e']
      exact centralizerInf_eq_of_mem h d fc o f w3 w4 (e' ▸ centralizerInf_le_of_conj_smul_eq h d fc o f p2 w1 w2 x1 (v x m) (v1_z.2 ⟨rfl, w1⟩)) w2
    rintro _ ⟨x, a, rfl⟩
    obtain ⟨w, w1, w2, e⟩ := mc x a
    exact e ▸ not_forall.1 (mt (finrank_le_one_of_centralizerInf_normal h d fc o f w1 w2).2.2 rk)
  refine (dt p B s h d B (ZMod p) 1 (sh_one fun m => ⟨1, by simp⟩) F o n f ⟨1⟩ (fun A a b => ?_) c z fun x => ⟨fun _ => c 1 1, .const _, fun g u k v => ?_⟩).elim ns
  · obtain ⟨x, -, x1, x2, -⟩ := v1_cen h A b
    exact absurd ⟨x, x1, x2⟩ t
  rw [mul_eq_right.1 u, mul_eq_right.1 v]; simp
end ProPGrothendieck.SO.V
