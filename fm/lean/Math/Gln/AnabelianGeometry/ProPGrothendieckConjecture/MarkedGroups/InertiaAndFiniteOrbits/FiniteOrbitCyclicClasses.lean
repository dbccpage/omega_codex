import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
theorem mem_zpowers_of_orderOf_dvd_of_isCyclic {G : Type} [Group G] [Finite G] [IsCyclic G] {a b : G} (h : orderOf a ∣ orderOf b) : a ∈ Subgroup.zpowers b := by
  classical
  have := Fintype.ofFinite G
  have e : (Subgroup.zpowers b : Set G).toFinset = Finset.univ.filter fun x => x ^ orderOf b = 1 := Finset.eq_of_subset_of_card_le
    (fun x m => by simpa [← orderOf_dvd_iff_pow_eq_one] using orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.1 m))
    ((IsCyclic.card_pow_eq_one_le (orderOf_pos b)).trans (by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact (Nat.card_zpowers b).ge))
  exact Set.mem_toFinset.1 (e.ge (by simpa [← orderOf_dvd_iff_pow_eq_one] using h))
theorem mem_zpowers_of_orderOf_dvd_of_mem_zpowers {G : Type} [Group G] [Finite G] {a b c : G} (ha : a ∈ Subgroup.zpowers c) (hb : b ∈ Subgroup.zpowers c) (h : orderOf a ∣ orderOf b) : a ∈ Subgroup.zpowers b := by
  obtain ⟨k, e⟩ := mem_zpowers_of_orderOf_dvd_of_isCyclic (a := (⟨a, ha⟩ : Subgroup.zpowers c)) (b := ⟨b, hb⟩) (by rwa [Subgroup.orderOf_mk, Subgroup.orderOf_mk])
  exact ⟨k, congrArg Subtype.val e⟩
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
theorem self_mem_procyclic₃ (c : Q) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)
theorem procyclic_le_of_isClosed₃ {c : Q} {D : Subgroup Q} (o : IsClosed (D : Set Q)) (h : c ∈ D) : Cyc c ≤ D := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) o
theorem map_mem_cyc_of_mem_cyc (k : Q →* Q') (h : Continuous k) {x z : Q} {y : Q'} (hx : k x ∈ Cyc y) (hz : z ∈ Cyc x) : k z ∈ Cyc y :=
  procyclic_le_of_isClosed₃ (D := (Cyc y).comap k) ((Subgroup.isClosed_topologicalClosure _).preimage h) hx hz
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem mem_conjSubgroup_iff₁₂ {f u : Q} {X : Subgroup Q} : u ∈ cj f X ↔ f⁻¹ * u * f ∈ X := by
  rw [cj, Subgroup.mem_map_equiv]; simp
theorem mem_procyclic_conj_iff₄ {f u x : Q} : u ∈ Cyc (f * x * f⁻¹) ↔ f⁻¹ * u * f ∈ Cyc x := by
  have c : ∀ g : Q, Continuous (MulAut.conj g).toMonoidHom := fun g => (continuous_const.mul continuous_id).mul continuous_const
  exact ⟨fun h => by simpa using map_mem_cyc_of_mem_cyc _ (c f⁻¹) (by simpa [mul_assoc] using self_mem_procyclic₃ x) h, fun h => by simpa [mul_assoc] using map_mem_cyc_of_mem_cyc _ (c f) (self_mem_procyclic₃ _) h⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_openNormalSubgroup_subset_of_mem_nhds₂ {U : Set Q} (h : U ∈ 𝓝 (1 : Q)) : ∃ N : OpenNormalSubgroup Q, (N : Set Q) ⊆ U :=
  let ⟨_, a, b, c⟩ := mem_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c).imp fun _ h => h.trans a
theorem mem_procyclic_iff_forall_quotient {u x : Q} : u ∈ Cyc x ↔ ∀ N : OpenNormalSubgroup Q, (u : Q ⧸ N.toSubgroup) ∈ Subgroup.zpowers (x : Q ⧸ N.toSubgroup) := by
  refine mem_closure_iff_nhds_one.trans ⟨fun h N => ?_, fun h U m => ?_⟩
  · obtain ⟨_, ⟨k, rfl⟩, o⟩ := h N (N.isOpen.mem_nhds N.one_mem)
    exact ⟨k, QuotientGroup.eq_iff_div_mem.2 o⟩
  · obtain ⟨N, n⟩ := exists_openNormalSubgroup_subset_of_mem_nhds₂ m
    obtain ⟨k, e⟩ := h N
    exact ⟨x ^ k, ⟨k, rfl⟩, n (QuotientGroup.eq_iff_div_mem.1 e)⟩
omit [Fact p.Prime] in
theorem tendsto_pow_pow_iff_forall_openNormal {y : Q} : Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1) ↔ ∀ N : OpenNormalSubgroup Q, ∃ k, y ^ p ^ k ∈ N.toSubgroup := by
  refine ⟨fun h N => (h.eventually (N.isOpen.mem_nhds N.one_mem)).exists, fun h U m => ?_⟩
  obtain ⟨N, n⟩ := exists_openNormalSubgroup_subset_of_mem_nhds₂ m
  obtain ⟨k, e⟩ := h N
  refine mem_map.2 (mem_atTop_sets.2 ⟨k, fun b l => n ?_⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  show y ^ p ^ (k + d) ∈ N.toSubgroup
  rw [pow_add, pow_mul]
  exact N.toSubgroup.pow_mem e _
theorem mem_procyclic_or_mem_procyclic_of_proP {a b c : Q} (ha : a ∈ Cyc c) (hb : b ∈ Cyc c) (pa : Tendsto (fun k : ℕ => a ^ p ^ k) atTop (𝓝 1)) (pb : Tendsto (fun k : ℕ => b ^ p ^ k) atTop (𝓝 1)) : a ∈ Cyc b ∨ b ∈ Cyc a := by
  by_contra! n
  obtain ⟨M, m⟩ := not_forall.1 (mt mem_procyclic_iff_forall_quotient.2 n.1)
  obtain ⟨N, n⟩ := not_forall.1 (mt mem_procyclic_iff_forall_quotient.2 n.2)
  have o : ∀ {u : Q}, Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) → ∃ i, orderOf (u : Q ⧸ (M ⊓ N).toSubgroup) = p ^ i := fun h =>
    let ⟨_, e⟩ := tendsto_pow_pow_iff_forall_openNormal.1 h (M ⊓ N)
    ((Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 e))).imp fun _ h => h.2
  obtain ⟨i, e⟩ := o pa
  obtain ⟨j, f⟩ := o pb
  have : Finite (Q ⧸ (M ⊓ N).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (M ⊓ N).isOpen
  rcases le_total i j with l | l
  · obtain ⟨k, r⟩ := mem_zpowers_of_orderOf_dvd_of_mem_zpowers (mem_procyclic_iff_forall_quotient.1 ha _) (mem_procyclic_iff_forall_quotient.1 hb _) (e ▸ f ▸ pow_dvd_pow p l)
    exact m ⟨k, QuotientGroup.eq.2 (QuotientGroup.eq.1 r).1⟩
  · obtain ⟨k, r⟩ := mem_zpowers_of_orderOf_dvd_of_mem_zpowers (mem_procyclic_iff_forall_quotient.1 hb _) (mem_procyclic_iff_forall_quotient.1 ha _) (e ▸ f ▸ pow_dvd_pow p l)
    exact n ⟨k, QuotientGroup.eq.2 (QuotientGroup.eq.1 r).2⟩
variable (p) in
theorem exists_proP_part_mem_procyclic (c : Q) : ∃ y ∈ Cyc c, Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1) ∧ y⁻¹ * c ∈ Op p (⊤ : Subgroup Q) := by
  have hp : p.Prime := Fact.out
  let S : OpenNormalSubgroup Q → Set Q := fun N => Cyc c ∩ {y | (∃ k, y ^ p ^ k ∈ N.toSubgroup) ∧ ∃ m, p.Coprime m ∧ (y⁻¹ * c) ^ m ∈ N.toSubgroup}
  have cl : ∀ N, IsClosed (S N) := fun N => (Subgroup.isClosed_topologicalClosure _).inter (by
    have : DiscreteTopology (Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
    convert (isClosed_discrete {y : Q ⧸ N.toSubgroup | (∃ k, y ^ p ^ k = 1) ∧ ∃ m, p.Coprime m ∧ (y⁻¹ * c) ^ m = 1}).preimage QuotientGroup.continuous_mk using 1
    ext y
    simp [← QuotientGroup.eq_one_iff])
  have : Nonempty (OpenNormalSubgroup Q) := let ⟨N, _⟩ := exists_openNormalSubgroup_subset_of_mem_nhds₂ (Q := Q) univ_mem; ⟨N⟩
  obtain ⟨y, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun M N => ⟨M ⊓ N, fun _ h => ⟨h.1, h.2.1.imp fun _ h => h.1, h.2.2.imp fun _ h => ⟨h.1, h.2.1⟩⟩, fun _ h => ⟨h.1, h.2.1.imp fun _ h => h.2, h.2.2.imp fun _ h => ⟨h.1, h.2.2⟩⟩⟩)
    (fun N => by
      have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
      obtain ⟨k, m, n, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd N.toSubgroup.index_ne_zero_of_finite p hp.ne_one
      have co := (Nat.Prime.coprime_iff_not_dvd hp).2 n
      obtain ⟨u, v, b⟩ := Nat.isCoprime_iff_coprime.2 (co.pow_left k)
      have z : ∀ t : ℤ, c ^ ((p ^ k * m : ℕ) * t) ∈ N.toSubgroup := fun t => by
        rw [zpow_mul, zpow_natCast, ← e]; exact N.toSubgroup.zpow_mem (N.toSubgroup.pow_index_mem c) t
      refine ⟨c ^ (v * m), Subgroup.le_topologicalClosure _ ⟨_, rfl⟩, ⟨k, ?_⟩, m, co, ?_⟩
      · convert z v using 1
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      · convert z u using 1
        rw [← zpow_neg, ← zpow_add_one, ← zpow_natCast, ← zpow_mul, ← b]; congr 1; push_cast; ring)
    (fun N => (cl N).isCompact) cl
  replace h := Set.mem_iInter.1 h
  refine ⟨y, (h this.some).1, tendsto_pow_pow_iff_forall_openNormal.2 fun N => (h N).2.1, (mem_pResidual_iff (N := ⊤) ⟨_, trivial⟩).2 fun W n o ⟨a, e⟩ => ?_⟩
  obtain ⟨m, co, k⟩ := (h ⟨⟨W.comap ((MonoidHom.id Q).codRestrict (⊤ : Subgroup Q) fun _ => Subgroup.mem_top _), o.preimage (continuous_id.subtype_mk _)⟩, inferInstance⟩).2.2
  rw [← QuotientGroup.eq_one_iff, ← pow_eq_one_iff_of_coprime (co.pow_left a), ← e]
  exact ⟨(QuotientGroup.eq_one_iff _).2 (W.pow_index_mem _), (QuotientGroup.eq_one_iff _).2 k⟩
omit [TotallyDisconnectedSpace Q]
theorem maxCyclic_level_eq_of_le {N C D : Subgroup Q} (o : IsOpen (N : Set Q)) (c : Mx p N C) (d : Mx p N D) (l : C ≤ D) : C = D := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  obtain ⟨G', _, _, _, _, q', z', u', m', rfl⟩ := d
  obtain ⟨e, h⟩ := maxProPQuotient_unique (N.isClosed_of_isOpen o) u u'
  refine le_antisymm l (Subgroup.map_mono fun v k => ?_)
  obtain ⟨w, rfl⟩ := u.2.1 z
  have t : ∀ v, q' v ∈ Cyc z' → q v ∈ Cyc (e.symm z') := fun v k => by
    rw [← e.symm_apply_apply (q v), h]
    exact map_mem_cyc_of_mem_cyc e.symm.toMonoidHom e.symm.continuous (self_mem_procyclic₃ _) k
  exact m.2 _ (procyclic_le_of_isClosed₃ (Subgroup.isClosed_topologicalClosure _) (t w ((Subgroup.mem_map_iff_mem N.subtype_injective).1 (l ⟨w, self_mem_procyclic₃ _, rfl⟩)))) (t v k)
omit [CompactSpace Q]
omit [Fact p.Prime] in
theorem isClosed_of_maxCyclic_level {N C : Subgroup Q} (o : IsOpen (N : Set Q)) (c : Mx p N C) : IsClosed (C : Set Q) := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  exact (N.isClosed_of_isOpen o).isClosedMap_subtype_val _ ((Subgroup.isClosed_topologicalClosure _).preimage u.1)
theorem not_le_pResidual_of_maxCyclic_level {N C : Subgroup Q} (c : Mx p N C) : ¬ C ≤ Op p N := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  obtain ⟨w, rfl⟩ := u.2.1 z
  exact fun l => m.1 ((maxProPQuotient_eq_one_iff_mem_pResidual u w).2 (l ⟨w, self_mem_procyclic₃ _, rfl⟩))
theorem Mx_map_mulAut {N C : Subgroup Q} (o : IsOpenCharacteristicSubgroup N) (c : Mx p N C) (k : MulAut Q) (h : Continuous k) (h' : Continuous k.symm) : Mx p N (C.map k.toMonoidHom) := by
  obtain ⟨G, _, _, _, _, q, z, u, m, rfl⟩ := c
  let g : N →* N := (k.symm.toMonoidHom.comp N.subtype).codRestrict N fun v => o.2 _ h' v v.2
  refine ⟨G, _, _, ‹_›, ‹_›, q.comp g, z, ⟨u.1.comp ((h'.comp continuous_subtype_val).subtype_mk _), u.2.1.comp fun v => ⟨⟨k v, o.2 _ h v v.2⟩, Subtype.ext (k.symm_apply_apply v)⟩,
    fun v => (maxProPQuotient_eq_one_iff_mem_pResidual u _).trans (.trans ⟨fun a => ?_, map_mem_pResidual k.symm.toMonoidHom h' (o.2 _ h')⟩ (mem_pResidual_iff v))⟩, m, ?_⟩
  · simpa [g] using map_mem_pResidual k.toMonoidHom h (o.2 _ h) a
  · ext v
    rw [Subgroup.mem_map_equiv]
    refine ⟨fun ⟨w, a, b⟩ => ?_, fun ⟨w, a, b⟩ => ⟨g w, a, b ▸ rfl⟩⟩
    obtain rfl : k w = v := (k.eq_symm_apply).1 b
    refine ⟨⟨_, o.2 _ h _ w.2⟩, ?_, rfl⟩
    rwa [show w = g ⟨_, o.2 _ h _ w.2⟩ from Subtype.ext b] at a
theorem Tc_map_le {N : Subgroup Q} (o : IsOpenCharacteristicSubgroup N) (k : MulAut Q) (h : Continuous k) {x g : Q} (m : k x ∈ Cyc (g * x * g⁻¹)) (f : Q) : (CyclicTraceOnLevel p N f x).map k.toMonoidHom ≤ CyclicTraceOnLevel p N (k f * g) x :=
  Subgroup.map_le_iff_le_comap.2 (sup_le (fun u a => Subgroup.mem_sup_left ⟨mem_conjSubgroup_iff₁₂.2 (by
    simpa [mul_assoc] using mem_procyclic_conj_iff₄.1 (map_mem_cyc_of_mem_cyc k.toMonoidHom h m (mem_conjSubgroup_iff₁₂.1 a.1))), o.2 _ h u a.2⟩) fun u a => Subgroup.mem_sup_right (map_mem_pResidual k.toMonoidHom h (o.2 _ h) a))
end
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {κ : E →* MulAut Q}
theorem finite_orbit_of_finite_cyclic_classes [CompactSpace E] (hκ : Continuous fun a : E × Q => κ a.1 a.2) {I : Type} [Finite I] (c : I → Q) {y : Q} (py : Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1))
    (h : ∀ e, ∃ i f, κ e y ∈ cj f (Cyc (c i))) : HasFiniteOrbitUnder κ Set.univ y := by
  have ck : ∀ e, Continuous (κ e).toMonoidHom := fun e => hκ.comp (Continuous.prodMk_right e)
  let M : Submonoid E := ⟨⟨{e | ∃ q, q⁻¹ * κ e y * q ∈ Cyc y}, fun {a b} ⟨q, u⟩ ⟨s, v⟩ => ⟨κ a s * q, by
    simpa [mul_assoc] using mem_procyclic_conj_iff₄.1 (map_mem_cyc_of_mem_cyc _ (ck a) (mem_procyclic_conj_iff₄.2 u) v)⟩⟩, 1, by simpa using self_mem_procyclic₃ y⟩
  have cl : IsClosed (M : Set E) := by
    convert isClosedMap_fst_of_compactSpace _ ((Subgroup.isClosed_topologicalClosure (Subgroup.zpowers y)).preimage (f := fun a : E × Q => a.2⁻¹ * κ a.1 y * a.2)
      ((continuous_snd.inv.mul (hκ.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd)) using 1
    ext e
    exact ⟨fun ⟨q, u⟩ => ⟨(e, q), u, rfl⟩, fun ⟨a, u, b⟩ => ⟨a.2, b ▸ u⟩⟩
  let H : Subgroup E := ⟨M, fun {e} m => closure_minimal (s := Set.range fun n : ℕ => e ^ n) (fun _ ⟨n, o⟩ => o ▸ M.pow_mem m n) cl
    ((closure_range_zpow_eq_pow e).le (subset_closure ⟨-1, zpow_neg_one e⟩))⟩
  choose i f m using h
  have pe : ∀ e, Tendsto (fun k : ℕ => ((f e)⁻¹ * κ e y * f e) ^ p ^ k) atTop (𝓝 1) := fun e => by
    have i := fun k => conj_pow (i := k) (a := (f e)⁻¹) (b := κ e y)
    simp only [inv_inv] at i
    simpa [Function.comp_def, i] using ((((ck e).tendsto 1).comp py).const_mul (f e)⁻¹).mul_const (f e)
  have t : ∀ a b, (f b)⁻¹ * κ b y * f b ∈ Cyc ((f a)⁻¹ * κ a y * f a) → a⁻¹ * b ∈ H := fun a b o => ⟨κ a⁻¹ (f b * (f a)⁻¹), by
    have := mem_procyclic_conj_iff₄.1 (map_mem_cyc_of_mem_cyc _ (ck a⁻¹) (y := κ a⁻¹ (f a)⁻¹ * y * (κ a⁻¹ (f a)⁻¹)⁻¹) (by simpa using self_mem_procyclic₃ _) o)
    simpa [mul_assoc] using this⟩
  have : Finite (E ⧸ H) := .of_injective (fun s => i s.out) fun a b o => by
    rw [← a.out_eq', ← b.out_eq']
    exact (mem_procyclic_or_mem_procyclic_of_proP (mem_conjSubgroup_iff₁₂.1 (m a.out)) (mem_conjSubgroup_iff₁₂.1 ((show i a.out = i b.out from o) ▸ m b.out)) (pe _) (pe _)).elim (fun u => (QuotientGroup.eq.2 (t _ _ u)).symm) fun u => QuotientGroup.eq.2 (t _ _ u)
  have := H.finiteIndex_of_finite_quotient
  exact ⟨⟨H, H.isOpen_of_isClosed_of_finiteIndex cl⟩, fun e m _ => m.imp fun _ => mem_procyclic_conj_iff₄.2⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem classFixedByOpenPart_map {N C : Subgroup Q} (o : IsOpenCharacteristicSubgroup N) (e : E) (ck : Continuous (κ e)) (h : ClassFixedByOpenPart κ Set.univ N C) : ClassFixedByOpenPart κ Set.univ N (C.map (κ e).toMonoidHom) := by
  obtain ⟨U, h⟩ := h
  refine ⟨U.comap (MulAut.conj e⁻¹).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const), fun a m _ => ?_⟩
  obtain ⟨w, n, k⟩ := h _ m trivial
  refine ⟨κ e w, o.2 _ ck w n, ?_⟩
  have := congrArg (Subgroup.map (κ e).toMonoidHom) k
  simp only [cj, Subgroup.map_map] at this ⊢
  convert this using 2 <;> ext <;> simp
omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem exists_map_mark_mem_cyc_conj {n : ℕ} {x : Fin n → Q} {j : Q →* E} {r : E → padicAbsGaloisGroup p} (h : ActsOnMarksAsRootsOfUnity x j (r ·)) (i : Function.Injective j) (c : ∀ e q, j (κ e q) = e * j q * e⁻¹) (e : E) (a : Fin n) :
    ∃ g, κ e (x a) ∈ Cyc (g * x a * g⁻¹) := by
  obtain ⟨f, y, u, v⟩ := h e a
  obtain rfl := i ((c e _).trans u.symm)
  refine ⟨f⁻¹, mem_procyclic_conj_iff₄.2 (mem_procyclic_iff_forall_quotient.2 fun N => ?_)⟩
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : NeZero N.toSubgroup.index := ⟨N.toSubgroup.index_ne_zero_of_finite⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N.toSubgroup.index
  obtain ⟨k, -, w⟩ := z.eq_pow_of_pow_eq_one (ξ := r e ζ) (by rw [← map_pow, z.pow_eq_one, map_one])
  refine ⟨k, (QuotientGroup.eq_iff_div_mem.2 ?_).symm⟩
  simp only [div_eq_mul_inv, inv_inv, zpow_natCast]
  exact v N k fun ξ o => by
    obtain ⟨l, -, rfl⟩ := z.eq_pow_of_pow_eq_one o
    show r e _ = _
    rw [map_pow, ← w, ← pow_mul, ← pow_mul, mul_comm]
end
theorem finiteOrbit_cyclicClasses_of_lemmas (sl : SL) (lp : CurveOrEdgesDichotomy) (sg : ProPElementInTraceAtAllLevels) : UnramifiedProfiniteWeightStatement := by
  intro p _ Y Z W Q E _ _ _ _ _ _ _ _ _ _ _ j π κ ρ u g n a b x pa ma w np
  obtain ⟨t, w0, w1, gl⟩ := sl p Y Z W Q E j π κ ρ u g n a b x pa ma w
  have := localConverse_totallyDisconnectedSpace u
  refine ⟨t, (apply_pointGroup_of_AA u t lp g n a b x pa (Ma_codRestrict (BxS W π t) (incl_mem_decompositionSubgroup u t) ma) ((Wg_subtype_iff κ (ρ ∘ π) (BxS W π t)).2 w0) fun o => (weightOne_comp_subtype_iff κ (ρ ∘ π) (BxS W π t)).2 (w1 o)).elim
    (Fc_subtype_iff κ (ρ ∘ π) (BxS W π t) _ _).1 fun ⟨k, c, h⟩ => False.elim ?_⟩
  have cj' := u.2.2.2.2.2.2.1
  have hκ : Continuous fun a : E × Q => κ a.1 a.2 := (u.2.1.isClosedEmbedding u.2.2.1).isInducing.continuous_iff.2
    (((continuous_fst.mul (u.2.1.comp continuous_snd)).mul continuous_fst.inv).congr fun a => (cj' _ _).symm)
  have ck : ∀ e, Continuous (κ e) := fun e => hκ.comp (Continuous.prodMk_right e)
  have ck' : ∀ e, Continuous (κ e).symm := fun e => by simpa using ck e⁻¹
  obtain ⟨y, m, py, o⟩ := exists_proP_part_mem_procyclic p (c 0)
  have s := fun z => sg p Q _ g n a b x c z Y.odd pa
  have nd := fun N i f r => (h N _ r).2 ⟨i, f, rfl⟩
  have top : IsOpenCharacteristicSubgroup (⊤ : Subgroup Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have le : ∀ D : Subgroup Q, IsClosed (D : Set Q) → Op p ⊤ ≤ D → y ∈ D → CyclicTraceOnLevel p ⊤ 1 (c 0) ≤ D := fun D d l q =>
    sup_le (fun v r => by simpa using procyclic_le_of_isClosed₃ d (by simpa using D.mul_mem q (l o)) (mem_conjSubgroup_iff₁₂.1 r.1)) l
  refine (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit u.2.2.1 cj' y).1 (np y (fun e => not_le_pResidual_of_maxCyclic_level (nd _ 0 1 top).1 (le _ (isClosed_pResidual top.1) le_rfl (e ▸ one_mem _))) (fun ⟨i, f, q⟩ => ?_) py) (finite_orbit_of_finite_cyclic_classes hκ c py fun e => ?_)
  · have v := (s y).1 _ i f top
    exact (nd _ 0 1 top).2.1 i f (maxCyclic_level_eq_of_le top.1 (nd _ 0 1 top).1 v (le _ (isClosed_of_maxCyclic_level top.1 v) le_sup_right (Subgroup.mem_sup_left ⟨mem_conjSubgroup_iff₁₂.2 (mem_procyclic_conj_iff₄.1 q), trivial⟩)))
  · refine ((s _).2 (fun N i f r => (nd N i f r).1) (by simpa [Function.comp_def] using ((ck e).tendsto 1).comp py)).2 fun N r => ?_
    obtain ⟨m1, m2, m3⟩ := nd N 0 1 r
    obtain ⟨U, hU⟩ := classFixedByOpenPart_map r e (ck e) (gl N _ r m1 ((classFixedByOpenPart_comp_subtype_iff κ (BxS W π t) _ _).1 m3))
    obtain ⟨i, f, q⟩ := (h N _ r).1 ⟨Mx_map_mulAut r m1 _ (ck e) (ck' e), fun i f q => by
      obtain ⟨d, v⟩ := exists_map_mark_mem_cyc_conj ma u.2.2.1 cj' e⁻¹ i
      refine m2 i _ (maxCyclic_level_eq_of_le r.1 m1 ((s y).1 _ _ _ r) (le_trans (fun z l => ?_) (Tc_map_le r _ (ck _) v f)))
      exact ⟨κ e z, q.le ⟨z, l, rfl⟩, by simp⟩, (classFixedByOpenPart_comp_subtype_iff κ (BxS W π t) _ _).2 ⟨U, fun d l _ => hU d l trivial⟩⟩
    refine ⟨i, f, fun z l => q.le (Subgroup.mem_map_equiv.2 (Subgroup.mem_sup_left ⟨mem_conjSubgroup_iff₁₂.2 ?_, r.2 _ (ck' e) z l.2⟩))⟩
    simpa using map_mem_cyc_of_mem_cyc (κ e).symm.toMonoidHom (ck' e) (by simpa using m) l.1
end ProPGrothendieck.MarkedSurfaceGroups
