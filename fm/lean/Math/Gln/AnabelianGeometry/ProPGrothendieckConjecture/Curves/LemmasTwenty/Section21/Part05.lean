import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P Multiplicative
open scoped Classical
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem t_sep (K : Subgroup Q) [K.Normal] (c : IsClosed (K : Set Q)) {y} (n : y ∉ K) : ∃ W : OpenNormalSubgroup Q, K ≤ W.toSubgroup ∧ y ∉ W := by
  obtain ⟨N, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul y)) (by simpa using n)
  refine ⟨⟨⟨K ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩, inferInstanceAs (K ⊔ N.toSubgroup).Normal⟩, le_sup_left, fun m => ?_⟩
  obtain ⟨a, u, b, v, rfl⟩ := (Subgroup.mul_normal K N.toSubgroup).le m
  exact o (inv_mem v) (by simpa using u)
theorem mem_cusp_closure_of_pow_mem {p r : ℕ} [hp : Fact p.Prime] (S : CuspidalExtension.ProPSurfaceGroup p 1 r Q) (K : Subgroup Q) [K.Normal] (c : IsClosed (K : Set Q)) (ab : commutator Q ≤ K) (k1 : ∀ i, S.c i (ofAdd 1) ∈ K)
    (k2 : ∀ H : Subgroup Q, H.Normal → IsClosed (H : Set Q) → (∀ i, S.c i (ofAdd 1) ∈ H) → K ≤ H) {n : ℕ} (n0 : n ≠ 0) {y} (m : y ^ n ∈ K) : y ∈ K := by_contra fun o => by
  obtain ⟨W, l, o⟩ := t_sep K c o
  obtain ⟨e, n, u, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.1.ne_one
  obtain ⟨s, hs⟩ := S.pro W.toOpenSubgroup
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  let _ : CommGroup (Q ⧸ W.toSubgroup) := { mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 (ab.trans l)).is_comm.comm }
  have ex : ∀ g : Q ⧸ W.toSubgroup, g ^ p ^ s = 1 := fun g => hs ▸ pow_card_eq_one'
  have : ∀ (u v : ZMod (p ^ (e + s))) (g : Q ⧸ W.toSubgroup), ∃ f : Q →* Q ⧸ W.toSubgroup, IsLocallyConstant f ∧ f (S.a 0) = g ^ u.val ∧ f (S.b 0) = g ^ v.val ∧ (∀ i, f (S.c i (ofAdd 1)) = 1) ∧ f y = 1 := fun a b g => by
    obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := S.univ (Multiplicative (ZMod (p ^ (e + s)))) (.of_card (n := e + s) (by simp)) (fun _ => ofAdd a) (fun _ => ofAdd b) (fun _ => 1) (by simp [CuspidalExtension.rel])
    let φ : Multiplicative (ZMod (p ^ (e + s))) →* Q ⧸ W.toSubgroup := .mk' (fun z => g ^ z.toAdd.val) fun a b => by
      rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (by rw [pow_add, mul_comm, pow_mul, ex, one_pow]), pow_add]
    refine ⟨φ.comp t, t1.comp φ, congrArg φ (t2 0), congrArg φ (t3 0), fun i => (congrArg φ (t4 i)).trans φ.map_one, ?_⟩
    have : (p ^ e * n) • (t y).toAdd = 0 := congrArg toAdd ((map_pow t y _).symm.trans (k2 t.ker inferInstance (t1.isClosed_fiber 1) t4 m))
    rw [← ZMod.natCast_zmod_val (t y).toAdd, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_assoc] at this
    obtain ⟨j, w⟩ := ((hp.1.coprime_iff_not_dvd.2 u).pow_left s).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.1.pos _) ((pow_add p e s).symm.dvd.trans this))
    show g ^ (t y).toAdd.val = 1
    rw [w, pow_mul, ex, one_pow]
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := this (1 : ℕ) 0 (S.a 0)
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := this 0 (1 : ℕ) (S.b 0)
  have z : ∀ g : Q ⧸ W.toSubgroup, g ^ ((1 : ℕ) : ZMod (p ^ (e + s))).val = g := fun g => by rw [ZMod.val_natCast, ← pow_eq_pow_mod _ (by rw [pow_add, mul_comm, pow_mul, ex, one_pow]), pow_one]
  have := (S.univ _ (.of_card hs) (fun i => (S.a i : Q ⧸ W.toSubgroup)) (fun i => S.b i) (fun _ => 1) (by simp [CuspidalExtension.rel])).unique (y₁ := QuotientGroup.mk' _) (y₂ := f * g)
    ⟨have := QuotientGroup.discreteTopology W.isOpen; (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun _ => rfl, fun _ => rfl, fun i => (QuotientGroup.eq_one_iff _).2 (l (k1 i))⟩
    ⟨f1.mul g1, Fin.forall_fin_one.2 (by rw [MonoidHom.mul_apply, f2, g2, z]; simp), Fin.forall_fin_one.2 (by rw [MonoidHom.mul_apply, f3, g3, z]; simp), fun i => by simp [f4, g4]⟩
  exact o ((QuotientGroup.eq_one_iff _).1 ((DFunLike.congr_fun this y).trans (by simp [f5, g5])))
theorem KeepsCusps₂.inv {𝓘 : Set (Set Q)} {α} (k : KeepsCusps₂ 𝓘 α) : KeepsCusps₂ 𝓘 α⁻¹ := ⟨k.1.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv), fun y => (k.2 _).symm.trans (by simp)⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {C : Set (ValuationSubring M)}
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem proP_openSubgroup (pro : CuspidalExtension.IsProPGroup₃ p Q) (O : OpenSubgroup Q) : CuspidalExtension.IsProPGroup₃ p O.toSubgroup := fun U => (pro ⟨U.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ U.isOpen⟩).elim fun _ o =>
  ((Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype _).symm.trans o))).imp fun _ o => o.2
theorem image_cusp_group_eq_of_keepsCusps {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) {α} (k : KeepsCusps₂ 𝓘 α) {H H'} (m : H ∈ 𝓘) (m' : H' ∈ 𝓘) {y} (a : y ∈ H) (b : α y ∈ H') (o : y ≠ 1) : α '' H = H' := by
  obtain ⟨cy, ml, -⟩ := marks_conj_stable_and_finite mc
  have : ∀ {α H H' y}, KeepsCusps₂ 𝓘 α → H ∈ 𝓘 → H' ∈ 𝓘 → y ∈ H → α y ∈ H' → y ≠ 1 → H ⊆ α ⁻¹' H' := fun {α H H' y} k m m' a b o => by
    obtain ⟨u, rfl⟩ := cy H m
    obtain ⟨G, g, c⟩ := (k.2 u).2 ⟨_, m, subset_closure (Subgroup.mem_zpowers u)⟩
    obtain ⟨v, rfl⟩ := cy G g
    have := closure_minimal ((Subgroup.zpowers_le (H := (Subgroup.zpowers v).topologicalClosure.comap α.toMonoidHom)).2 c) (isClosed_closure.preimage k.1)
    exact ml _ g _ m' _ (this a) b (by simpa using o) ▸ this
  exact (Set.image_subset_iff.2 (this k m m' a b o)).antisymm fun z w => ⟨_, this k.inv m' m b (by simpa using a) (by simpa using o) w, by simp⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem t_mc (G : IsProPCurveGroup p C h) {x y : Q} (n : x * y ≠ y * x) : IsHyperbolicCurveProGroup p {p} {H | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ H = AbsoluteGenusZero.InertiaImage h V} M C h := by
  obtain ⟨x, rfl⟩ := G.2.2.1 x
  obtain ⟨y, rfl⟩ := G.2.2.1 y
  exact ⟨G.1, G.2.1, G.2.2.1, G.2.2.2.trans (q2_nu M C).symm, ⟨x, y, fun o => n (by simpa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using (G.2.2.2.trans (q2_nu M C).symm).ge o)⟩, rfl⟩
theorem t_z (hp : p ≠ 2) (G : IsProPCurveGroup p C h) (n : ∃ x y : Q, x * y ≠ y * x) (η : X.Ω ≃ₐ[Qb p] X.Ω) (W : OpenSubgroup Q) (o : ∀ u, h u ∈ W → ∃ w : ProPGrothendieck.Ge M, (∀ z, u.1 (η z) = η (w.1 z)) ∧ h w = h u) : ∃ d ∈ h.ker, ∀ z, d.1 z = η z := by
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M C Q h G n
  have : ∀ N : OpenSubgroup Q, ∃ d, h d ∈ N ∧ ∀ z, d.1 z = η z := fun N => by
    obtain ⟨V, L, Y, k, q, l, ⟨a, b, -, c⟩, -⟩ := lf (N ⊓ W)
    have := fun z (m : z ∈ L) => commuting_automorphism_fixes_tower b η ⊤ isOpen_univ (fun u _ => by
      obtain ⟨v, e⟩ := exists_geometric_element_eq_ringEquiv (M := M) u.1.toRingEquiv fun z m => u.1.commutes ⟨z, a m⟩
      have m := (c v).1.2 fun z m => (e z).trans (u.1.commutes ⟨z, m⟩)
      obtain ⟨w, f, g⟩ := o v (l m).2
      obtain ⟨w', f'⟩ := exists_geometric_element_eq_ringEquiv (M := L) w.1.toRingEquiv ((c w).1.1 (g ▸ m))
      exact ⟨w', fun z => (e _).symm.trans ((f z).trans (congrArg η (f' z).symm)), by rw [(c w).2 w' f', g, (c v).2 u fun z => (e z).symm]⟩) z fun u _ => u.1.commutes ⟨z, m⟩
    exact (exists_geometric_element_eq_ringEquiv (M := M) η.toRingEquiv fun z m => this z (a m)).imp fun d e => ⟨(l ((c d).1.2 fun z m => (e z).trans (this z m))).1, e⟩
  refine (this ⊤).imp fun d e => ⟨by_contra fun m => ?_, e.2⟩
  obtain ⟨N, -, m⟩ := t_sep ⊥ isClosed_singleton m
  obtain ⟨d', a, b⟩ := this N.toOpenSubgroup
  exact m ((geometric_group_ext fun z => (b z).trans (e.2 z).symm : d' = d) ▸ a)
theorem t_nu (C : Set (ValuationSubring M)) : (MaxProPUnramifiedKernel M C p).Normal ∧ IsClosed (MaxProPUnramifiedKernel M C p : Set (ProPGrothendieck.Ge M)) := ⟨⟨fun n m g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 m U u) g⟩,
  by rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1⟩
variable (h) in
def tK {P : Type} [Group P] {O : Subgroup Q} (q : O →* P) : Prop := ∀ H : Subgroup O, H.Normal → IsClosed (H : Set O) → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → (∀ z, z.1 ∈ AbsoluteGenusZero.InertiaImage h V → q z = 1) → ∀ z, z.1 ∈ AbsoluteGenusZero.InertiaImage h V → z ∈ H) → q.ker ≤ H
omit [CompactSpace Q] in
theorem t_gh (G : IsProPCurveGroup p C h) {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] (pro : CuspidalExtension.IsProPGroup₃ p P) (S : OpenSubgroup Q) (q : S.toSubgroup →* P) (qc : Continuous q) (qs : Function.Surjective q) (hq : tK h q) :
    ∃ (L : IntermediateField (Qb p) X.Ω) (C : _) (k : ProPGrothendieck.Ge L →* P) (j : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge M), IsProPCurveGroup p C k ∧ (∀ z, z ∈ L ↔ ∀ u, h u ∈ S → u.1 z = z) ∧ (∀ u, h u ∈ S → ∃ v, j v = u) ∧ ∀ v, (∀ z, (j v).1 z = v.1 z) ∧ ∃ m, k v = q ⟨h (j v), m⟩ := by
  obtain ⟨v, hc, hs, hk⟩ := G
  have := v.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have o : IsOpen (S.toSubgroup.comap h : Set (ProPGrothendieck.Ge M)) := S.isOpen.preimage hc
  let W : ClosedSubgroup (X.Ω ≃ₐ[M] X.Ω) := ⟨(S.toSubgroup.comap h).comap ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup),
    (Subgroup.isClosed_of_isOpen _ o).preimage (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (fixedField W.1).restrictScalars (Qb p) := ⟨_, rfl⟩
  have e : ∀ u : ProPGrothendieck.Ge M, h u ∈ S ↔ ∀ z ∈ L, u.1 z = z := fun u => hL ▸
    (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) u.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have l : M ≤ L := fun x m => hL ▸ (fixedField W.1).algebraMap_mem ⟨x, m⟩
  have mL : ∀ z, z ∈ L ↔ ∀ u, h u ∈ S → u.1 z = z := fun z => ⟨fun m u n => (e u).1 n z m, fun m => hL ▸ fun s => m ⟨s.1, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩ s.2⟩
  have cv := AbsoluteGenusZero.cv_of_isOpen_fixing v l (by convert o using 1; exact Set.ext fun u => (e u).symm)
  clear hL
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  have := isGalois_of_isAlgClosed_of_charZero L
  obtain ⟨j, jc, ji, je, jj, jr⟩ := klR (L := M) (C := C) (M := L) (fun _ => .rfl) (inclusion l : M →+* L) fun _ => rfl
  have r1 : ∀ s, h.comp j s ∈ S.toSubgroup := fun s => (e _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)
  have r2 : ∀ u, h u ∈ S → u ∈ j.range := fun s m => jr s ((e s).1 m)
  have jo : IsOpen (j.range : Set (ProPGrothendieck.Ge M)) := Subgroup.isOpen_mono (H₁ := S.toSubgroup.comap h) r2 o
  let h' := (h.comp j).codRestrict _ r1
  have c' : Continuous h' := (hc.comp jc).subtype_mk _
  have s' : Function.Surjective h' := fun y => by
    obtain ⟨u, w⟩ := hs y
    obtain ⟨t, rfl⟩ := r2 u (w ▸ y.2)
    exact ⟨t, Subtype.ext w⟩
  rw [klP] at hk
  let D := {W : ValuationSubring L | W.comap (inclusion l : M →+* L) ∈ C ∧ ∃ V, V.comap (algebraMap L _) = W ∧ ¬ AbsoluteGenusZero.InertiaImage (q.comp h') V ⊆ {1}}
  obtain ⟨n1, n2⟩ := t_nu D
  refine ⟨L, D, q.comp h', j, ⟨⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, (klF l cv.1 v.2.2.2.2).subset fun _ m => m.1⟩, qc.comp c', qs.comp s', le_antisymm (fun t m => ?_)
    (Nu_le_comap_of_Iv_subset pro (qc.comp c') (qs.comp s') ⊥ isClosed_singleton fun V a b => by_contra fun n => b ⟨by_contra fun o => n ?_, V, rfl, n⟩)⟩, mL, r2, fun v => ⟨je v, _, rfl⟩⟩
  · obtain ⟨t', a, b⟩ := hq ((MaxProPUnramifiedKernel L D p).map h') (n1.map _ s') (n2.isCompact.image c').isClosed (fun V a b z ⟨u, c, w⟩ => by
      obtain ⟨s, rfl⟩ := r2 u (w ▸ z.2)
      refine ⟨s, Subgroup.mem_sInf.2 fun U m => m.2.2.2 V a (fun ⟨_, V', e, n⟩ => n ?_) s fun x m => je s x ▸ c x m, Subtype.ext w⟩
      obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ _ _ e.symm
      rw [AbsoluteGenusZero.iv_eq_conj_image ⟨g, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed L g⟩ e]
      rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
      simp [b (h' s) ⟨j s, fun x o => (je s x).symm ▸ m x o, rfl⟩]) m
    refine (mul_mem_cancel_left (inv_mem a)).1 ((klP p).ge (klB j jc ji jo (fun u m => r2 u (by rw [show h u = 1 from hk.ge m]; exact one_mem _)) (fun _ u g => klS g.1 rfl u)
      (fun t m => (jj.le m).imp fun V a => ⟨a.1, fun o => a.2.1 o.1, a.2.2⟩) le_rfl (hk.le (congrArg Subtype.val (show h' (t'⁻¹ * t) = 1 by simp [b])))))
  rintro _ ⟨s, m, rfl⟩
  exact (congrArg q (show h' s = 1 from Subtype.ext (hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 (jj.ge ⟨V, a, o, m⟩)) :))).trans q.map_one
theorem level_quotient_surjective (G : IsProPCurveGroup p C h) (pro : CuspidalExtension.IsProPGroup₃ p Q) (l : A.LayerWithFilledCusps h) : Function.Surjective l.q ∧ tK h l.q := by
  obtain ⟨-, ⟨D, _, m⟩, -⟩ := l.fe
  obtain ⟨⟨v, -, s, k⟩, -⟩ := q2_gh m
  have := G.1.2.2.2.1
  have := v.2.2.2.1
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : MeasureValuedCocycles.Pf Q := {}
  have : MeasureValuedCocycles.Pf l.O.toSubgroup := {}
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l.le
  let h' := (h.comp j).codRestrict l.O.toSubgroup fun v => ((l.on G).2 v).elim fun u o => show h (j v) ∈ l.O from (geometric_group_ext fun z => (o.2 z).trans (je v z).symm : u = j v) ▸ o.1
  have e : ∀ v, l.q (h' v) = l.k v := fun v => l.lk.2 _ _ _ (je v)
  have s0 : ∀ u, h u ∈ l.O → u ∈ j.range := fun u m => jr u fun z o => (l.lk.1 z).1 o u m
  have s' : Function.Surjective h' := fun y => (G.2.2.1 y).elim fun u w => (s0 u (w ▸ y.2)).imp fun t o => Subtype.ext ((congrArg h o).trans w)
  refine ⟨s.forall.2 fun v => ⟨_, e v⟩, fun H _ c o => s'.forall.2 fun t m => Nu_le_comap_of_Iv_subset (proP_openSubgroup pro l.O) ((G.2.1.comp jc).subtype_mk _) s' H c (fun V a b => ?_) (k.le ((e t).symm.trans m))⟩
  rintro _ ⟨s, m, rfl⟩
  refine o V a (fun z ⟨u, c, w⟩ => ?_) _ ⟨j s, fun x o => (je s x).symm ▸ m x o, rfl⟩
  obtain ⟨s, rfl⟩ := s0 u (w ▸ z.2)
  exact (congrArg l.q (Subtype.ext w)).symm.trans ((e s).trans (k.ge (Subgroup.mem_sInf.2 fun U m => m.2.2.2 V a b s fun x m => je s x ▸ c x m)))
theorem t_mv {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (pro : CuspidalExtension.IsProPGroup₃ p Q) (l : A.LayerWithFilledCusps h) {α} (k : KeepsCusps₂ 𝓘 α) : ∃ (L : IntermediateField (Qb p) X.Ω) (C : _) (k : ProPGrothendieck.Ge L →* l.P) (j : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge M), IsProPCurveGroup p C k ∧ (∀ z, z ∈ L ↔ ∀ u, α⁻¹ (h u) ∈ l.O → u.1 z = z) ∧
    (∀ u, α⁻¹ (h u) ∈ l.O → ∃ v, j v = u) ∧ ∀ v, (∀ z, (j v).1 z = v.1 z) ∧ ∃ m, k v = l.q ⟨α⁻¹ (h (j v)), m⟩ := by
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨s, t⟩ := level_quotient_surjective G pro l
  have : MeasureValuedCocycles.Pf l.P := {}
  let a : l.O.toSubgroup →* l.O.toSubgroup.comap α⁻¹.toMonoidHom := (α.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun y => show α⁻¹ (α y) ∈ l.O by simp
  have e : ∀ y, α⁻¹.toMonoidHom.subgroupComap _ (a y) = y := fun y => Subtype.ext (α.symm_apply_apply _)
  refine t_gh G l.fe.1.1 (l.O.comap α⁻¹.toMonoidHom k.inv.1) (l.q.comp (α⁻¹.toMonoidHom.subgroupComap _)) ((l.on G).1.comp ((k.inv.1.comp continuous_subtype_val).subtype_mk _)) (s.comp fun y => ⟨_, e y⟩) fun H nH c o y m =>
    Set.mem_of_eq_of_mem (Subtype.ext (α.apply_symm_apply _).symm) (t (H.comap a) (nH.comap a) (c.preimage ((k.1.comp continuous_subtype_val).subtype_mk _)) (fun V v b z w => ?_) m)
  obtain rfl | n := eq_or_ne z 1
  · exact one_mem _
  have iV := mc.2.2.2.2.2.ge ⟨V, v, rfl⟩
  obtain ⟨_, i, u⟩ := (k.2 z).2 ⟨_, iV, w⟩
  obtain ⟨V', v', rfl⟩ := mc.2.2.2.2.2.le i
  exact o V' v' (fun y m => b _ (((image_cusp_group_eq_of_keepsCusps mc k iV i w u (by simpa using n)).ge m).elim fun x o => Set.mem_of_eq_of_mem (α.symm_apply_eq.2 o.2.symm) o.1)) _ u
theorem keepsCusps_conj {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (g : Q) : KeepsCusps₂ 𝓘 (MulAut.conj g) :=
  have : ∀ g, ∀ y ∈ ⋃₀ 𝓘, g * y * g⁻¹ ∈ ⋃₀ 𝓘 := fun g y ⟨H, a, b⟩ => ⟨_, (marks_conj_stable_and_finite mc).2.2.1 H a g, y, b, rfl⟩
  ⟨show Continuous (g * · * g⁻¹) by fun_prop, fun y => ⟨fun o => by simpa [mul_assoc] using this g⁻¹ _ o, this g y⟩⟩
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem t_le {J : Set Q} {H : Subgroup Q} (c : IsClosed (H : Set Q)) (o : J ⊆ H) : (Subgroup.closure J).topologicalClosure ≤ H := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 o) c
omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem t_in {J : Set Q} {y} (m : y ∈ J) : y ∈ (Subgroup.closure J).topologicalClosure := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem ker_le_maxProPUnramifiedKernel (G : IsProPCurveGroup p C h) : h.ker ≤ MaxProPUnramifiedKernel M ∅ p := G.2.2.2.trans_le (sInf_le_sInf fun _ u => ⟨u.1, u.2.1, u.2.2.1, fun V a _ => u.2.2.2 V a id⟩)
theorem t_K (sf : SurfaceWordLemma) (hp : p ≠ 2) {r} {x : Fin (r + 2) → Q} (fe : A.IsFreeProPOn₂ p x) {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (g1 : G1 M) {K : Subgroup Q} (hK : (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure = K) :
    K.Normal ∧ (∀ α, KeepsCusps₂ 𝓘 α → ∀ y ∈ K, α y ∈ K) ∧ commutator Q ≤ K ∧ K ≠ ⊤ ∧ ∀ n ≠ 0, ∀ y, y ^ n ∈ K → y ∈ K := by
  subst hK
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨-, s, S, hS⟩ := sf p _ Q M C r x h 𝓘 hp fe mc g1
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have : MeasureValuedCocycles.Pf Q := {}
  have cl := (Subgroup.closure (⋃₀ 𝓘)).isClosed_topologicalClosure
  have a := fun α (k : KeepsCusps₂ 𝓘 α) => t_le (H := (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure.comap α.toMonoidHom) (cl.preimage k.1) fun y m => t_in ((k.2 y).2 m)
  have n : (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure.Normal := ⟨fun y m g => a _ (keepsCusps_conj mc g) m⟩
  have b : commutator Q ≤ (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure := by
    rw [commutator, ← h.range_eq_top.2 G.2.2.1, ← map_commutator_eq, Subgroup.map_le_iff_le_comap]
    exact g1.2.trans (Nu_le_comap_of_Iv_subset fe.1 G.2.1 G.2.2.1 _ cl fun V v _ y m => t_in ⟨_, mc.2.2.2.2.2.ge ⟨V, v, rfl⟩, m⟩)
  refine ⟨n, a, b, fun o => g1.1 (top_unique ((Subgroup.comap_mono (o.ge.trans (t_le (H := (MaxProPUnramifiedKernel M ∅ p).map h) ((t_nu ∅).2.isCompact.image G.2.1).isClosed ?_))).trans_eq (Subgroup.comap_map_eq_self (ker_le_maxProPUnramifiedKernel G)))),
    fun n n0 y => mem_cusp_closure_of_pow_mem S _ cl b (fun i => t_in ⟨_, (hS.ge ⟨i, 1, rfl⟩).1, _, ⟨ofAdd 1, rfl⟩, by simp⟩) (fun H _ c o => t_le c fun y ⟨I, i, m⟩ => ?_) n0⟩
  · rintro _ ⟨_, i, m⟩
    obtain ⟨V, v, rfl⟩ := mc.2.2.2.2.2.le i
    exact m.imp fun s o => ⟨Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v id s o.1, o.2⟩
  obtain rfl | e := eq_or_ne I {1}
  · exact m ▸ H.one_mem
  obtain ⟨i', q, rfl⟩ := hS.le ⟨i, e⟩
  obtain ⟨z, m, rfl⟩ := m
  exact ‹H.Normal›.conj_mem _ (closure_minimal (Subgroup.zpowers_le_of_mem (o i')) c ((ForallProSigmaSurfaceQuotients.range_eq_closure_zpowers (S.c i').toMonoidHom (S.c i').continuous).le m)) q
end
open AbsoluteGrothendieck.ResiduesAndForms.C.Res in
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp Ine) in
theorem fixesAtMostOnePlace_holds : FixesAtMostOnePlace := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ L C r x h 𝓘 _ _ mc V W hV hW y ⟨a₀, b⟩ o
  obtain ⟨⟨c, h1, h2, h3⟩, n⟩ := q2_gh mc
  have := algebraicClosure.isAlgClosure (PadicAlgCl p) Ω
  have := IsAlgClosure.isAlgClosed (PadicAlgCl p) (K := algebraicClosure (PadicAlgCl p) Ω)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : MeasureValuedCocycles.Pf Q := {}
  have := c.2.2.2.1
  have := hs_gal L
  obtain ⟨⟨_, _, _, _, -⟩, al, -, -, ψ, S, q1, -, q2, -, q3⟩ := geometricGroup_comparison p _ Ω L C c
  let D := ForallProSigmaSurfaceQuotients.functionFieldOverSelf (algebraicClosure (PadicAlgCl p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) Ω
  let π := h.comp ψ.toMonoidHom
  have hπ : Grp p S π := ⟨h1.comp q1, h2.comp ψ.surjective, fun γ => (SetLike.ext_iff.1 h3 _).trans (q3 γ)⟩
  let f := fun (W : ValuationSubring Ω) (hW : IsPlaceTrivialOnConstants (PadicAlgCl p) W) => (⟨W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω), fun c => hW.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hW.1
    (valuationSubring_eq_top_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField L) W fun a => (show a ∈ W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω) from e ▸ trivial))⟩ : Place (algebraicClosure (PadicAlgCl p) Ω) (CurvesBelowTowersStatements.GeometricFunctionField L))
  have key : ∀ W hW, AbsoluteGenusZero.InertiaImage h W = π '' {δ | Ine (f W hW) W δ} := fun W hW => Set.ext fun u => by
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨δ, rfl⟩ := ψ.surjective s
      exact ⟨δ, ⟨rfl, fun z => by rw [← q2]; exact ((MarkedLine.stabilizes_iff_inertia (AbsoluteGenusZero.trdeg_eq_one_of_isCurve c) hW _).2 hs z).symm⟩, rfl⟩
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨ψ δ, (MarkedLine.stabilizes_iff_inertia (AbsoluteGenusZero.trdeg_eq_one_of_isCurve c) hW _).1 fun z => by rw [q2]; exact (hδ.2 z).symm, rfl⟩
  have H := fun V hV => ForallProSigmaSurfaceQuotients.exists_ker_conj_valuationSubring_of_inertia_image_eq (C := D) hπ n (V := f V hV) (O := V) rfl
  obtain ⟨δ, a, rfl⟩ := (key V hV).le a₀
  obtain ⟨δ', a', b⟩ := (key W hW).le b
  obtain ⟨m, m1, m2⟩ := (H V hV).2 _ W δ δ' a a' b.symm o
  exact ⟨ψ m, m1, fun z => (Iff.of_eq (congrArg (· ∈ W) (q2 m z))).trans (m2 z)⟩
theorem mv_holds : MovedLevelsAreCurves := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 _ fe mc l α k
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := mc.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans mc.1.2.1, ζ := ζ, ep := hζ }
  obtain ⟨L, D, k, j, a, b, -, c⟩ := t_mv (X := X) mc fe.1 l k
  exact ⟨L, D, k, a, b, fun u v y e o => (c v).2.elim fun _ w => w.trans (congrArg l.q (Subtype.ext (α.symm_apply_eq.2 ((congrArg h (geometric_group_ext (X' := X) fun z => ((c v).1 z).trans (e z).symm)).trans o))))⟩
theorem genusOneTuplesLemma_of (sf : SurfaceWordLemma) (t5 : T5) (gu : GenusOneSurfaceGroupLemma) : GenusOneTuplesLemma := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo g H₀ m₀ o
  obtain ⟨-, s, S, hS⟩ := sf p Ω Q M C r x h 𝓘 hp fe mc g
  refine (t5 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π a b c d e f lo g H₀ m₀ ((o ∅ Set.finite_empty (Set.empty_subset _)).exists.elim fun _ w => w.imp fun _ w => w.2)).imp fun T t γ w ε pa => ?_
  obtain ⟨α, β, q, u, v, w⟩ := t γ w ε pa
  obtain ⟨z, k⟩ := gu p Q s S hp H₀ (hS.le m₀) (α⁻¹ * β) fun 𝓨 y y' => (o 𝓨 y' (hS ▸ y)).mono fun n ⟨l, ⟨U, i, 𝓕, 𝓜, m1, m2, m3, m4, m5⟩, t⟩ => ⟨U, _, ⟨𝓕, 𝓜, by
      rintro _ ⟨_, rfl | i, y⟩
      exacts [y ▸ U.one_mem, m1 ⟨_, (hS.ge i).1, y⟩], m2.trans fun H i => (em _).imp_right fun n => hS.le ⟨i, n⟩, m3, m4, m5⟩, w l _ U i ⟨𝓕, 𝓜, m1, m2, m3, Set.empty_disjoint _, m5⟩ t⟩
  exact ⟨q * α z, fun y => (u y).imp fun y' o => ⟨o.1, by beta_reduce; rw [← v, show β (h y) = α _ from α.symm_apply_eq.1 (k (h y)), ← o.2]; simp [mul_assoc]⟩⟩
end ProPGrothendieck.CurveTowers.T.U
