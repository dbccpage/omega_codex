import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.TransportAlongIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem surfaceRelation_eq_one_iff_last_eq_inv {D : Type} [Group D] {h k : ℕ} (a b : Fin h → D) (c : Fin (k + 1) → D) : CuspidalExtension.rel a b c = 1 ↔ c (Fin.last k) = (CuspidalExtension.rel a b fun i => c i.castSucc)⁻¹ := by
  rw [eq_comm (a := c _), inv_eq_iff_mul_eq_one, CuspidalExtension.rel, CuspidalExtension.rel, List.ofFn_succ', List.prod_concat, mul_assoc]
theorem exists_extension_rel_eq_one {D : Type} [Group D] {h k : ℕ} (a b : Fin h → D) (c : Fin k → D) : ∃ w : Fin (k + 1) → D, CuspidalExtension.rel a b w = 1 ∧ ∀ i, w i.castSucc = c i :=
  ⟨Fin.snoc c (CuspidalExtension.rel a b c)⁻¹, (surfaceRelation_eq_one_iff_last_eq_inv _ _ _).2 (by simp), by simp⟩
variable {p : ℕ} [hp : Fact p.Prime] {G I : Type} [Group G] [TopologicalSpace G]
variable (p) in
def hlF (x : I → G) : Prop := Dense (Subgroup.closure (Set.range x) : Set G) ∧ (∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ w : I → D, ∃ t : G →* D, IsLocallyConstant t ∧ ∀ i, t (x i) = w i) ∧
  ∀ (D : Type) [Group D] [TopologicalSpace D] [Pf D], CuspidalExtension.IsProPGroup₃ p D → ∀ w : I → D, ∃ t : G →ₜ* D, ∀ i, t (x i) = w i
variable [Pf G]
theorem exists_free_basis_of_Sf_succ {h k : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p h (k + 1) G) : ∃ x : (Fin h ⊕ Fin h) ⊕ Fin k → G, hlF p x := by
  refine ⟨Sum.elim (Sum.elim S.a S.b) fun i => S.c i.castSucc (ofAdd 1), S.dense.mono (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_)), fun D _ _ o w => ?_, fun D _ _ _ o w => ?_⟩
  · generalize e : Subgroup.closure (G := G) _ = K
    have m := fun i => e.le (Subgroup.subset_closure ⟨i, rfl⟩)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact m (.inl (.inl i))
    · exact m (.inl (.inr i))
    induction i using Fin.lastCases with
    | cast i => exact m (.inr i)
    | last =>
      have := (CuspidalExtension.rel (fun i => (⟨_, m (.inl (.inl i))⟩ : K)) (fun i => ⟨_, m (.inl (.inr i))⟩) fun i => ⟨_, m (.inr i)⟩).2
      rw [← K.subtype_apply, CuspidalExtension.map_rel] at this
      exact Set.mem_of_eq_of_mem ((surfaceRelation_eq_one_iff_last_eq_inv _ _ _).1 S.one) (inv_mem this)
  · obtain ⟨z, a, b⟩ := exists_extension_rel_eq_one (fun i => w (.inl (.inl i))) (fun i => w (.inl (.inr i))) fun i => w (.inr i)
    obtain ⟨t, l, c, d, e⟩ := (S.univ D o _ _ _ a).exists
    exact ⟨t, l, Sum.forall.2 ⟨Sum.forall.2 ⟨c, d⟩, fun i => (e _).trans (b i)⟩⟩
  obtain ⟨z, a, b⟩ := exists_extension_rel_eq_one (fun i => w (.inl (.inl i))) (fun i => w (.inl (.inr i))) fun i => w (.inr i)
  obtain ⟨t, c, d, e⟩ := (surfaceUniversalProperty_holds p h _ G S D o _ _ _ a).exists
  exact ⟨t, Sum.forall.2 ⟨Sum.forall.2 ⟨c, d⟩, fun i => (e _).trans (b i)⟩⟩
theorem exists_cusp_system_of_rank_generators (o : CuspidalExtension.IsProPGroup₃ p G) {r : ℕ} {x : I → G} (f : hlF p x) (e : Fin r ≃ I) (u : I → G) (d : Dense (Subgroup.closure (Set.range u) : Set G)) : ∃ S : CuspidalExtension.ProPSurfaceGroup p 0 (r + 1) G, ∀ i, S.c i.castSucc (ofAdd 1) = u (e i) := by
  choose c hc using fun y => ((padicPowersInProPGroups_holds p).2.2 G o y).exists
  obtain ⟨z, a, b⟩ := exists_extension_rel_eq_one (h := 0) Fin.elim0 Fin.elim0 fun i => x (e i)
  obtain ⟨y, a', b'⟩ := exists_extension_rel_eq_one (h := 0) Fin.elim0 Fin.elim0 fun i => u (e i)
  obtain ⟨T, -, -, k⟩ := changeOfSurfaceGenerators_holds p 0 (r + 1) G ⟨Fin.elim0, Fin.elim0, fun i => c (z i), o, by simpa only [hc] using a, fun D _ _ q u v w n => by
      obtain ⟨t, l, k⟩ := f.2.1 D q fun i => w (e.symm i).castSucc
      have k' : ∀ i : Fin r, t (z i.castSucc) = w i.castSucc := fun i => by rw [b, k, e.symm_apply_apply]
      refine ⟨t, ⟨l, (·.elim0), (·.elim0), fun i => ?_⟩, fun s m => locallyConstant_hom_ext_of_dense_closure f.1 _ _ m.1 l (Set.forall_mem_range.2 (e.surjective.forall.2 fun i => by rw [← b, k', ← m.2.2.2, hc]))⟩
      rw [hc]
      induction i using Fin.lastCases with
      | cast i => exact k' i
      | last =>
        rw [(surfaceRelation_eq_one_iff_last_eq_inv _ _ _).1 a, (surfaceRelation_eq_one_iff_last_eq_inv _ _ _).1 n, map_inv, CuspidalExtension.map_rel, funext k']
        congr 2 <;> exact Subsingleton.elim _ _⟩ Fin.elim0 Fin.elim0 (fun i => c (y i)) (by simpa only [hc] using a')
    (d.mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono (Set.range_subset_iff.2 (e.surjective.forall.2 fun i => .inr ⟨i.castSucc, (hc _).trans (b' i)⟩)))))
  exact ⟨T, fun i => by rw [k, hc, b']⟩
theorem exists_surfaceGroup_marking_cusp_eq [Fintype I] (o : CuspidalExtension.IsProPGroup₃ p G) {x : I → G} (f : hlF p x) {y : G} (χ : G →* Multiplicative (ZMod p)) (lc : IsLocallyConstant χ) (n : χ y ≠ 1) :
    ∃ (k : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 0 (k + 2) G), S.c 0 (ofAdd 1) = y := by
  classical
  obtain ⟨t, l, ht⟩ := f.2.1 (Multiplicative (I → ZMod p)) (fun g => ⟨1, by ext i; simp⟩) fun i => ofAdd (Pi.single i 1)
  have k : ∀ ψ : G →* Multiplicative (ZMod p), IsLocallyConstant ψ → ∀ z, toAdd (ψ z) = ∑ i, toAdd (t z) i * toAdd (ψ (x i)) := fun ψ c z =>
    congrArg toAdd (DFunLike.congr_fun (locallyConstant_hom_ext_of_dense_closure f.1 ψ (.mk' (fun z => ofAdd (∑ i, toAdd (t z) i * toAdd (ψ (x i)))) fun a b => by simp [add_mul, Finset.sum_add_distrib]) c
      (l.comp fun v => ofAdd (∑ i, toAdd v i * toAdd (ψ (x i)))) (Set.forall_mem_range.2 fun j => by simp [ht, Pi.single_apply, apply_ite ofAdd])) z)
  obtain ⟨i, hi⟩ : ∃ i, toAdd (t y) i ≠ 0 := by
    by_contra! z
    exact n (by simpa [z] using k χ lc y)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero I _ ⟨i⟩)
  let e := Fintype.equivFinOfCardEq hr
  obtain ⟨S, h⟩ := exists_cusp_system_of_rank_generators o f ((Equiv.swap 0 (e i)).trans e.symm) (Function.update x i y) ((finite_quotients_auxiliary_lemma_holds p G o _).1 fun ψ c z => by
    have a : ∀ j ≠ i, ψ (x j) = 1 := fun j m => z _ (Subgroup.subset_closure ⟨j, Function.update_of_ne m _ _⟩)
    have := k ψ c y
    rw [z y (Subgroup.subset_closure ⟨i, Function.update_self ..⟩), Finset.sum_eq_single i (fun j _ m => by simp [a j m]) (by simp), toAdd_one, eq_comm, mul_eq_zero_iff_left hi] at this
    exact locallyConstant_hom_ext_of_dense_closure f.1 _ _ c (IsLocallyConstant.const _) (Set.forall_mem_range.2 fun j => (eq_or_ne j i).elim (fun m => m ▸ this) (a j)))
  exact ⟨r, S, (h 0).trans (by simp)⟩
omit hp in
theorem exists_openSubgroup_extending_hom {H R : Type} [Group H] [Group R] (t : H →* G) (N : OpenNormalSubgroup G) (π : H →* R) (h : ∀ a, t a ∈ N → π a = 1) : ∃ (V : OpenSubgroup G) (μ : V →* R), IsLocallyConstant μ ∧
    (∀ y, y ∈ V ↔ ∃ a, (t a)⁻¹ * y ∈ N) ∧ ∀ a (y : V), (t a)⁻¹ * y ∈ N → μ y = π a := by
  let f := (QuotientGroup.mk' N.toSubgroup).comp t
  let μ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨π, fun a m => h a ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val m))⟩
  exact ⟨⟨f.range.comap (QuotientGroup.mk' _), isLocallyConstant_quotient_mk_openNormalSubgroup N _⟩, μ.comp (MonoidHom.subgroupComap _ _), IsLocallyConstant.comp (.desc ((QuotientGroup.mk' N.toSubgroup).subgroupComap f.range) Subtype.val ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous continuous_subtype_val) Subtype.val_injective) μ,
    fun y => exists_congr fun a => QuotientGroup.eq, fun a y m => (congrArg μ (Subtype.ext (QuotientGroup.eq.2 m).symm)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a)⟩
omit hp in
theorem freeFactorsInOpenSubgroups_of (sf : OpenSubgroupIsSurfaceGroup₂) : FreeFactorsInOpenSubgroups := by
  intro p hp g n X O p2 n0
  have pf := fun V : OpenSubgroup X.F => (finite_quotients_auxiliary_lemma_holds p X.F X.M.S.pro V.toSubgroup).2 V.isClosed
  have fr : ∀ V : OpenSubgroup X.F, ∃ (h k : ℕ) (x : (Fin h ⊕ Fin h) ⊕ Fin k → V), hlF p x := fun V => by
    obtain ⟨h, k, ⟨S⟩, e, -⟩ := sf p g n X V p2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mt e.1 n0)
    have : Pf V := (pf V).1
    exact ⟨h, k, exists_free_basis_of_Sf_succ S⟩
  refine ⟨fun y m y1 => ?_, fun T _ _ _ S t T' l i hl => ?_⟩
  · obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (O.isOpen.inter isOpen_compl_singleton) ⟨O.one_mem, y1.symm⟩
    obtain ⟨V, μ, a, b, c⟩ := exists_openSubgroup_extending_hom (zpowersHom _ y) N (zpowersHom _ (ofAdd (1 : ZMod p))) fun a o => by
      obtain ⟨k, e⟩ := IsPGroup.iff_orderOf.1 (isPGroup_quotient_of_Pp X.M.S.pro N) y
      refine orderOf_dvd_iff_zpow_eq_one.1 (.trans (Int.natCast_dvd_natCast.2 ?_) (orderOf_dvd_iff_zpow_eq_one.2 (show (y : X.F ⧸ N.toSubgroup) ^ toAdd a = 1 from (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).2 o)))
      change orderOf (ofAdd (1 : ZMod p)) ∣ _
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, e]
      refine dvd_pow_self p fun z => ?_
      rw [z, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at e
      exact (hN e).2 rfl
    have u : (zpowersHom _ y (ofAdd 1))⁻¹ * y ∈ N := by simp
    obtain ⟨h, k, x, f⟩ := fr V
    have : Pf V := (pf V).1
    obtain ⟨r, S, e⟩ := exists_surfaceGroup_marking_cusp_eq (pf V).2 f (y := ⟨y, (b y).2 ⟨_, u⟩⟩) μ a (by rw [c _ _ u]; simp)
    refine ⟨V, fun z o => ?_, r, S, congrArg Subtype.val e⟩
    obtain ⟨j, o⟩ := (b z).1 o
    simpa using mul_mem (zpow_mem m (toAdd j)) (show _ ∈ O from (hN o).1)
  obtain ⟨⟨k, j, q, e, cs⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p 0 3 T S T'.toSubgroup (by norm_num) (by norm_num) T'.isOpen
  obtain ⟨⟨h, S', -⟩, -⟩ := H k j q e cs
  obtain ⟨_, pT⟩ := (finite_quotients_auxiliary_lemma_holds p T S.pro T'.toSubgroup).2 T'.isClosed
  have : Finite {ψ : T'.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant ψ} := Finite.of_injective _ (locallyConstant_hom_generator_values_injective _ S'.dense)
  let π := MonoidHom.pi fun ψ : {ψ : T'.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant ψ} => ψ.1
  have lπ : IsLocallyConstant π := (IsLocallyConstant.iff_eventually_eq _).2 fun x => (Filter.eventually_all.2 fun ψ => ψ.2.eventually_eq x).mono fun _ => funext
  obtain ⟨U, u1, u2⟩ := (t.continuous.isClosedEmbedding i).isInducing.isOpen_iff.1 (T'.isOpen.isOpenMap_subtype_val _ (lπ {1}))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u1 (map_one t ▸ u2.ge ⟨_, map_one π, rfl⟩)
  have k1 : ∀ x, t x ∈ N → ∃ m : x ∈ T'.toSubgroup, π ⟨x, m⟩ = 1 := fun x o => by
    obtain ⟨y, a, rfl⟩ := u2.le (hN o)
    exact ⟨y.2, a⟩
  obtain ⟨V, μ, a, b, c⟩ := exists_openSubgroup_extending_hom (t.toMonoidHom.comp T'.toSubgroup.subtype) N π fun a o => (k1 _ o).2
  obtain ⟨_, _, x, f⟩ := fr V
  choose w hw using fun i => (b _).1 (x i).2
  obtain ⟨σ, hσ⟩ := f.2.2 _ pT w
  have e1 := locallyConstant_hom_ext_of_dense_closure f.1 (π.comp σ.toMonoidHom) μ (lπ.comp_continuous σ.continuous) a (Set.forall_mem_range.2 fun i => (congrArg π (hσ i)).trans (c _ _ (hw i)).symm)
  have u : ∀ y : T'.toSubgroup, ((t.toMonoidHom.comp T'.toSubgroup.subtype) y)⁻¹ * t y ∈ N := fun y => by simp
  let s : T'.toSubgroup →ₜ* T'.toSubgroup := σ.comp ⟨(t.toMonoidHom.comp T'.toSubgroup.subtype).codRestrict V fun y => (b _).2 ⟨y, u y⟩, (t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p _ _ _ S' s (MonoidHom.range_eq_top (f := s.toMonoidHom) |>.1 (by
    by_contra z
    obtain ⟨ψ, d1, d2, d3⟩ := exists_character_zmod_trivial_on_proper_closed surfaceGroupBasicProperties_holds pT _ (isCompact_range s.continuous).isClosed z
    exact d3 (MonoidHom.ext fun y => (congrFun ((DFunLike.congr_fun e1 _).trans (c y _ (u y))) ⟨ψ, d1⟩).symm.trans (d2 _ ⟨y, rfl⟩))))
  classical
  refine ⟨V, fun y => if m : y ∈ V then l (τ.symm (σ ⟨y, m⟩)) else 0, ⟨?_, fun y m => dif_neg m, fun y m z o => ?_⟩, funext fun y => ?_⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (V : Set X.F)]
    exact ContinuousOn.union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 ((hl.1.comp (continuous_subtype_val.comp (τ.symm.continuous.comp σ.continuous))).congr fun y => .symm (dif_pos y.2)))
      (continuousOn_const.congr fun y m => dif_neg m) V.isOpen V.isClosed.isOpen_compl
  · refine (dif_pos (mul_mem m o)).trans (.trans ?_ (congrArg₂ (· + ·) (dif_pos m) (dif_pos o)).symm)
    rw [← hl.2.2 _ (Subtype.prop _) _ (Subtype.prop _), ← Subgroup.coe_mul, ← map_mul, ← map_mul]
    rfl
  by_cases m : y ∈ T'.toSubgroup
  · exact (dif_pos ((b _).2 ⟨_, u ⟨y, m⟩⟩)).trans (congrArg (l ·.1) (τ.symm_apply_eq.2 (hτ ⟨y, m⟩).symm))
  refine (dif_neg fun o => m ?_).trans (hl.2.1 y m).symm
  obtain ⟨z, o⟩ := (b _).1 o
  simpa using mul_mem z.2 (k1 (z.1⁻¹ * y) (by simpa using o)).1
end ProPGrothendieck.IR.J2
