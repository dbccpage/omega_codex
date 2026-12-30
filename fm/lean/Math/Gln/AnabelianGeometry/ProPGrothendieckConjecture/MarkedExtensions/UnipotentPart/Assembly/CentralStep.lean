import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CharacterLifting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule
section
variable {p : ℕ} [hp : Fact p.Prime] {K G V : Type} [Field K] [IsAlgClosed K] [CharZero K] [Group G] [AddCommGroup V] [Module K V] [Module.Finite K V] (ρ : G →* End K V)
omit [IsAlgClosed K] [CharZero K] in
theorem Ir_and_scalar_commutant_of_span_eq_top (bu : BU) {A : Subgroup G} (h : span K (ρ '' A) = ⊤) : HasNoProperStableSubspace (fun a : A => ρ a) ∧ ∀ s, (∀ a ∈ A, Commute s (ρ a)) → ∃ c : K, s = c • 1 :=
  have := ((bu K A Unit (fun _ => V) fun _ => ρ.comp A.subtype).1 ()).1 (by rw [← h]; congr 1; exact (Set.image_eq_range _ _).symm)
  ⟨this.1, fun s e => this.2 s fun a => e a a.2⟩
omit [IsAlgClosed K] [CharZero K] in
theorem twisted_intertwiner_commute_pow_commutator (bu : BU) {A : Subgroup G} (h : span K (ρ '' A) = ⊤) (η : A → K) (e : ∀ a, η a ^ p = 1) (v : ∀ (x : G) (a : A), ∃ b : A, x * b = a * x ∧ η b = η a) {s : End K V} (s0 : s ≠ 0)
    (w : ∀ a : A, s * ρ a = η a • (ρ a * s)) : (∀ x, Commute s (ρ (x ^ p))) ∧ ∀ x y, Commute s (ρ (x * y * x⁻¹ * y⁻¹)) := by
  obtain ⟨i, j⟩ := Ir_and_scalar_commutant_of_span_eq_top ρ bu h
  have pw : ∀ (s t : End K V) (c : K), s * t = c • (t * s) → ∀ n : ℕ, s ^ n * t = c ^ n • (t * s ^ n) := fun s t c e n => by
    induction n with
    | zero => simp
    | succ n k => rw [pow_succ', mul_assoc, k, mul_smul_comm, ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, ← pow_succ']
  have u : IsUnit s := (LinearMap.isUnit_iff_ker_eq_bot s).2 ((i _ fun a y m => (LinearMap.congr_fun (w a) y).trans (by simp [show s y = 0 from m])).resolve_right
    fun o => s0 (LinearMap.ker_eq_top.1 o))
  obtain ⟨c, hc⟩ := j (s ^ p) fun a m => by simpa [e, Commute, SemiconjBy] using pw _ _ _ (w ⟨a, m⟩) p
  have iv : ∀ x, ρ x * ρ x⁻¹ = 1 := fun x => by rw [← map_mul, mul_inv_cancel, map_one]
  have l : ∀ x, ∃ l : K, l ^ p = 1 ∧ ρ x * s = l • (s * ρ x) := fun x => by
    obtain ⟨s, rfl⟩ := u
    obtain ⟨l, hl⟩ := j (s⁻¹.1 * (ρ x * s * ρ x⁻¹)) fun a m => by
      obtain ⟨b, b1, b2⟩ := v x ⟨a, m⟩
      have b3 : x⁻¹ * a = b * x⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, b1, mul_inv_cancel_right]
      refine s.isUnit.mul_left_cancel ?_
      rw [← mul_assoc s.1 (ρ a), w ⟨a, m⟩, mul_assoc, s.mul_inv_cancel_left, smul_mul_assoc, mul_assoc (ρ a), s.mul_inv_cancel_left, mul_assoc, ← map_mul, b3, map_mul, ← mul_assoc,
        mul_assoc (ρ x), w b, b2, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← map_mul, b1, map_mul]
      simp only [mul_assoc]
    have k : ρ x * s = l • (s * ρ x) := by
      have := congrArg (s.1 * · * ρ x) hl
      simpa [mul_assoc, ← map_mul] using this
    refine ⟨l, ?_, k⟩
    have t : ∀ n : ℕ, ρ x * s.1 ^ n = l ^ n • (s.1 ^ n * ρ x) := fun n => by
      induction n with
      | zero => simp
      | succ n o => rw [pow_succ, ← mul_assoc, o, smul_mul_assoc, mul_assoc, k, mul_smul_comm, smul_smul, ← pow_succ, mul_assoc]
    have := t p
    rw [show ρ x * s.1 ^ p = (1 : K) • (s.1 ^ p * ρ x) by rw [hc]; simp] at this
    have n : Nontrivial (End K V) := nontrivial_of_ne _ _ s0
    exact (smul_left_injective K ((s.isUnit.pow p).mul ((Group.isUnit x).map ρ)).ne_zero this).symm
  choose l l1 l2 using l
  refine ⟨fun x => by simpa [l1, Commute, SemiconjBy] using (pw _ _ _ (l2 x) p).symm, fun x y => ?_⟩
  have m : ∀ x y, ρ (x * y) * s = (l x * l y) • (s * ρ (x * y)) := fun x y => by
    rw [map_mul, mul_assoc, l2, mul_smul_comm, ← mul_assoc, l2, smul_mul_assoc, smul_smul, mul_comm (l y), mul_assoc]
  have n : l x * l y ≠ 0 := fun o => by simpa [mul_pow, l1, hp.out.ne_zero] using congrArg (· ^ p) o
  refine ((Group.isUnit (y * x)).map ρ).mul_right_cancel (smul_right_injective _ n ?_)
  simp only
  rw [mul_assoc, ← map_mul, show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, ← m, mul_assoc, ← mul_smul_comm, mul_comm (l x), ← m, ← mul_assoc, ← map_mul]
  congr 2; group
theorem span_image_eq_top_central_step (bu : BU) {A : Subgroup G} (h : span K (ρ '' A) = ⊤) {Z : Type} [CommGroup Z] [Finite Z] (f : A →* Z) (fs : Function.Surjective f) (e : ∀ z : Z, z ^ p = 1)
    (v : ∀ (x : G) (a : A), ∃ b : A, x * b = a * x ∧ f b = f a) (M : Subgroup G) (m : ∀ x, x ∈ M ↔ ∃ a : A, a = x ∧ f a = 1)
    (k : ∀ H ≥ M, (∀ x, x ^ p ∈ H) → (∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H) → span K (ρ '' H) = ⊤) : span K (ρ '' M) = ⊤ := by
  classical
  have : NeZero (Monoid.exponent Z : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite (Z →* Kˣ)
  let r (χ : Z →* Kˣ) : A →* End K V := ⟨⟨fun a => (χ (f a) : K) • ρ a, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩
  have r0 : ∀ χ a, r χ a = (χ (f a) : K) • ρ a := fun _ _ => rfl
  have t := (bu K A (Z →* Kˣ) (fun _ => V) r).2 (fun χ => eq_top_iff.2 (h.ge.trans (span_le.2 ?_))) fun χ χ' n s w => ?_
  · refine eq_top_iff.2 fun g _ => ?_
    have := span_induction (p := fun F _ => ∑ χ, F χ ∈ span K (ρ '' M)) ?_ (by simp) (fun _ _ _ _ a b => by simpa [Finset.sum_add_distrib] using add_mem a b)
      (fun c _ _ a => by simpa [← Finset.smul_sum] using smul_mem _ c a) (t.ge (mem_top (x := fun _ => g)))
    · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul K] at this
      exact (smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 this
    rintro _ ⟨a, rfl⟩
    simp only [r0, ← Finset.sum_smul]
    by_cases o : f a = 1
    · exact smul_mem _ _ (subset_span ⟨a, (m _).2 ⟨a, rfl, o⟩, rfl⟩)
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Z K o
    rw [show ∑ χ : Z →* Kˣ, (χ (f a) : K) = 0 from sum_hom_units_eq_zero ((Units.coeHom K).comp (MonoidHom.eval (f a))) fun q => hφ (Units.ext (DFunLike.congr_fun q φ)), zero_smul]
    exact zero_mem _
  · rintro _ ⟨a, o, rfl⟩
    exact (smul_mem_iff _ (χ (f ⟨a, o⟩)).ne_zero).1 (subset_span ⟨⟨a, o⟩, rfl⟩)
  by_contra s0
  have w : ∀ a : A, s * ρ a = (((χ⁻¹ * χ') (f a) : Kˣ) : K) • (ρ a * s) := fun a => smul_right_injective _ (χ (f a)).ne_zero (by
    have : s * r χ a = r χ' a * s := w a
    simpa [r0, smul_smul] using this)
  obtain ⟨c1, c2⟩ := twisted_intertwiner_commute_pow_commutator (p := p) ρ bu h _ (fun a => by rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one])
    (fun x a => (v x a).imp fun b o => ⟨o.1, by rw [o.2]⟩) s0 w
  let H : Subgroup G := ⟨⟨⟨{x | Commute s (ρ x)}, fun {x y} a b => show Commute s (ρ (x * y)) from map_mul ρ x y ▸ Commute.mul_right a b⟩, show Commute s (ρ 1) from map_one ρ ▸ Commute.one_right s⟩, fun {x} a =>
    Commute.units_inv_right (u := ρ.toHomUnits x) a⟩
  obtain ⟨c, rfl⟩ := (Ir_and_scalar_commutant_of_span_eq_top ρ bu (k H (fun x o => by
    obtain ⟨a, rfl, u⟩ := (m x).1 o
    exact (w a).trans (by rw [u, map_one, Units.val_one, one_smul])) c1 c2)).2 s fun _ => id
  · refine n (MonoidHom.ext fun z => ?_)
    obtain ⟨a, rfl⟩ := fs z
    have := w a
    have n : Nontrivial (End K V) := nontrivial_of_ne _ _ s0
    rw [show (c • 1 : End K V) * ρ a = (1 : K) • (ρ a * c • 1) by simp] at this
    exact inv_mul_eq_one.1 (Units.ext (smul_left_injective K (fun o => s0 (((Group.isUnit a.1).map ρ).mul_right_eq_zero.1 o)) this).symm)
open scoped IsMulCommutative in
theorem span_image_eq_top_of_frattini (bu : BU) (n : ℕ) : ∀ (M : Subgroup G) [M.Normal] [M.FiniteIndex], M.index = n → (∀ x, ∃ k, x ^ p ^ k ∈ M) →
    (∀ H ≥ M, (∀ x, x ^ p ∈ H) → (∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H) → span K (ρ '' H) = ⊤) → span K (ρ '' M) = ⊤ := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rintro M _ _ rfl pg k
  obtain rfl | o := eq_or_ne M ⊤
  · exact k ⊤ le_rfl (fun _ => trivial) fun _ _ => trivial
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 o
  have q : IsPGroup p (G ⧸ M) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact (pg x).imp fun k e => (QuotientGroup.eq_one_iff _).2 e
  have := q.center_nontrivial
  obtain ⟨⟨z, zc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p (((q.to_subgroup (Subgroup.center _)).card_eq_or_dvd).resolve_left Finite.one_lt_card.ne')
  rw [Subgroup.orderOf_mk] at hz
  have c : ∀ y ∈ Subgroup.zpowers z, ∀ x, x * y * x⁻¹ = y := fun y m x => by
    rw [Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 zc) m), mul_inv_cancel_right]
  have : (Subgroup.zpowers z).Normal := ⟨fun y m x => (c y m x).symm ▸ m⟩
  let A := (Subgroup.zpowers z).comap (QuotientGroup.mk' M)
  have le : M ≤ A := fun x m => show (x : G ⧸ M) ∈ Subgroup.zpowers z from ((QuotientGroup.eq_one_iff x).2 m).symm ▸ one_mem _
  have := Subgroup.finiteIndex_of_le le
  have lt : M < A := le.lt_of_ne fun e => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    rw [(QuotientGroup.eq_one_iff x).2 (e.ge (Subgroup.mem_zpowers _)), orderOf_one] at hz
    exact hp.out.ne_one hz.symm
  refine span_image_eq_top_central_step (p := p) ρ bu (ih _ (Subgroup.index_strictAnti lt) A rfl (fun x => (pg x).imp fun _ => @le _) fun H h => k H (le.trans h)) (Z := Subgroup.zpowers z) ((QuotientGroup.mk' M).subgroupComap _)
    (MonoidHom.subgroupComap_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective M)) (fun y => by rw [← hz, ← Nat.card_zpowers, pow_card_eq_one'])
    (fun x a => ⟨⟨x⁻¹ * a * x⁻¹⁻¹, Subgroup.Normal.conj_mem inferInstance _ a.2 _⟩, by simp [mul_assoc], Subtype.ext (c _ a.2 (x⁻¹ : G))⟩) M
    (fun x => ⟨fun m => ⟨⟨x, le m⟩, rfl, Subtype.ext ((QuotientGroup.eq_one_iff x).2 m)⟩, fun ⟨a, u, v⟩ => u ▸ (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val v)⟩) k
end
theorem hall_eventually_mk_pow_prime_pow_apply_eq {p : ℕ} [Fact p.Prime] {g : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g 0 F) (σ : MulAut F) (c : Continuous σ) (c' : Continuous σ.symm)
    (h : ∀ (l : F →ₜ* Multiplicative ℤ_[p]) q, l (σ q) = l q) (V : OpenNormalSubgroup F) (q : F) :
    ∀ᶠ k in atTop, QuotientGroup.mk' V.toSubgroup ((σ ^ p ^ k) q) = QuotientGroup.mk' V.toSubgroup q := by
  have := finite_quotient_openNormalSubgroup V
  have : Finite {t : F →* F ⧸ V.toSubgroup // IsLocallyConstant t} := Finite.of_injective _ (locallyConstant_hom_generator_values_injective _ S.dense)
  let U : OpenNormalSubgroup F := ⟨⟨⨅ t : {t : F →* F ⧸ V.toSubgroup // IsLocallyConstant t}, t.1.ker, by
    convert isOpen_iInter_of_finite fun t : {t : F →* F ⧸ V.toSubgroup // IsLocallyConstant t} => t.2.isOpen_fiber 1 using 1; exact Subgroup.coe_iInf⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩
  have us : ∀ σ : MulAut F, Continuous σ → ∀ q ∈ U.toSubgroup, σ q ∈ U.toSubgroup := fun σ c q h => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 h ⟨t.1.comp σ.toMonoidHom, t.2.comp_continuous c⟩
  have := finite_quotient_openNormalSubgroup U
  have := U.isNormal'
  have m : U.toSubgroup.map σ.toMonoidHom = U.toSubgroup := le_antisymm (by rintro _ ⟨q, a, rfl⟩; exact us σ c q a) fun q a => ⟨_, us σ.symm c' q a, σ.apply_symm_apply q⟩
  let α : MulAut (F ⧸ U.toSubgroup) := QuotientGroup.congr _ _ σ m
  obtain ⟨a, ha⟩ := hall_exists_pow_prime_pow_eq_one_of_isPGroup (isPGroup_quotient_of_Pp S.pro U) α fun t q => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e, he⟩ := exists_padic_lift_character_zmod surfaceGroupBasicProperties_holds S (t.comp (QuotientGroup.mk' _)) ((isLocallyConstant_quotient_mk_openNormalSubgroup U).comp t)
    exact (he (σ q)).symm.trans (by rw [h, he]; rfl)
  have pw : ∀ (m : ℕ) (q : F), (α ^ m) q = ((σ ^ m) q :) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun q => by rw [pow_succ, pow_succ]; exact ih _
  refine (eventually_ge_atTop a).mono fun k e => ?_
  have := pw (p ^ k) q
  rw [← Nat.add_sub_cancel' e, pow_add, pow_mul, ha, one_pow, ← pow_add, Nat.add_sub_cancel' e] at this
  exact (QuotientGroup.eq.2 ((QuotientGroup.eq_one_iff _).1 (Subgroup.mem_iInf.1 (QuotientGroup.eq.1 this) ⟨_, isLocallyConstant_quotient_mk_openNormalSubgroup V⟩))).symm
theorem commutatorSpansCohomology_of (_ : SurfaceGroupAffineActions) (fe : UniversalCharacterExists) (bu : BU) (hs : HS) : CommutatorSpansCohomology := by
  intro p _ E _ _ _ W hp ax L N ψ no fx ⟨n, ch⟩ sa U
  have ct := (fe p E W hp ax L).1
  have fl : ∀ u ∈ N, ∀ (l : L.O →ₜ* Multiplicative ℤ_[p]) q, l (L.κ u q) = l q := fun u m l q => toAdd.injective (Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
    (congrFun (fx u m (fun x => algebraMap ℚ_[p] _ (l x).toAdd.1) ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp l.continuous), fun x y => by simp⟩) q)))
  have cl : ∀ x y, (∀ i, (p : ℤ_[p]) ^ n ∣ (L.l y).toAdd i - (L.l x).toAdd i) → ψ y = ψ x := fun x y h => by
    rw [← mul_inv_cancel_left x y, map_mul, ch (x⁻¹ * y) (by simpa [neg_add_eq_sub] using h), mul_one]
  have lc : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => by
    have : Continuous fun y => ‖(L.l y).toAdd i - (L.l x).toAdd i‖ := (((continuous_apply i).comp L.l.continuous).sub continuous_const).norm
    refine (this.continuousAt.eventually_lt (g := fun _ => (p : ℝ) ^ (-n : ℤ)) continuousAt_const (by simpa using pow_pos (Nat.cast_pos (α := ℝ).2 (Fact.out : p.Prime).pos) n)).mono fun y e => ?_
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 e.le)).mono (cl x)
  obtain ⟨⟨T, V, _, _, ρ, π, h⟩, -, k⟩ := hs p E W hp ax L ψ lc
  replace k := (k T V ρ π h).2.2.2
  obtain ⟨h1, ⟨-, _, -⟩, h3, h4⟩ := h
  have le : N ≤ T := fun u m => (h1 u).2 (funext fun q => cl _ _ fun i => by
    rw [show (L.l (L.κ u q)).toAdd i = (L.l q).toAdd i from fl u m ⟨(Pi.evalAddMonoidHom _ i).toMultiplicative.comp L.l.toMonoidHom, (continuous_apply i).comp L.l.continuous⟩ q, sub_self]
    exact dvd_zero _)
  let r := ρ.comp (Subgroup.inclusion le)
  have : CompactSpace N := isCompact_iff_compactSpace.1 no.2.1.isCompact
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  let M := O.toSubgroup.subgroupOf N ⊔ r.ker
  have op : ∀ H ≥ M, IsOpen (H : Set N) := fun H e => Subgroup.isOpen_mono (le_sup_left.trans e) (O.isOpen.preimage continuous_subtype_val)
  have := M.quotient_finite_of_isOpen (op M le_rfl)
  have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine (k _ (inf_le_left.trans le)).2 (eq_top_iff.2 ((span_image_eq_top_of_frattini (p := p) r bu _ M rfl (fun x => ?_) fun H e u v => ?_).ge.trans (span_mono ?_)))
  · obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun k => x ^ p ^ k) atTop)
    have a : L.κ y = 1 := MulEquiv.ext fun q => eq_of_forall_openNormal_quotient_eq fun V => IsClosed.mem_of_mapClusterPt (s := {e : N | QuotientGroup.mk' V.toSubgroup (L.κ e q) = QuotientGroup.mk' V.toSubgroup q})
      (((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous (ct.comp (continuous_subtype_val.prodMk continuous_const))).isClosed_fiber _) hy
      ((hall_eventually_mk_pow_prime_pow_apply_eq L.S (L.κ x) (ct.comp (.prodMk_right _)) ((ct.comp (.prodMk_right x.1⁻¹)).congr fun q => by simp) (fl x x.2) V q).mono fun k e => by simpa using e)
    have b : y⁻¹ ∈ r.ker := LinearMap.ext fun v => by
      obtain ⟨z, c, rfl⟩ := h3 v
      exact ((h4 z c).2 ⟨y, le y.2⟩).trans (by rw [a]; rfl)
    exact (MapClusterPt.frequently hy ((op M le_rfl).mem_nhds (Subgroup.mem_sup_right (inv_mem_iff.1 b)))).exists
  · have t : (⁅N, N⁆ ⊔ Subgroup.closure ((· ^ p) '' N)).topologicalClosure ≤ H.map N.subtype := Subgroup.topologicalClosure_minimal _
      (sup_le (Subgroup.commutator_le.2 fun x a y b => ⟨_, v ⟨x, a⟩ ⟨y, b⟩, rfl⟩) ((Subgroup.closure_le _).2 (by rintro _ ⟨x, a, rfl⟩; exact ⟨_, u ⟨x, a⟩, rfl⟩)))
      (no.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ (H.isClosed_of_isOpen (op H e)))
    refine eq_top_iff.2 (((k _ (t.trans ((Subgroup.map_subtype_le _).trans le))).1 sa).ge.trans (span_mono ?_))
    rintro _ ⟨x, a, rfl⟩
    obtain ⟨y, b, c⟩ := t a
    exact ⟨y, b, congrArg ρ (Subtype.ext c)⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨y, b, z, c, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 a
    exact ⟨Subgroup.inclusion le y, ⟨y.2, hO b⟩, by rw [map_mul, c, mul_one]; rfl⟩
end ProPGrothendieck.MarkedExtensions₂.B
