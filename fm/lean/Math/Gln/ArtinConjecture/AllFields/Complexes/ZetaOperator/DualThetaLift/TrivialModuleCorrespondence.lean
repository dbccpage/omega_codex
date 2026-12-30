import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable {y : Mat K n n} {z : AdelicLatticeSpace p n S × Mat K n n} {la : (Af K)ˣ → R}

section
variable {T A : Type} [TopologicalSpace T] {O : Set T} {f g : T → R}

theorem schwartzOn_le_bddOn : schwartzOn R O ≤ bddOn R O := fun _ (h : IsSch O _) =>
  have t := h.isTest (s := {0}ᶜ) (by simp)
  ⟨_, t.sub, t.compact, by simp⟩

theorem bdd_mono (h : f ∈ bddOn R O) (k : ∀ z, f z = 0 → g z = 0) : g ∈ bddOn R O := h.imp fun _ a => ⟨a.1, a.2.1, fun z n => k z (a.2.2 z n)⟩

theorem isSch_of_mem_bddOn_of_eventually_eq [T2Space T] (h : f ∈ bddOn R O) (k : ∀ z ∈ O, ∀ᶠ x in 𝓝 z, f x = f z) : IsSch O f := by
  obtain ⟨C, l, c, e⟩ := h
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_, .intro c e, fun z n => l (not_imp_comm.1 (e z) n)⟩
  by_cases m : z ∈ C
  · exact k z (l m)
  · filter_upwards [c.isClosed.compl_mem_nhds m] with x n using by rw [e z m, e x n]

theorem bdd_finite (h : f ∈ bddOn R O) {ℓ : T → A} (k : ∀ z ∈ O, ∀ᶠ x in 𝓝 z, ℓ x = ℓ z) : (ℓ '' Function.support f).Finite := by
  obtain ⟨C, l, c, e⟩ := h
  obtain ⟨t, -, h⟩ := c.elim_nhds_subcover (fun z => {x | ℓ x = ℓ z}) fun z m => k z (l m)
  refine (t.finite_toSet.image ℓ).subset ?_
  rintro _ ⟨z, n, rfl⟩
  obtain ⟨x, m, e⟩ := Set.mem_iUnion₂.1 (h (not_imp_comm.1 (e z) n))
  exact ⟨x, m, e.symm⟩

theorem eventually_map {J : Type} {ℓ : J → T → A} {z} (h : ∀ j, ∀ᶠ x in 𝓝 z, ℓ j x = ℓ j z) (s : List J) : ∀ᶠ x in 𝓝 z, s.map (ℓ · x) = s.map (ℓ · z) :=
  (s.finite_toSet.eventually_all.2 fun j _ => h j).mono fun _ => List.map_congr_left
end

section
variable {a b c : ℕ}

variable (S) in
def IntOff (y : Mat K a b) : Prop := ∀ i j, idem Sᶜ * y i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K

theorem stdTest_off (y : Mat K a b) : (stdTest (idem Sᶜ • y) : R) = if IntOff S y then 1 else 0 := if_congr Iff.rfl rfl rfl

theorem IntOff.mul {x : Mat K b c} {y : Mat K a b} (h : IntOff S x) (k : IntOff S y) : IntOff S (x * y) := fun i j => by
  rw [mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [← idem_sq, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)

theorem IntOff.add_iff {x y : Mat K a b} (h : IntOff S x) : IntOff S (x + y) ↔ IntOff S y :=
  forall₂_congr fun i j => by rw [Matrix.add_apply, mul_add, add_mem_cancel_left (h i j)]

theorem intOff_lat {u : GA K a} (h : u ∈ lat p a S) : IntOff S u.val := fun i j => by
  have e : idem Sᶜ ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by rw [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp
  simpa [val_part, mul_add, ← mul_assoc] using mul_mem e (entry_mem_integers_of_mem_cong (Lat.mem.1 h) i j)

theorem intOff_left {u : GA K b} (h : u ∈ lat p b S) {y : Mat K a b} : IntOff S (u.val * y) ↔ IntOff S y :=
  ⟨fun k => by simpa [← Matrix.mul_assoc, -coe_units_inv] using (intOff_lat (inv_mem h)).mul k, (intOff_lat h).mul⟩

theorem intOff_right {u : GA K a} (h : u ∈ lat p a S) {y : Mat K a b} : IntOff S (y * u.val) ↔ IntOff S y :=
  ⟨fun k => by simpa [Matrix.mul_assoc, -coe_units_inv] using k.mul (intOff_lat (inv_mem h)), (·.mul (intOff_lat h))⟩

theorem intOff_eventually {T : Type} [TopologicalSpace T] {f : T → Mat K a b} (h : Continuous f) (z) : ∀ᶠ x in 𝓝 z, IntOff S (f x) ↔ IntOff S (f z) := by
  have c : IsClopen {x | IntOff S (f x)} := by
    simp only [IntOff, Set.setOf_forall]
    exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
      IsClopen.preimage (s := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K))) ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.isClosed, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂⟩ (continuous_const.mul (h.matrix_elem i j))
  by_cases m : IntOff S (f z)
  exacts [(c.isOpen.eventually_mem m).mono fun _ k => iff_of_true k m, (c.compl.isOpen.eventually_mem m).mono fun _ k => iff_of_false k m]

theorem on_iff {T : Set (Pl K)} {x y : Mat K a b} : idem T • x = idem T • y ↔ ∀ v ∈ T, x.map (ev v) = y.map (ev v) :=
  ⟨fun e v m => by simpa [map_idem_smul, m] using congrArg (·.map (ev v)) e, fun e => mat_ext fun v => by by_cases m : v ∈ T <;> simp [map_idem_smul, m, e]⟩
end

theorem latAct_apply (γ) (A : Set (GA K n)) : X.latAct γ A = X.emb γ • A := rfl

variable (p) in
def IsCoset (A : Set (GA K n)) : Prop := ∃ x : GA K n, A = x • (cong p K n : Set (GA K n))

theorem IsCoset.smul {A : Set (GA K n)} (h : IsCoset p A) (g : GA K n) : IsCoset p (g • A) := h.elim fun x e => ⟨g * x, by rw [e, mul_smul]⟩

theorem IsCoset.good {A : Set (GA K n)} (h : IsCoset p A) : A ∈ X.good := h.elim fun x e => e ▸ X.coset_good isOpen_cong le_rfl x

variable (X) in
theorem fin_tuples {C : Set (List (Set (GA K n)))} (fin : C.Finite) (h : ∀ L ∈ C, ∀ A ∈ L, IsCoset p A) :
    ∃ T : Finset _, ∀ L ∈ C, ∀ x : GA K n, ∃ γ, L.map (fun A => X.latAct γ (x • A)) ∈ T := by
  have e : ∀ᶠ u : GA K n in 𝓝 1, ∀ L ∈ C, ∀ A ∈ L, u • A = A := fin.eventually_all.2 fun L l => L.finite_toSet.eventually_all.2 fun A m => by
    obtain ⟨x, rfl⟩ := h L l A m
    filter_upwards [((isOpen_cong (p := p)).preimage (f := fun u => x⁻¹ * (u * x)) (continuous_const.mul (continuous_id.mul continuous_const))).mem_nhds (x := 1) (by simp)] with u m
    rw [smul_smul, eq_comm, leftCoset_eq_iff]; exact m
  obtain ⟨T, t⟩ := X.finite_classes (U := ⨅ L ∈ C, ⨅ A ∈ L, MulAction.stabilizer (GA K n) A) (Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset e fun _ m => by simpa using m))
  refine ⟨T.image₂ (fun x => List.map (x • ·)) fin.toFinset, fun L l x => ?_⟩
  obtain ⟨γ, u, m, k⟩ := t x
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at m
  exact ⟨γ, Finset.mem_image₂.2 ⟨_, k, L, by simpa, List.map_congr_left fun A a => by rw [mul_smul, m L l A a, mul_smul]; rfl⟩⟩

theorem mul_mem_invOn (g g' : GA K n) : g.val * y * g'.val ∈ invOn n S ↔ y ∈ invOn n S := invOn_mul g g'

theorem mem_invOn_and_onS_eq_part {g : GA K n} (h : idem S • y = idem S • g.val) : y ∈ invOn n S ∧ onS S y = part S g := by
  refine ⟨fun v m => ?_, by simp [onS, h, ← val_part]⟩
  have := (g.det.isUnit.map (ev v)).ne_zero
  rwa [GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply, ← on_iff.1 h v m, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this

theorem zl_mk_eq_zlat (j) (a : GA K n) : zl X S j (a, y) = X.zetaLattice S (cong p K n) j (a, y) := by
  have k (a b : GA K n) (e : (b : AdelicLatticeSpace p n S) = a) : X.zetaLattice S (cong p K n) j (a, y) ⊆ X.zetaLattice S (cong p K n) j (b, y) := fun x ⟨u, m, h, k⟩ =>
    ⟨part Sᶜ (b⁻¹ * a) * u, mul_mem (Lat.mem.1 (QuotientGroup.eq.1 e)) m, h.trans (part_eq_iff.1 (by simp [part_part])), by simp [k, part_part, mul_assoc]⟩
  exact (k _ _ (by simp)).antisymm (k _ _ (by simp))

theorem zl_smul_eq_latAct (g : GeneralLinearOver K n × GeneralLinearOver K n) (j) : zl X S (g.2 • j) (X.emb g.1 • z.1, X.mvMat g z.2) = X.latAct g.1 (zl X S j z) := by
  obtain ⟨M, y⟩ := z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective M
  ext x
  rw [latAct_apply, Set.mem_smul_set_iff_inv_smul_mem, MulAction.Quotient.smul_mk, zl_mk_eq_zlat, zl_mk_eq_zlat]
  refine exists_congr fun u => and_congr_right' (and_congr (.trans ?_ (X.emb g.2).mul_right_inj) (by simp [inv_mul_eq_iff_eq_mul, mul_assoc]))
  simp [show (g.2 • j).g = g.2 * j.g from rfl, Side.mvMat, mul_assoc, -coe_units_inv]

theorem classFn_mul_cls_of_mem_lat (hl : IsClassFn S la) {u} (h : u ∈ lat p n S) (x) : la (x * X.cls (part Sᶜ u)) = la x := by
  simpa [cls_part, part_part] using hl.unram x _ (isSUnit_cls X S (Lat.mem.1 h))

theorem isClassFn_one : IsClassFn S (1 : (Af K)ˣ → R) := ⟨.one, by simp, by simp⟩

theorem zsec_mk_eq_ite (hl : IsClassFn S la) (a a₁ : GA K n) : zetaCorrespondence₃ X S a la (a₁, y) =
    if y ∈ invOn n S ∧ IntOff S (a⁻¹.val * y * a₁.val) then la (X.cls (part Sᶜ (a₁ / a)) / X.cls (onS S y)) else 0 := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) a₁
  simp only [zetaCorrespondence₃, e, stdTest_off, Units.val_mul, ← mul_assoc, intOff_right u.2, map_div, map_mul, mul_div_right_comm, classFn_mul_cls_of_mem_lat hl u.2, ite_and, mul_ite, mul_one, mul_zero]

theorem mem_invOn_of_zsec_ne_zero {a} (h : zetaCorrespondence₃ X S a la z ≠ 0) : z.2 ∈ invOn n S ∧ IntOff S (a⁻¹.val * z.2 * z.1.out.val) := by
  rw [zetaCorrespondence₃, ite_ne_right_iff, stdTest_off] at h
  exact ⟨h.1, (ite_ne_right_iff.1 (right_ne_zero_of_mul h.2)).1⟩

theorem latticeMatrixPermAction_eq_mvMat (γ) : latticeMatrixPermAction n X S γ z = (X.emb γ • z.1, X.mvMat (γ, 1) z.2) := by simp [latticeMatrixPermAction_apply, Side.mvMat]

theorem zrep_eq_flat_rho (γ h) : zetaRepresentation n R X S γ h = ((flat n R X).sys X S).ρ (γ, 1) h := by
  ext z; rw [zetaRepresentation_apply, latticeMatrixPermAction_eq_mvMat]; simp [Dat.sys, Dat.mvPt]

variable (S) in
def orig (z : AdelicLatticeSpace p n S × Mat K n n) : GA K n := mix S ((onS S z.2)⁻¹, z.1.out)

variable (lev : IsLev p S)
include lev

theorem open_invOn : IsOpen (invOn n S) := by
  simp only [invOn, Set.setOf_forall]
  exact lev.finite.isOpen_biInter fun v _ => isOpen_ne_fun ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det) continuous_const

theorem val_onS (h : y ∈ invOn n S) : (onS S y).val = idem S • y + idem Sᶜ • 1 := by
  have e (v) : ev v (idem S • y + idem Sᶜ • 1).det = if v ∈ S then ev v y.det else 1 := by
    by_cases m : v ∈ S <;> simp [RingHom.map_det, Matrix.map_add, map_idem_smul, m]
  have : IsUnit (idem S • y + idem Sᶜ • 1) := by
    refine (isUnit_iff_isUnit_det _).2 (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.2 ⟨fun v => (e v).trans_ne ?_, lev.finite.eventually_cofinite_notMem.mono fun v m => ?_⟩)
    · split_ifs with m; exacts [h v m, one_ne_zero]
    · exact (congrArg Valued.v (e v)).trans (by simp [m])
  simp [onS, this]

theorem map_ev_eq_evG_onS (h : y ∈ invOn n S) {v} (m : v ∈ S) : y.map (ev v) = (evG v (onS S y)).val := by
  simp [val_evalGL, val_onS lev h, Matrix.map_add, map_idem_smul, m]

theorem evG_onS_of_notMem (h : y ∈ invOn n S) {v} (m : v ∉ S) : evG v (onS S y) = 1 := Units.ext (by simp [val_evalGL, val_onS lev h, Matrix.map_add, map_idem_smul, m])

theorem onS_mul (h : y ∈ invOn n S) (g g' : GA K n) : onS S (g.val * y * g'.val) = part S g * onS S y * part S g' :=
  (mem_invOn_and_onS_eq_part (g := g * onS S y * g') (on_iff.2 fun v m => by simp [map_ev_eq_evG_onS lev h m, val_evalGL])).2.trans
    (ga_ext fun v => by by_cases m : v ∈ S <;> simp [m, evG_onS_of_notMem lev h])

theorem continuousAt_onS (h : y ∈ invOn n S) : ContinuousAt (onS S) y := by
  have o := (open_invOn (n := n) lev).eventually_mem h
  have a : ContinuousAt (fun x => (onS S x).val) y :=
    ContinuousAt.congr (f := fun x : Mat K n n => idem S • x + idem Sᶜ • 1) (by fun_prop) (o.mono fun x m => (val_onS lev m).symm)
  have b : ContinuousOn (fun x : Mat K n n => (onS S x).det⁻¹.val) (invOn n S) := by
    have e (x : invOn n S) (v) : ev v (onS S x.1).det⁻¹.val = if v ∈ S then (ev v x.1.det)⁻¹ else 1 := by
      rw [map_units_inv, GeneralLinearGroup.val_det_apply, val_onS lev x.2]
      by_cases m : v ∈ S <;> simp [RingHom.map_det, Matrix.map_add, map_idem_smul, m]
    let f (x : invOn n S) : RestrictedProduct (fun v : Pl K => v.adicCompletion K) (fun v => v.adicCompletionIntegers K) (.principal Sᶜ) :=
      ⟨fun v => ev v (onS S x.1).det⁻¹.val, fun v (m : v ∉ S) => by simp only [Set.mem_setOf_eq, e, if_neg m]; exact one_mem _⟩
    have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun v => Continuous.congr (by
      split_ifs with m
      exacts [((ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_subtype_val.matrix_det).inv₀ fun x => x.2 v m, continuous_const]) fun x => (e x v).symm)
    exact continuousOn_iff_continuous_restrict.2 ((RestrictedProduct.continuous_inclusion (Filter.le_principal_iff.2 lev.finite.compl_mem_cofinite)).comp c)
  refine Units.isInducing_embedProduct.continuousAt_iff.2 (a.prodMk (MulOpposite.continuous_op.continuousAt.comp (f := fun x => (onS S x)⁻¹.val) ?_))
  refine ((b.continuousAt o).smul (continuous_id.matrix_adjugate.continuousAt.comp a)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [coe_units_inv, inv_def, ← GeneralLinearGroup.val_det_apply, Ring.inverse_unit]; rfl

theorem zl_eq_mix_smul_cong (h : y ∈ invOn n S) (j) (a : GA K n) : zl X S j (a, y) = mix S ((onS S y)⁻¹ * X.emb j.g, a) • (cong p K n : Set (GA K n)) := by
  rw [zl_mk_eq_zlat]
  refine Set.ext fun x => exists_congr fun u => and_congr_right' ?_
  rw [part_eq_iff, on_iff, on_iff, ← forall_and]
  refine .trans (forall_congr' fun v => ?_) ⟨fun e => (ga_ext e).symm, fun e v => congrArg _ e.symm⟩
  simp only [Matrix.map_mul, ← val_evalGL]
  by_cases m : v ∈ S
  · rw [map_ev_eq_evG_onS lev h m, ← Units.val_mul, Units.val_inj]; simp [m, mul_assoc, eq_inv_mul_iff_mul_eq]
  · rw [Units.val_inj]; simp [m]

theorem zl_eq_orig_smul (h : z.2 ∈ invOn n S) (j) : zl X S j z = orig S z • part S (X.emb j.g) • (cong p K n : Set (GA K n)) := by
  have := zl_eq_mix_smul_cong (X := X) lev h j z.1.out
  rw [QuotientGroup.out_eq'] at this
  rw [this, smul_smul]
  exact congrArg (· • _) (ga_ext fun v => by by_cases m : v ∈ S <;> simp [orig, m])

theorem orig_eventually (h : z.2 ∈ invOn n S) {A} (c : IsCoset p A) : ∀ᶠ x in 𝓝 z, orig S x • A = orig S z • (A : Set (GA K n)) := by
  obtain ⟨g, rfl⟩ := c
  have c : ContinuousAt (orig S) z := (continuous_mix S).continuousAt.comp
    (((continuousAt_onS lev h).comp continuousAt_snd).inv.prodMk ((continuous_of_discreteTopology (f := fun M : AdelicLatticeSpace p n S => M.out)).comp continuous_fst).continuousAt)
  have k : ContinuousAt (fun x => (orig S x * g)⁻¹ * (orig S z * g)) z := by fun_prop
  filter_upwards [k.eventually_mem ((isOpen_cong (p := p)).mem_nhds (by rw [inv_mul_cancel]; exact one_mem _))] with x m
  rwa [smul_smul, smul_smul, leftCoset_eq_iff]

theorem eventually_zl_eq (h : z.2 ∈ invOn n S) (j) : ∀ᶠ x in 𝓝 z, zl X S j x = zl X S j z := by
  filter_upwards [orig_eventually lev h ⟨part S (X.emb j.g), rfl⟩, ((open_invOn lev).preimage continuous_snd).mem_nhds h] with x e m
  rwa [zl_eq_orig_smul lev m, zl_eq_orig_smul lev h]

theorem isCoset_zl (h : z.2 ∈ invOn n S) (j) : IsCoset p (zl X S j z) := zl_eq_orig_smul lev h j ▸ IsCoset.smul ⟨_, rfl⟩ _

theorem exists_finset_latAct_zl_mem (s : List (SubspaceFlagVertex K n)) : ∃ T : Finset _, ∀ z : AdelicLatticeSpace p n S × Mat K n n, z.2 ∈ invOn n S → ∃ γ, s.map (fun j => X.latAct γ (zl X S j z)) ∈ T :=
  (fin_tuples X (Set.finite_singleton (s.map fun j => part S (X.emb j.g) • (cong p K n : Set (GA K n))))
    (by rintro _ rfl; exact List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)).imp fun T t z h => by
      simpa only [zl_eq_orig_smul lev h, List.map_map, Function.comp_def] using t _ rfl (orig S z)

theorem zsec_smul_eq_of_fixes (hl : IsClassFn S la) {a} (g : GeneralLinearOver K n × GeneralLinearOver K n) (h : AmalgamFibre.Fixes X S a g.2) :
    zetaCorrespondence₃ X S a la (X.emb g.1 • z.1, X.mvMat g z.2) = zetaCorrespondence₃ X S a la z := by
  obtain ⟨M, y⟩ := z
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective M
  rw [MulAction.Quotient.smul_mk, zsec_mk_eq_ite hl, zsec_mk_eq_ite hl]
  refine if_ctx_congr (and_congr (mul_mem_invOn _ _) (.trans (by simp [Side.mvMat, mul_assoc, -coe_units_inv]) (intOff_left h))) (fun k => ?_) fun _ => rfl
  refine .trans (congrArg la ?_) ((classFn_mul_cls_of_mem_lat (X := X) hl h _).trans (hl.princ _ (g.1.det / g.2.det)))
  simp only [Side.mvMat, onS_mul lev k.1, smul_eq_mul, map_mul, map_div, map_inv, cls_part, X.cls_emb]
  refine idele_ext fun v => Additive.ofMul.injective ?_
  by_cases m : v ∈ S <;> simp [m, -evalUnits_cls, -evalUnits_princ] <;> abel

theorem eventually_zsec_eq (hl : IsClassFn S la) (h : z.2 ∈ invOn n S) (a) : ∀ᶠ x in 𝓝 z, zetaCorrespondence₃ X S a la x = zetaCorrespondence₃ X S a la z := by
  have c : ContinuousAt (fun y => X.cls (part Sᶜ (z.1.out / a)) / X.cls (onS S y)) z.2 :=
    continuousAt_const.div' ((continuous_cls X).continuousAt.comp (continuousAt_onS lev h))
  rw [← z.eta, nhds_prod_eq, nhds_discrete, Filter.pure_prod, Filter.eventually_map]
  filter_upwards [c.eventually (hl.smooth.eventually_eq _), (open_invOn lev).mem_nhds h,
    intOff_eventually (S := S) (f := fun y : Mat K n n => a⁻¹.val * y * z.1.out.val) ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const) z.2] with y e m i
  simp only [zetaCorrespondence₃, stdTest_off, e, m, i, h]

theorem indicator_zsec_mem_bddOn (a j A) : {z | zl X S j z = A}.indicator (zetaCorrespondence₃ X S a la) ∈ bddOn R ((flat n R X).dom p S) := by
  by_cases c : IsCoset p A
  swap
  · exact bdd_mono (zero_mem _) fun z _ => Set.indicator_apply_eq_zero.2 fun e => by_contra fun k => c (e ▸ isCoset_zl lev (mem_invOn_of_zsec_ne_zero k).1 j)
  have k : IsCompact A := c.elim fun x e => e ▸ isCompact_cong.smul x
  have c₀ : Continuous fun x : GA K n × Mat K n n => x.1⁻¹.val := Units.continuous_coe_inv.comp continuous_fst
  have c₁ := ((continuous_const (y := (X.emb j.g).val)).matrix_mul c₀).const_smul (idem S)
  have c₂ := (((continuous_const (y := a.val)).matrix_mul continuous_snd).matrix_mul c₀).const_smul (idem Sᶜ)
  refine ⟨(fun x : GA K n × Mat K n n => ((x.1 : AdelicLatticeSpace p n S), idem S • (X.emb j.g * x.1⁻¹).val + idem Sᶜ • (a.val * x.2 * x.1⁻¹.val))) '' _, ?_,
    (k.prod (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).matrix).image ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk (c₁.add c₂)), fun z => not_imp_comm.1 fun ne => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (mem_invOn_and_onS_eq_part (g := X.emb j.g * x.1⁻¹) (by simp [smul_smul])).1
  obtain ⟨rfl, ne'⟩ := Set.indicator_apply_ne_zero.1 ne
  obtain ⟨h, i⟩ := mem_invOn_of_zsec_ne_zero ne'
  refine ⟨(orig S z * part S (X.emb j.g), idem Sᶜ • (a⁻¹.val * z.2 * z.1.out.val)), ⟨?_, i⟩, Prod.ext ?_ (mat_ext fun v => ?_)⟩
  · rw [zl_eq_orig_smul lev h, smul_smul]; exact ⟨1, one_mem _, mul_one _⟩
  · exact .trans (QuotientGroup.eq.2 (Lat.mem.2 (by simp [orig, mix_eq, part_part]))) (QuotientGroup.out_eq' z.1)
  · simp only [Matrix.map_add _ (map_add _), map_idem_smul, Matrix.map_mul, ← val_evalGL]
    by_cases m : v ∈ S
    · simp [m, orig, map_ev_eq_evG_onS lev h m]
    · simp [m, orig, mul_assoc, -coe_units_inv]

theorem isSch_indicator_zsec (hl : IsClassFn S la) (a) {s : List (SubspaceFlagVertex K n)} (ne : s ≠ []) (A) :
    IsSch ((flat n R X).dom p S) ({z | s.map (zl X S · z) = A}.indicator (zetaCorrespondence₃ X S a la)) := by
  refine isSch_of_mem_bddOn_of_eventually_eq (bdd_mono (indicator_zsec_mem_bddOn (la := la) lev a s.headI A.headI) fun z => ?_) fun z h => ?_
  · simp only [Set.indicator_apply_eq_zero]
    rintro k rfl
    exact k (by cases s <;> simp_all)
  · filter_upwards [eventually_map (eventually_zl_eq (X := X) lev h) s, eventually_zsec_eq (X := X) lev hl h a] with x e k
    simp only [Set.indicator, Set.mem_setOf_eq, e, k]

theorem soft_bdd (j) : IsSoft X.latAct X.good (zetaRepresentation n R X S) (latticeMatrixPermAction n X S) (bddOn R ((flat n R X).dom p S)) (zl X S j) where
  act γ z := ⟨.refl _ _, by simp [zetaRepresentation_apply]⟩
  stable γ f := fun ⟨C, l, c, e⟩ => ⟨latticeMatrixPermAction n X S γ '' C, by rintro _ ⟨z, m, rfl⟩; rw [latticeMatrixPermAction_eq_mvMat]; exact (flat_system_ok.mvPt_dom (γ, 1) z).2 (l m),
    c.image (Continuous.prodMap (f := fun M : AdelicLatticeSpace p n S => X.emb γ • M) (g := fun y : Mat K n n => y * (X.emb γ)⁻¹.val)
      continuous_of_discreteTopology (continuous_id.matrix_mul continuous_const)), fun z k => e _ fun m => k ⟨_, m, by simp⟩⟩
  lat f := fun ⟨C, l, _, e⟩ z k => ⟨(isCoset_zl lev (l (not_imp_comm.1 (e z) k)) j).good, fun γ => by simpa [latticeMatrixPermAction_eq_mvMat] using zl_smul_eq_latAct (X := X) (z := z) (γ, 1) j⟩
  cut f m A := bdd_mono m (by simp +contextual)
  fin f m := bdd_finite m fun z h => eventually_zl_eq lev h j

theorem isSoft_schwartzOn_zl (j) : IsSoft X.latAct X.good (zetaRepresentation n R X S) (latticeMatrixPermAction n X S) (schwartzOn R ((flat n R X).dom p S)) (zl X S j) :=
  have h := soft_bdd (R := R) (X := X) lev j
  ⟨h.act, fun γ f m => zrep_eq_flat_rho γ f ▸ flat_system_ok.isSch_ρ _ m, fun f m => h.lat f (schwartzOn_le_bddOn m), fun f m A => isSch_of_mem_bddOn_of_eventually_eq (h.cut f (schwartzOn_le_bddOn m) A) fun z k => by
    filter_upwards [eventually_zl_eq (X := X) lev k j, (IsSch.smooth m).eventually_eq z] with x e k
    simp only [Set.indicator, Set.mem_setOf_eq, e, k], fun f m => h.fin f (schwartzOn_le_bddOn m)⟩

theorem isSection_schwartzOn_zsec (hl : IsClassFn S la) (a j) : IsSection X.latAct (zetaRepresentation n R X S) (schwartzOn R ((flat n R X).dom p S)) (zl X S j) (zetaCorrespondence₃ X S a la) where
  inv γ := funext fun z => by rw [zetaRepresentation_apply, latticeMatrixPermAction_eq_mvMat]; exact zsec_smul_eq_of_fixes lev hl (γ⁻¹, 1) (by simp [AmalgamFibre.Fixes])
  cut A := show IsSch _ _ by simpa using isSch_indicator_zsec (X := X) lev hl a (s := [j]) (by simp) [A]
  fin := (exists_finset_latAct_zl_mem (X := X) lev [j]).elim fun T t => ⟨T.image List.headI, fun z k => (t z (mem_invOn_of_zsec_ne_zero k).1).imp fun _ => Finset.mem_image_of_mem List.headI⟩

end ArtinAllFields.Zeta.DualThetaLift
