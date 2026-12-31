import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.CyclotomicReciprocity
noncomputable section
open Filter Topology
open WeilDeligneTheory (weilReciprocityMap localArtinMap₂ toAb deg weil Pt)
open WeilDeligneTheory.F (weilGroupInclusion rec_surj localArtinMap_weilReciprocityMap toAb_surj phi_spec)
attribute [local irreducible] PadicHodge.res
namespace ArtinSoluble.L.ClassFieldTheory₃
variable {p : ℕ} [hp : Fact p.Prime] {K M : PField p} {j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p}

theorem mem_of_fix {a : PadicAlgCl p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K :=
  (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => h g g.2

instance t2 : T2Space (TopologicalAbelianization K.fixingSubgroup) :=
  have := (commutator K.fixingSubgroup).isClosed_topologicalClosure; inferInstance

theorem abelian_iff {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (N : IntermediateField F E) :
    IsAbelianGalois F N ↔ ∀ a b : E ≃ₐ[F] E, a * b * a⁻¹ * b⁻¹ ∈ N.fixingSubgroup := by
  have key [IsGalois F N] : (∀ a b : E ≃ₐ[F] E, a * b * a⁻¹ * b⁻¹ ∈ N.fixingSubgroup) ↔ ∀ a b : N ≃ₐ[F] N, a * b = b * a := by
    rw [(AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := N) E).forall₂, ← N.restrictNormalHom_ker]
    simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul]
  refine ⟨fun h => key.2 h.is_comm.comm, fun h => ?_⟩
  have := (InfiniteGalois.normal_iff_isGalois N).1 ⟨fun n hn g => by
    rw [← inv_mul_cancel_right (g * n * g⁻¹) n]; exact mul_mem (h g n) hn⟩
  exact { is_comm := ⟨key.1 h⟩ }

theorem nm_eq_algebraNorm {x y : Pt} {e e'} (h : ClassFieldsTheory.T.Emb x j e) (h' : ClassFieldsTheory.T.Emb y j e') (l : x.IsLocalExtension y) {A B : Type} [Field A] [Field B]
    [Algebra A B] (E : x.K ≃+* A) (E' : y.K ≃+* B) (H : ∀ a b, e a = e' b → algebraMap A B (E a) = E' b) (b : y.K) :
    E (x.nm y b) = Algebra.norm A (E' b) := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le l).ex
  let := f.toAlgebra
  rw [WeilDeligneTheory.F.localNorm_eq₂ l.1 hf, Algebra.norm_eq_of_equiv_equiv E E'
    (RingHom.ext fun a => H a (f a) (ClassFieldsTheory.LT.emb_comp h h' l.1 hf a).symm), E.apply_symm_apply]

variable (j K) in
structure Model where
  x : Pt
  e : x.K →+* PadicAlgCl p
  emb : ClassFieldsTheory.T.Emb x j e
  eq : PadicHodge.localGaloisComap j x.k x.P = K.fixingSubgroup

theorem exists_model [FiniteDimensional ℚ_[p] K] {x : Pt} (h : PadicHodge.Ind j x.P) (l : K.fixingSubgroup ≤ PadicHodge.localGaloisComap j x.k x.P) :
    ∃ X : Model K j, x.IsLocalExtension X.x := by
  obtain ⟨k, hk, fd, eq⟩ := (PadicHodge.trans p).exact _ j x.k h x.fd _ l K.fixingSubgroup_isOpen
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := WeilDeligneTheory.ptP k fd x.P x.max) h
  exact ⟨⟨_, e, he, eq⟩, hk, rfl⟩

instance [FiniteDimensional ℚ_[p] K] : Nonempty (Model K j) :=
  let ⟨P, hP, _, h⟩ := (PadicHodge.trans p).ind j
  (exists_model (x := WeilDeligneTheory.ptP ⊥ inferInstance P hP) h fun g _ => ⟨LarsenPink.res_dec h g, mem_bot _⟩).nonempty

namespace Model
variable (X : Model K j) {s : K.fixingSubgroup} {u : Kˣ}

def E : X.x.K ≃+* K :=
  .ofBijective (X.e.codRestrict K fun a => mem_of_fix fun _ hg => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes X.emb).1 (X.eq.ge hg) a)
    ⟨RingHom.injective _, fun a => (ClassFieldsTheory.LT.mem_of_fix X.emb.2.1 X.e.fieldRange (fun a => ⟨a, rfl⟩) (s := a) fun _ h =>
      X.eq.le ((ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes X.emb).2 fun a => h _ ⟨a, rfl⟩) a).imp fun _ h => Subtype.ext h⟩

def U : X.x.Kˣ ≃* Kˣ := Units.mapEquiv X.E.toMulEquiv

def toD : K.fixingSubgroup ≃* X.x.D :=
  .ofBijective (((PadicHodge.res j).comp K.fixingSubgroup.subtype).codRestrict X.x.D fun g => X.eq.ge g.2)
    ⟨fun _ _ h => Subtype.ext (LarsenPink.res_inj j (congrArg Subtype.val h)), fun d =>
      let ⟨g, h⟩ := LarsenPink.res_surj X.x.max X.emb.1 d.2.1
      ⟨⟨g, X.eq.le (show PadicHodge.res j g ∈ X.x.D from h ▸ d.2)⟩, Subtype.ext h⟩⟩

theorem coe_toD (s : K.fixingSubgroup) : (X.toD s).1 = PadicHodge.res j s := rfl

theorem res_symm (d : X.x.D) : PadicHodge.res j (X.toD.symm d) = d := congrArg Subtype.val (X.toD.apply_symm_apply d)

theorem continuous_toD : Continuous X.toD := continuous_induced_rng.2 ((LarsenPink.res_cont j).comp continuous_subtype_val)

def Rel (u : Kˣ) (s : K.fixingSubgroup) : Prop := ∃ w : X.x.W, w.1 = PadicHodge.res j s ∧ X.U (weilReciprocityMap X.x w) = u

theorem rel (w : X.x.W) : X.Rel (X.U (weilReciprocityMap X.x w)) (X.toD.symm (weilGroupInclusion X.x w)) := ⟨w, (X.res_symm (weilGroupInclusion X.x w)).symm, rfl⟩

theorem rel_iff : X.Rel u s ↔ localArtinMap₂ X.x (X.U.symm u) = toAb (X.toD s)⁻¹ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨w, h, rfl⟩
    rw [X.U.symm_apply_apply, localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, show weilGroupInclusion X.x w = X.toD s from Subtype.ext h]
  · have sp := phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x
    have m : (X.toD s).1⁻¹ ∈ X.x.W := (weil.mem _ _).2 ⟨_, WeilDeligneTheory.F.phi_deg sp h⟩
    exact ⟨⟨_, inv_mem_iff.1 m⟩, rfl, X.U.eq_symm_apply.1 (WeilDeligneTheory.F.phi_inj ClassFieldsTheory.classFieldTheory_of_reciprocity.le sp ((localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity _ _).trans h.symm))⟩

theorem mem_D_iff {y : Pt} (hy : X.x.Ab y) (h : X.Rel u s) : PadicHodge.res j s ∈ y.D ↔ X.U.symm u ∈ X.x.LocalNormGroup y :=
  by rw [← ((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x).2 y hy).1 _ _ (X.rel_iff.1 h), Subgroup.coe_inv, inv_mem_iff, coe_toD]

theorem isOpen_D {y : Pt} (l : X.x.IsLocalExtension y) : IsOpen (PadicHodge.localGaloisComap j y.k y.P : Set (PadicAbsoluteGaloisGroup₂ p)) :=
  ((PadicHodge.trans p).op _ j y.k (l.2 ▸ X.emb.1) y.fd).1

theorem ab_iff {y : Pt} (l : X.x.IsLocalExtension y) (N : IntermediateField K (PadicAlgCl p))
    (h : PadicHodge.localGaloisComap j y.k y.P = (N.restrictScalars ℚ_[p]).fixingSubgroup) : X.x.Ab y ↔ IsAbelianGalois K N := by
  let θ := K.fixingSubgroupEquiv.symm.trans X.toD
  have key (g) : g ∈ N.fixingSubgroup ↔ (θ g).1 ∈ y.D := (SetLike.ext_iff.1 h (K.fixingSubgroupEquiv.symm g).1).symm
  simp only [abelian_iff, key, map_mul, map_inv]
  exact ⟨fun H a b => H.2 _ (θ a).2 _ (θ b).2, fun H => ⟨l, fun a ha b hb => by
    have := H (θ.symm ⟨a, ha⟩) (θ.symm ⟨b, hb⟩)
    rwa [θ.apply_symm_apply, θ.apply_symm_apply] at this⟩⟩

theorem down : ∃ f : ℕ, 0 < f ∧
    (∀ (s : K.fixingSubgroup) (n : ℕ), HasDeg s.1 n ↔ PadicHodge.res j s ∈ X.x.W ∧ f * deg X.x.k X.x.P (PadicHodge.res j s) = -n) ∧
    ∀ (w : X.x.W) (s : PadicAbsoluteGaloisGroup₂ p), w.1 = PadicHodge.res j s → ((cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv : ℤ_[p]) : ℚ_[p]) =
      Algebra.norm ℚ_[p] (X.U (weilReciprocityMap X.x w) : K) * p ^ (f * deg X.x.k X.x.P w) := by
  let x := WeilDeligneTheory.ptP ⊥ inferInstance X.x.P X.x.max
  have l : x.IsLocalExtension X.x := ⟨bot_le, rfl⟩
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) X.emb.1
  let B : Model ⊥ j := ⟨x, e, he, by
    rw [IntermediateField.fixingSubgroup_bot]
    exact eq_top_iff.2 fun g _ => ⟨LarsenPink.res_dec he.1 g, mem_bot _⟩⟩
  obtain ⟨hq, hε⟩ := base he rfl
  obtain ⟨hW, f, f0, -, hf, -⟩ := weil.sub x X.x l
  refine ⟨f, f0, fun s n => (deg_iff he.1 rfl hq s.1 n).trans ⟨fun h => ?_, fun ⟨m, h⟩ => ?_⟩, fun w s h => ?_⟩
  · have m := hW.ge ⟨(weil.mem _ _).2 ⟨_, h⟩, (X.eq.ge s.2).2⟩
    exact ⟨m, (hf _ m).symm.trans h.deg_eq⟩
  · rw [← h, ← hf _ m]; exact WeilDeligneTheory.isDeg_deg (hW.le m).1
  let E : x.K ≃+* ℚ_[p] := B.E.trans (IntermediateField.botEquiv _ _).toRingEquiv
  have hE (a) : algebraMap _ _ (E a) = e a := by
    have := (IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm_apply_apply (B.E a)
    rw [IntermediateField.botEquiv_symm] at this
    exact congrArg Subtype.val this
  have := hε s ⟨w, (hW.le w.2).1⟩ h
  rw [WeilDeligneTheory.F.rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x X.x l _ w rfl, ← hE, nm_eq_algebraNorm he X.emb l E X.E fun a b h => Subtype.ext ((hE a).trans h),
    hf _ w.2] at this
  refine (algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_
  rw [map_mul, map_zpow₀, map_natCast]
  exact this

theorem val_eq {c : ℤ_[p]ˣ} {a : ℚ_[p]} {d : ℤ} (h : ((c : ℤ_[p]) : ℚ_[p]) = a * p ^ d) :
    -a.valuation = d ∧ ∀ n : ℕ, ‖a‖ = ‖(p : ℚ_[p])‖ ^ n ↔ d = -n := by
  have h : ‖a * p ^ d‖ = 1 := h ▸ PadicInt.norm_units c
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have inj := (zpow_right_strictMono₀ (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)).injective
  rw [norm_mul, Padic.norm_p_zpow, zpow_neg] at h
  have h := eq_of_mul_inv_eq_one h
  refine ⟨inj ((Padic.norm_eq_zpow_neg_valuation a0).symm.trans h), fun n => ?_⟩
  rw [h, ← norm_pow, Padic.norm_p_pow]; exact inj.eq_iff

theorem hasDeg_iff (h : X.Rel u s) (n : ℕ) : HasDeg s.1 n ↔ ‖Algebra.norm ℚ_[p] (u : K)‖ = ‖(p : ℚ_[p])‖ ^ n := by
  obtain ⟨w, h, rfl⟩ := h
  obtain ⟨f, -, h1, h2⟩ := X.down
  rw [h1, (val_eq (h2 w s h)).2, ← h, and_iff_right w.2]

variable [FiniteDimensional ℚ_[p] K]

instance : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

theorem continuous_symm : Continuous X.toD.symm :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := X.toD.toEquiv) X.continuous_toD

theorem continuous_E : Continuous X.E := continuous_induced_rng.2 X.emb.2.1

theorem continuous_E_symm : Continuous X.E.symm := by
  let : NormedSpace ℚ_[p] K := ⟨fun c x => norm_smul_le c (x : PadicAlgCl p)⟩
  have := FiniteDimensional.proper ℚ_[p] K
  exact X.E.toEquiv.continuous_symm_iff.2
    (AddMonoidHom.isOpenMap_of_sigmaCompact X.E.toAddMonoidHom X.E.surjective X.continuous_E)

theorem continuous_phiL : Continuous (localArtinMap₂ X.x) := by
  have sur (a) : ∃ s, localArtinMap₂ X.x a = toAb (X.toD s) := X.toD.surjective.exists.1 (toAb_surj _)
  choose g hg using sur
  refine continuous_of_continuousAt_one _ (continuousAt_iff_ultrafilter.2 fun F hF => ?_)
  obtain ⟨s, -, (hs : Tendsto g F (𝓝 s))⟩ := isCompact_univ.ultrafilter_le_nhds (F.map g) (by simp)
  suffices toAb (X.toD s) = 1 by
    rw [map_one, ← this, funext hg]
    exact (((WeilDeligneTheory.F.cont_toAb _).comp X.continuous_toD).tendsto s).comp hs
  by_contra ne
  obtain ⟨y, hy, m⟩ := WeilDeligneTheory.F.exists_abelian_not_mem_of_toAb_ne_one₂ ne
  obtain ⟨V, hV, o⟩ := WeilDeligneTheory.F.exists_isOpen_normGroup ClassFieldsTheory.classFieldTheory_of_reciprocity.le hy
  refine m (((Subgroup.isClosed_of_isOpen _ (X.isOpen_D hy.1)).preimage continuous_subtype_val).mem_of_tendsto hs ?_)
  filter_upwards [hF (o.mem_nhds V.one_mem)] with a ha
  exact (((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x).2 y hy).1 _ _ (hg a)).2 (hV ▸ ha)

theorem exists_artinMap_iff_rel : ∃ a : Kˣ →ₜ* TopologicalAbelianization K.fixingSubgroup, ∀ u s, a u = QuotientGroup.mk s ↔ X.Rel u s := by
  obtain ⟨F, c, hF⟩ := @WeilDeligneTheory.F.ab_lift X.x.D (TopologicalAbelianization K.fixingSubgroup) _ inferInstance t2
    ((QuotientGroup.mk' _).comp X.toD.symm.toMonoidHom) (continuous_quot_mk.comp X.continuous_symm)
  have hF (s) : F (toAb (X.toD s)) = QuotientGroup.mk s := by rw [hF]; simp
  have inj : Function.Injective F := (injective_iff_map_eq_one F).2 fun a h => by
    obtain ⟨s, rfl⟩ := X.toD.surjective.exists.1 (toAb_surj a)
    let f : K.fixingSubgroup →* WeilDeligneTheory.Ab X.x.D := (QuotientGroup.mk' _).comp X.toD.toMonoidHom
    exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f)
      ((isClosed_singleton (x := 1)).preimage ((WeilDeligneTheory.F.cont_toAb _).comp X.continuous_toD))
      ((QuotientGroup.eq_one_iff s).1 ((hF s).symm.trans h))
  refine ⟨⟨F.comp ((localArtinMap₂ X.x)⁻¹.comp X.U.symm.toMonoidHom),
    c.comp (X.continuous_phiL.inv.comp (Continuous.units_map X.E.symm.toMonoidHom X.continuous_E_symm))⟩, fun u s => ?_⟩
  rw [← hF, rel_iff, WeilDeligneTheory.F.toAb_inv, ← inv_eq_iff_eq_inv]
  exact inj.eq_iff

theorem norm_iff (N : IntermediateField K (PadicAlgCl p)) [FiniteDimensional K N] [ab : IsAbelianGalois K N] (h : X.Rel u s) :
    (∀ x ∈ N, s.1 x = x) ↔ ∃ y : N, Algebra.norm K y = u := by
  have : IsScalarTower ℚ_[p] K N := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] N := Module.Finite.trans K N
  have : FiniteDimensional ℚ_[p] (N.restrictScalars ℚ_[p]) := this
  obtain ⟨Y, l⟩ := exists_model (K := N.restrictScalars ℚ_[p]) X.emb.1
    ((IntermediateField.fixingSubgroup_le fun a ha => N.algebraMap_mem ⟨a, ha⟩).trans X.eq.ge)
  refine ((N.restrictScalars ℚ_[p]).mem_fixingSubgroup_iff s.1).symm.trans ((SetLike.ext_iff.1 Y.eq _).symm.trans
    ((X.mem_D_iff ((X.ab_iff l N Y.eq).2 ab) h).trans ?_))
  let E : Y.x.K ≃+* N := Y.E
  have key := nm_eq_algebraNorm X.emb Y.emb l X.E E fun a b h => Subtype.ext h
  refine ⟨fun ⟨b, hb⟩ => ⟨E b, (key _).symm.trans (X.E.symm_apply_eq.1 hb).symm⟩, fun ⟨b, hb⟩ => ?_⟩
  obtain ⟨b, rfl⟩ := E.surjective b
  exact ⟨.mk0 b (by rintro rfl; exact u.ne_zero (by simpa using hb.symm)), X.E.symm_apply_eq.2 ((key b).trans hb).symm⟩

include X in
theorem isArtin : IsArtin K (artin K) :=
  Classical.epsilon_spec (X.exists_artinMap_iff_rel.imp fun _ ha =>
    ⟨fun u s n h => (X.hasDeg_iff ((ha u s).1 h) n).2, fun N _ _ u s h => X.norm_iff N ((ha u s).1 h)⟩)

theorem eq_iff {a} (ha : IsArtin K a) : a u = QuotientGroup.mk s ↔ X.Rel u s := by
  obtain ⟨b, hb⟩ := X.exists_artinMap_iff_rel
  suffices a u = b u by rw [this, hb]
  have key (w : X.x.W) (hw : deg X.x.k X.x.P w = -1) : a (X.U (weilReciprocityMap X.x w)) = b (X.U (weilReciprocityMap X.x w)) := by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (a (X.U (weilReciprocityMap X.x w)))
    obtain ⟨f, f0, h1, h2⟩ := X.down
    have hs : w.1 = _ := (X.res_symm (weilGroupInclusion X.x w)).symm
    obtain ⟨m, d⟩ := (h1 t f).1 (ha.deg _ t f ht.symm (((val_eq (h2 w _ hs)).2 f).2 (by simp [hw])))
    have d : deg X.x.k X.x.P (PadicHodge.res j t) = -1 := mul_left_cancel₀ (a := (f : ℤ)) (by omega) (by simpa using d)
    rw [← ht, eq_comm, hb, rel_iff, X.U.symm_apply_apply, localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity]
    have d1 := (WeilDeligneTheory.isDeg_deg w.2).inv
    have d2 := (WeilDeligneTheory.isDeg_deg m).inv
    rw [hw] at d1; rw [d] at d2
    refine WeilDeligneTheory.L.toAb_eq_of_isDeg (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x) (fun y hy h => inv_mem (x := PadicHodge.res j t) ?_) one_pos d1 d2
    have h := (inv_mem_iff (x := w.1)).1 h
    obtain ⟨M, fd, hM⟩ := (PadicHodge.trans p).fixed _ (X.isOpen_D hy.1)
    let N := IntermediateField.extendScalars (F := K) (E := M) fun a ha =>
      mem_of_fix fun g hg => X.eq.le (ClassFieldsTheory.LA.decompositionSubgroup_antitone hy.1 (hM.le hg)) ⟨a, ha⟩
    have : FiniteDimensional ℚ_[p] N := fd
    have : FiniteDimensional K N := .right ℚ_[p] K N
    have := (X.ab_iff hy.1 N hM.symm).1 hy
    rw [hs] at h
    exact hM.le ((M.mem_fixingSubgroup_iff t.1).2 ((ha.norm N _ t ht.symm).2
      ((X.norm_iff N (X.rel w)).1 ((M.mem_fixingSubgroup_iff _).1 (hM.ge h)))))
  have key (c : X.x.Kˣ) (h : WeilDeligneTheory.F.od c = 1) : a (X.U c) = b (X.U c) := by
    obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity X.x c
    rw [WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity] at h
    exact key w (by omega)
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi X.x.v
  obtain ⟨c, rfl⟩ := X.U.surjective u
  simpa [key π hπ] using key (c * π ^ (1 - WeilDeligneTheory.F.od c)) (by rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hπ]; ring)

theorem artin_rel : artin K u = QuotientGroup.mk s ↔ X.Rel u s := X.eq_iff X.isArtin

theorem rel_artinMap (u : Kˣ) : X.Rel u (art K u) := X.artin_rel.1 (mk_art_eq_artin K u).symm

theorem artin_eq_iff : artin K u = QuotientGroup.mk s ↔ ∃ w : X.x.W, w.1 = PadicHodge.res j s ∧ X.e (weilReciprocityMap X.x w) = (u : K) :=
  X.artin_rel.trans (exists_congr fun _ => and_congr_right' (Units.ext_iff.trans Subtype.ext_iff))

end Model

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M] {s : K.fixingSubgroup} {t : M.fixingSubgroup} {u : Kˣ} {v : Mˣ}

variable (K) in
def model : Model K (IsAlgClosed.lift (R := ℚ)).toRingHom := Classical.arbitrary _

variable (K) in
theorem dense : Dense {s : K.fixingSubgroup | ∃ u, artin K u = QuotientGroup.mk s} := by
  have X := model K
  refine Dense.mono ?_ (X.toD.symm.surjective.denseRange.comp (f := weilGroupInclusion X.x) (fun d => ?_) X.continuous_symm)
  · rintro _ ⟨w, rfl⟩; exact ⟨_, X.artin_rel.2 (X.rel w)⟩
  refine closure_subtype.2 (mem_closure_iff_nhds.2 fun s hs => ?_)
  rw [← map_mul_left_nhds_one] at hs
  obtain ⟨N, fd, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (mem_map.1 hs)
  obtain ⟨w, hw, e⟩ := weil.dense X.x N fd d d.2
  exact ⟨w, by simpa using h ((CharactersWithLocalConditions.Gal N).inv_mem e), _, ⟨⟨w, hw⟩, rfl⟩, rfl⟩

theorem artin_injective : Function.Injective (artin K) := fun u v h => by
  have X := model K
  obtain ⟨w, hw, e⟩ := X.rel_artinMap v
  obtain ⟨w', hw', rfl⟩ := X.artin_rel.1 (h.trans (mk_art_eq_artin K v).symm)
  rw [Subtype.ext (hw'.trans hw.symm), e]

theorem norm_norm (a : K) : ‖Algebra.norm ℚ_[p] a‖ = ‖a‖ ^ Module.finrank ℚ_[p] K := by
  rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod, ← AlgHom.card ℚ_[p] K (PadicAlgCl p)]
  exact Finset.prod_eq_pow_card fun σ _ => congrArg spectralValue
    ((minpoly.algHom_eq σ σ.injective a).trans (minpoly.algHom_eq K.val K.val.injective a).symm)

theorem hasDeg_iff (h : artin K u = QuotientGroup.mk s) (n : ℕ) :
    HasDeg s.1 n ↔ ‖(u : K)‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n := by
  rw [(model K).hasDeg_iff ((model K).artin_rel.1 h), norm_norm]

theorem exists_artin_eq {n : ℕ} (h : HasDeg s.1 n) : ∃ u, artin K u = QuotientGroup.mk s :=
  let ⟨_, _, h1, _⟩ := (model K).down
  ⟨_, (model K).artin_rel.2 ⟨⟨_, ((h1 s n).1 h).1⟩, rfl, rfl⟩⟩

theorem cyclotomic (h : artin K u = QuotientGroup.mk s) :
    ((cyclotomicCharacter (PadicAlgCl p) p s.1.toRingEquiv : ℤ_[p]) : ℚ_[p]) =
      Algebra.norm ℚ_[p] (u : K) * (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (u : K)).valuation) := by
  have X := model K
  obtain ⟨w, hw, rfl⟩ := X.artin_rel.1 h
  obtain ⟨f, -, -, h2⟩ := X.down
  rw [(Model.val_eq (h2 w s hw)).1]; exact h2 w s hw

theorem artin_norm (h : K ≤ M) (hv : artin M v = QuotientGroup.mk t) (e : s.1 = t.1) :
    artin K (normUnits h v) = QuotientGroup.mk s := by
  have X := model K
  obtain ⟨Y, l⟩ := exists_model (K := M) X.emb.1 ((IntermediateField.fixingSubgroup_le h).trans X.eq.ge)
  obtain ⟨w, hw, rfl⟩ := Y.artin_rel.1 hv
  let := (IntermediateField.inclusion h).toAlgebra
  exact X.artin_rel.2 ⟨⟨w, ((weil.sub _ _ l).1.le w.2).1⟩, e ▸ hw, Units.ext
    ((congrArg X.E (WeilDeligneTheory.F.rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity _ _ l _ w rfl)).trans (nm_eq_algebraNorm X.emb Y.emb l X.E Y.E (fun _ _ h => Subtype.ext h) _))⟩

theorem artin_conj (g : PadicAbsoluteGaloisGroup₂ p) (h : K.map g.toAlgHom = M) (hu : artin K u = QuotientGroup.mk s)
    (huv : ((v : M) : PadicAlgCl p) = g (u : K)) : ∃ t : M.fixingSubgroup, t.1 = g * s.1 * g⁻¹ ∧ artin M v = QuotientGroup.mk t := by
  obtain ⟨j, ⟨X⟩⟩ : ∃ j, Nonempty (Model K j) := ⟨_, ⟨model K⟩⟩
  have m (t : PadicAbsoluteGaloisGroup₂ p) : t ∈ M.fixingSubgroup ↔ g⁻¹ * t * g ∈ K.fixingSubgroup := by
    subst h
    simp only [IntermediateField.mem_fixingSubgroup_iff]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => g.symm_apply_eq.symm)
  have r := LarsenPink.res_conj (j := j) (j' := (g : PadicAlgCl p →+* PadicAlgCl p).comp j) (γ := g) fun _ => rfl
  let Y : Model M ((g : PadicAlgCl p →+* PadicAlgCl p).comp j) := ⟨X.x, (g : PadicAlgCl p →+* PadicAlgCl p).comp X.e,
    ⟨LarsenPink.Ind.gal X.emb.1 g, (ClassFieldsTheory.LT.cont_gal g).comp X.emb.2.1, fun a => congrArg g (X.emb.2.2 a)⟩, by
      ext t; rw [m, ← X.eq, PadicHodge.localGaloisComap, Subgroup.mem_comap, r]; rfl⟩
  have e : g⁻¹ * (g * s.1 * g⁻¹) * g = s := by group
  obtain ⟨w, hw, hu⟩ := X.artin_eq_iff.1 hu
  exact ⟨⟨_, (m _).2 (e.symm ▸ s.2)⟩, rfl, Y.artin_eq_iff.2 ⟨w, by rw [r, e]; exact hw, (congrArg g hu).trans huv.symm⟩⟩

theorem exists_open (U : Subgroup Kˣ) (o : IsOpen (U : Set Kˣ)) (f : U.index ≠ 0) :
    ∃ V : OpenSubgroup K.fixingSubgroup, ∀ u s, artin K u = QuotientGroup.mk s → (s ∈ V ↔ u ∈ U) := by
  obtain ⟨j, ⟨X⟩⟩ : ∃ j, Nonempty (Model K j) := ⟨_, ⟨model K⟩⟩
  obtain ⟨y, hy, e⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le X.x (U.comap X.U.toMonoidHom)).2
    ⟨o.preimage (Continuous.units_map X.E.toMonoidHom X.continuous_E), ⟨by rwa [U.index_comap_of_surjective (f := X.U.toMonoidHom) X.U.surjective]⟩⟩
  refine ⟨⟨(PadicHodge.localGaloisComap j y.k y.P).subgroupOf _, (X.isOpen_D hy.1).preimage continuous_subtype_val⟩, fun u s h => ?_⟩
  exact (X.mem_D_iff hy (X.artin_rel.1 h)).trans (by simp [← e])

theorem exists_hom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (f : Kˣ →ₜ* G) : ∃ φ : K.fixingSubgroup →ₜ* G, ∀ u s, artin K u = QuotientGroup.mk s → φ s = f u := by
  let R : Subgroup (K.fixingSubgroup × G) :=
    (((artin K).toMonoidHom.prod f.toMonoidHom).range.comap ((QuotientGroup.mk' _).prodMap (.id G))).topologicalClosure
  have hR (u s) (h : artin K u = QuotientGroup.mk s) : (s, f u) ∈ R := subset_closure ⟨u, Prod.ext h rfl⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let π : R →* K.fixingSubgroup := (MonoidHom.fst _ _).comp R.subtype
  have c : Continuous π := continuous_fst.comp continuous_subtype_val
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_one π).2 ?_
    rintro ⟨⟨s, g⟩, h⟩ (rfl : s = 1)
    refine Subtype.ext (Prod.ext rfl (by_contra fun ne => ?_))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := g)) (Ne.symm ne)
    obtain ⟨V, hV⟩ := exists_open (N.toSubgroup.comap f.toMonoidHom) (N.isOpen.preimage f.continuous) (by
      rw [Subgroup.index_comap]
      exact mt Subgroup.index_eq_zero_of_relIndex_eq_zero Subgroup.index_ne_zero_of_finite)
    obtain ⟨⟨s, x⟩, ⟨h1, h2⟩, u, hu⟩ := mem_closure_iff.1 h _ (V.isOpen.prod (N.isOpen.preimage (f := (·⁻¹ * g)) (by fun_prop)))
      ⟨V.one_mem, by simp⟩
    obtain ⟨hu, (rfl : f u = x)⟩ := Prod.ext_iff.1 hu
    exact hN (N.mul_mem ((hV u s hu).1 h1) h2) (mul_inv_cancel_left _ _)
  let e := MulEquiv.ofBijective π ⟨inj, fun s =>
    closure_minimal (t := Set.range π) (by rintro s ⟨u, h⟩; exact ⟨⟨_, hR u s h⟩, rfl⟩) (isCompact_range c).isClosed (dense K s)⟩
  exact ⟨⟨((MonoidHom.snd _ _).comp R.subtype).comp e.symm.toMonoidHom, (continuous_snd.comp continuous_subtype_val).comp
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) c)⟩,
    fun u s h => congrArg (·.1.2) (e.symm_apply_apply ⟨_, hR u s h⟩)⟩

omit [FiniteDimensional ℚ_[p] K] in
theorem onUnits_eq {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] (φ : K.fixingSubgroup →ₜ* G)
    (h : artin K u = QuotientGroup.mk s) : onUnits φ u = φ s :=
  congrArg (QuotientGroup.lift _ φ.toMonoidHom (Subgroup.topologicalClosure_minimal _
    (Abelianization.commutator_subset_ker _) ((isClosed_singleton (x := 1)).preimage φ.continuous))) ((mk_art_eq_artin K u).trans h)

end ArtinSoluble.L.ClassFieldTheory₃
