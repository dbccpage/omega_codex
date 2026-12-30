import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator.LatticeSummands
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.ZetaOperator₂
open CategoryTheory Ch ArtinAllFields.Cx Function Filter Topology
open scoped Classical Pointwise
variable {p N : ℕ} [Fact p.Prime] {K G : Type} [Field K] [NumberField K] [Group G] [MulSemiringAction G K] (X : Side p K) {S : Set (Pl K)}

variable (p N S) in
abbrev CorrespondenceFibre₆ : Type := GA K N ⧸ (cong p K N).map (part Sᶜ)

def mv (q : OrientedSphereDiagram.Sym₁ N K G) (y : CorrespondenceFibre₆ p N S) : CorrespondenceFibre₆ p N S := QuotientGroup.mk (adelicGeneralLinearMap (gal K q.2) y.out * part S (X.emb q.1)⁻¹)

def lat (v : SubspaceFlagVertex K N × G) (y : CorrespondenceFibre₆ p N S) : Set (GA K N) × G := ((y.out * part S (X.emb v.1.g)) • (cong p K N : Set (GA K N)), v.2)

variable (p S) in
def pt (z : Pt N N K) : CorrespondenceFibre₆ p N S := QuotientGroup.mk (part S (Classical.epsilon (ArtinAllFields.Cx.Tr.Rel S z.2))⁻¹ * part Sᶜ z.1)

variable {X}

@[local simp] private theorem part_none (a : GA K N) : part (∅ : Set (Pl K)) a = 1 := Units.ext (by simp [Lc.val_part, show idem (.univ : Set (Pl K)) = 1 by simpa using idem_add_compl (∅ : Set (Pl K))])

private theorem CorrespondenceFibre₄.part_part (T T' : Set (Pl K)) (a : GA K N) : part T (part T' a) = part (T ∩ T') a :=
  ArtinAllFields.Cx.part_part ..

theorem swap (a b u : GA K N) : a * part Sᶜ u * part S b = a * part S b * part Sᶜ u := (ArtinAllFields.Cx.Tr.eq_iff S).2 (by simp [CorrespondenceFibre₄.part_part])

theorem pt_eq {y g} (r : ArtinAllFields.Cx.Tr.Rel S y g) (a : GA K N) : pt p S (a, y) = QuotientGroup.mk (part S g⁻¹ * part Sᶜ a) := by
  rw [pt, map_inv, map_inv, Lc.part_eq_iff.2 ((Classical.epsilon_spec (p := ArtinAllFields.Cx.Tr.Rel S y) ⟨g, r⟩).symm.trans r)]

theorem lat_mk (v : SubspaceFlagVertex K N × G) (a : GA K N) :
    lat X v (QuotientGroup.mk a : CorrespondenceFibre₆ p N S) = ((a * part S (X.emb v.1.g)) • (cong p K N : Set (GA K N)), v.2) := by
  obtain ⟨⟨_, u, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong p K N).map (part Sᶜ)) a
  rw [lat, e, swap, mul_smul, smul_coe_set (Lc.part_mem_cong Sᶜ m)]

theorem lat_smul (v : SubspaceFlagVertex K N × G) (γ) (y : CorrespondenceFibre₆ p N S) : latActG G X γ (lat X v ((X.emb γ)⁻¹ • y)) = lat X v y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MulAction.Quotient.smul_mk, lat_mk, lat_mk, smul_eq_mul, mul_assoc, mul_smul]
  exact Prod.ext (smul_inv_smul (X.emb γ) _) rfl

theorem lat_lc (v : SubspaceFlagVertex K N × G) : IsLocallyConstant (lat (S := S) X v) := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.2 (QuotientGroup.mk_surjective.forall.2 fun a => ?_)
  change IsOpen {b | lat X v (QuotientGroup.mk b : CorrespondenceFibre₆ p N S) = lat X v (QuotientGroup.mk a : CorrespondenceFibre₆ p N S)}
  simp only [lat_mk, Prod.mk.injEq, and_true, leftCoset_eq_iff]
  exact (isLv_congruence_group (p := p)).isOpen.preimage ((continuous_id.mul continuous_const).inv.mul continuous_const)

variable (h : IsGalLev G X S)
include h

theorem mv_mk (q : OrientedSphereDiagram.Sym₁ N K G) (a : GA K N) :
    mv X q (QuotientGroup.mk a : CorrespondenceFibre₆ p N S) = QuotientGroup.mk (adelicGeneralLinearMap (gal K q.2) a * part S (X.emb q.1)⁻¹) := by
  obtain ⟨⟨_, u, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong p K N).map (part Sᶜ)) a
  rw [mv, e, map_mul, ← (EquivariantOperator.part_adelicGeneralLinearMap_galois q.2 h u).2, swap]
  exact QuotientGroup.mk_mul_of_mem _ ⟨_, (adelicGeneralLinearMap_mem_cong _).2 m, rfl⟩

theorem mv_one : ∀ y : CorrespondenceFibre₆ p N S, mv X (1 : OrientedSphereDiagram.Sym₁ N K G) y = y := QuotientGroup.mk_surjective.forall.2 (by simp [mv_mk h])

theorem mv_mv (q r : OrientedSphereDiagram.Sym₁ N K G) : ∀ y : CorrespondenceFibre₆ p N S, mv X q (mv X r y) = mv X (q * r) y := QuotientGroup.mk_surjective.forall.2 fun a => by
  simp only [mv_mk h, SemidirectProduct.mul_left, SemidirectProduct.mul_right, OrientedSphereDiagram.galAut_apply, map_mul, map_inv, EquivariantOperator.adelicGeneralLinearMap_galois_mul, ← (EquivariantOperator.part_adelicGeneralLinearMap_galois _ h _).1,
    adelicGeneralLinearMap_emb (h.side _), mul_inv_rev, mul_assoc]

theorem mv_smul (q : OrientedSphereDiagram.Sym₁ N K G) (γ) (y : CorrespondenceFibre₆ p N S) : (X.emb γ)⁻¹ • mv X q⁻¹ y = mv X q⁻¹ ((X.emb (generalLinearEmbeddingMap (N := N) (gal K q.2) γ))⁻¹ • y) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [mv_mk h, MulAction.Quotient.smul_mk, smul_eq_mul, map_mul, map_inv, SemidirectProduct.inv_right, h.adelicGeneralLinearMap_inv_emb, mul_assoc]

theorem lat_mv (q : OrientedSphereDiagram.Sym₁ N K G) (v : SubspaceFlagVertex K N × G) (y : CorrespondenceFibre₆ p N S) :
    lat X (q.1 • vertexEmbeddingMap (gal K q.2) v.1, q.2 * v.2) (mv X q y) = (adelicGeneralLinearMap (gal K q.2) '' (lat X v y).1, q.2 * (lat X v y).2) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  have c : adelicGeneralLinearMap (gal K q.2) '' (cong p K N : Set (GA K N)) = cong p K N :=
    (Set.eq_preimage_iff_image_eq (EquivariantOperator.adelicGeneralLinearMap_bijective q.2)).1 (Set.ext fun _ => (adelicGeneralLinearMap_mem_cong _).symm)
  have g : (q.1 • vertexEmbeddingMap (gal K q.2) v.1).g = q.1 * generalLinearEmbeddingMap (gal K q.2) v.1.g := rfl
  simp only [mv_mk h, lat_mk, Set.image_smul_distrib, c, g, map_mul, map_inv, ← (EquivariantOperator.part_adelicGeneralLinearMap_galois _ h _).1, adelicGeneralLinearMap_emb (h.side _), mul_assoc, inv_mul_cancel_left]

theorem exists_rel {y : ArtinAllFields.Cx.Mat K N N} (m : y ∈ Ab.invs N S) : ∃ g, ArtinAllFields.Cx.Tr.Rel S y g :=
  let ⟨_, _, r⟩ := ArtinAllFields.Cx.Tr.exists_lift (N := N) h.1.1; ⟨_, r ⟨y, m⟩⟩

theorem lat_pt (v : SubspaceFlagVertex K N × G) {z : Pt N N K} (m : z.2 ∈ Ab.invs N S) : lat X v (pt p S z) = (X.zetaLattice S (cong p K N) v.1 z, v.2) := by
  obtain ⟨g, r⟩ := exists_rel h m
  rw [pt_eq r, lat_mk, r.zetaLattice_eq_smul]
  congr 2
  exact (ArtinAllFields.Cx.Tr.eq_iff S).2 (by simp [Lc.mix_eq, CorrespondenceFibre₄.part_part])

theorem pt_mv (γ : GeneralLinearOver K N) (q : OrientedSphereDiagram.Sym₁ N K G) {z : Pt N N K} (m : z.2 ∈ Ab.invs N S) :
    pt p S (X.mv (γ, q.1) (EquivariantOperator.galPt q.2 z)) = X.emb γ • mv X q (pt p S z) := by
  obtain ⟨g, r⟩ := exists_rel h m
  have r' : ArtinAllFields.Cx.Tr.Rel S (EquivariantOperator.galPt q.2 z).2 (adelicGeneralLinearMap (gal K q.2) g) := (EquivariantOperator.idem_eq_iff q.2 h _ _).2 r
  rw [Side.mv, pt_eq (r'.mv X _), pt_eq r, mv_mk h]
  exact congrArg QuotientGroup.mk ((ArtinAllFields.Cx.Tr.eq_iff S).2 (by simp [EquivariantOperator.galPt, EquivariantOperator.part_adelicGeneralLinearMap_galois _ h, CorrespondenceFibre₄.part_part]))

omit h in
variable (N K G) in
abbrev baseAct : Act (SingleObj (OrientedSphereDiagram.Sym₁ N K G)) (SubspaceFlagVertex K N × G) where
  act (q : OrientedSphereDiagram.Sym₁ N K G) v := (q.1 • vertexEmbeddingMap (gal K q.2) v.1, q.2 * v.2)
  act_id _ v := show ((1 : GeneralLinearOver K N) • vertexEmbeddingMap (gal K (1 : G)) v.1, 1 * v.2) = v by simp
  act_comp q r v := show ((r.1 * generalLinearEmbeddingMap (gal K r.2) q.1) • vertexEmbeddingMap (gal K (r.2 * q.2)) v.1, r.2 * q.2 * v.2) = _ by
    simp only [gal_mul, vertexEmbeddingMap_comp, vertexEmbeddingMap_smul, mul_smul, mul_assoc]

omit h in
variable (N X S) in
abbrev fibSys : Sys (ZMod p) (GeneralLinearOver K N) (SubspaceFlagVertex K N) (CorrespondenceFibre₆ p N S → ZMod p) := (tits K N).sys (fun γ ψ y => ψ ((X.emb γ)⁻¹ • y)) (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S))

omit h in
theorem fib_sub (s) : (fibSys N X S).sub s = OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S) := if_pos trivial

omit h in
theorem fib_null {s ψ} : ψ ∈ (fibSys N X S).null s ↔ (tits K N).bd s ∨ ψ = 0 := by by_cases b : (tits K N).bd s <;> simp [b]

theorem continuous_mv (q : OrientedSphereDiagram.Sym₁ N K G) : Continuous (mv (S := S) X q) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  simp only [comp_def, mv_mk h]
  exact QuotientGroup.continuous_mk.comp (.mul (Continuous.units_map _ (continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _))) continuous_const)

variable (N) in
abbrev fibreSystemDiagram : SystemDiagram p fun _ : SingleObj (OrientedSphereDiagram.Sym₁ N K G) => fibSys N X S where
  q (q : OrientedSphereDiagram.Sym₁ N K G) := generalLinearEmbeddingMap (gal K q.2)
  q_id _ γ := show generalLinearEmbeddingMap (gal K (1 : G)) γ = γ by rw [gal_one]; rfl
  q_comp _ _ _ := (EquivariantOperator.generalLinearEmbeddingMap_gal_mul ..).symm
  act (q : OrientedSphereDiagram.Sym₁ N K G) := vertexEmbeddingMap (gal K q.2)
  act_id _ v := show vertexEmbeddingMap (gal K (1 : G)) v = v by simp
  act_comp _ _ _ := (EquivariantOperator.vertexEmbeddingMap_gal_mul ..).symm
  map (q : OrientedSphereDiagram.Sym₁ N K G) := .mk' (fun ψ y => ψ (mv X q⁻¹ y)) fun _ _ => rfl
  map_id _ ψ := funext fun y => show ψ (mv X (1 : OrientedSphereDiagram.Sym₁ N K G)⁻¹ y) = _ by rw [inv_one, mv_one h]
  map_comp := by simp [SingleObj.comp_as_mul, mv_mv h]
  isMean _ _ := rfl
  eqv q γ ψ := funext fun y => congrArg ψ (mv_smul h q γ y)
  valid _ := by
    have v := Cut.valid_tits (K := K) (N := N)
    refine ⟨⟨v.act_one, v.act_mul, v.free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp, by simp [mul_smul], ?_, ?_, ?_, ?_⟩, fun _ _ => rfl, ?_⟩ <;>
      simp only [fib_sub, SetLike.le_def, fib_null]
    · exact fun _ _ _ _ _ => id
    · exact fun _ _ _ l _ => .imp_left (v.bd_anti l)
    · exact fun γ _ _ m => OrientedSphereDiagram.comp_mem_schwartz_of_isProperMap m (Homeomorph.smul (X.emb γ)⁻¹).isProperMap
    · exact fun γ s _ => .imp (v.bd_act γ s) (by rintro rfl; rfl)
    intro s _
    by_cases b : (tits K N).bd s
    exacts [.top inferInstance (by simp [b]), .bot inferInstance (by simp [b])]
  isMap (q : OrientedSphereDiagram.Sym₁ N K G) := by
    refine ⟨vertexEmbeddingMap_smul _, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ ψ _ => funext fun y => congrArg ψ (mv_smul h q γ y), ?_, ?_⟩ <;>
      simp only [fib_sub, fib_null, bd_vertexEmbeddingMap]
    · exact fun _ _ _ m => OrientedSphereDiagram.comp_mem_schwartz_of_isProperMap m (Homeomorph.isProperMap ⟨⟨mv X q⁻¹, mv X q, fun _ => by simp [mv_mv h, mv_one h],
        fun _ => by simp [mv_mv h, mv_one h]⟩, continuous_mv h _, continuous_mv h _⟩)
    · exact fun _ _ _ _ => .imp_right (by rintro rfl; rfl)

variable (N) in
abbrev toFst : (fibreSystemDiagram N h).Tot ⥤ SingleObj (OrientedSphereDiagram.Sym₁ N K G) where
  obj _ := .star _
  map a := SemidirectProduct.mk a.1 (SemidirectProduct.right a.2)

variable (N) in
theorem isSpace : PoincareDuality₃.IsSpace (fibreSystemDiagram N h) (toFst N h) OrientedSphereDiagram.symSemi (latActG G X) (lat X (Vx.plain 1, (1 : G))) := by
  have l (a : GA K N) : lat X (Vx.plain 1, (1 : G)) (QuotientGroup.mk a : CorrespondenceFibre₆ p N S) = (a • (cong p K N : Set (GA K N)), 1) := by simp [lat_mk]
  refine ⟨fun φ => ⟨MulSemiringAction.toRingEquiv G K (SemidirectProduct.right φ.2), rfl, fun _ => rfl⟩, fun _ => ⟨_, continuous_mv h _, fun _ _ => rfl⟩,
    fun γ => ⟨_, continuous_const_smul (X.emb γ)⁻¹, fun _ _ => rfl, lat_smul _ γ⟩, lat_lc _, QuotientGroup.mk_surjective.forall.2 fun a => ?_,
    QuotientGroup.mk_surjective.forall.2 fun a => ?_, ?_⟩
  · rw [← Set.image_preimage_eq (_ ⁻¹' _) QuotientGroup.mk_surjective]
    refine IsCompact.image ?_ QuotientGroup.continuous_mk
    convert (Lc.isCompact_cong (p := p) (K := K) (N := N)).smul a using 1
    ext b
    simp only [Set.mem_preimage, l, Set.mem_singleton_iff, Prod.mk.injEq, and_true]
    rw [eq_comm, leftCoset_eq_iff, mem_leftCoset_iff]; rfl
  · have : IsNeat _ := X.coset_good (isLv_congruence_group (p := p)).isOpen le_rfl a
    convert this using 1
    ext γ; simp [l, stab, latActG, mem_fixingSubgroup_iff]
  obtain ⟨T, k⟩ := X.finite_classes (isLv_congruence_group (p := p) (N := N)).isOpen
  refine ⟨T.image fun a => (a • (cong p K N : Set (GA K N)), 1), QuotientGroup.mk_surjective.forall.2 fun a => ?_⟩
  obtain ⟨γ, u, m, t⟩ := k a
  exact ⟨γ, Finset.mem_image.2 ⟨_, t, by rw [l, mul_smul, smul_coe_set m, mul_smul]; rfl⟩⟩

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] [Module (ZMod p) W] {π : Submodule R (GA K N → W)} {ψ : CorrespondenceFibre₆ p N S → ZMod p}

theorem smul_mem_tests_of_isLocallyConstant (lc : IsLocallyConstant ψ) {H} (m : H ∈ Ab.testFunctionsOnInvertibles S (coef S (cong p K N) π)) :
    (fun z => ψ (pt p S z) • H z) ∈ schwartzTensor _ (coef S (cong p K N) π) := by
  obtain ⟨s, c⟩ := Lc.mem_schwartzTensor.1 m.1
  choose T hT using fun y => exists_sum (c y)
  have e (y y') : (fun a => ψ (pt p S (a, y')) • H (a, y)) = ∑ l ∈ T y, ψ (pt p S (l.out, y')) • cut l fun a => H (a, y) := funext fun a => by
    rw [← congrFun (hT y) a, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, cut]
    split_ifs with e
    · refine congrArg (ψ · • _) (QuotientGroup.eq.2 ⟨_, Subgroup.mem_comap.1 (QuotientGroup.eq.1 (e.trans l.out_eq'.symm)), ?_⟩)
      simp [CorrespondenceFibre₄.part_part, mul_assoc]
    · simp
  refine Lc.mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_,
    s.2.mono fun y n e => n (funext fun a => smul_eq_zero_of_right _ (congrFun e a)), Set.subset_univ _⟩, fun y => ?_⟩
  · by_cases i : y ∈ Ab.invs N S
    · obtain ⟨L, cL, r⟩ := ArtinAllFields.Cx.Tr.exists_lift (N := N) h.1.1
      have this (a) : ∀ᶠ y' in 𝓝 y, ψ (pt p S (a, y')) = ψ (pt p S (a, y)) := by
        rw [← map_nhds_subtype_coe_eq_nhds (p := (· ∈ Ab.invs N S)) i ((ArtinAllFields.Cx.Tr.isOpen_invOn h.1.1).mem_nhds i), eventually_map]
        refine ((lc.comp_continuous (QuotientGroup.continuous_mk.comp (((Lc.continuous_part S).comp cL.inv).mul
          (continuous_const (y := part Sᶜ a))))).eventually_eq ⟨y, i⟩).mono fun x e => ?_
        rwa [pt_eq (r x), pt_eq (r ⟨y, i⟩)]
      filter_upwards [s.1.eventually_eq y, (T y).eventually_all.2 fun l _ => this l.out] with y' a b
      simp only [funext_iff.1 a, e]
      exact Finset.sum_congr rfl fun l k => by rw [b l k]
    · filter_upwards [s.1.eventually_eq y] with y' a
      simp only [funext_iff.1 a, fun a => mem_vanish.1 m.2 (a, y) i, smul_zero]
  rw [e]
  exact sum_mem fun l _ => ZMod.smul_mem (cut_mem l (c y)) _

theorem smul_zker_mem_tests [NeZero N] [Algebra ℤ_[p] R] (ch : (p : R) = 0) {la : (Af K)ˣ → R} (cl : IsClassFn S la) (m : ψ ∈ OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) _) {f}
    (hf : f ∈ coef S (cong p K N) π) : (fun z => ψ (pt p S z) • X.zetaKernel S (cong p K N) stdTest la f z) ∈ schwartzTensor _ (coef S (cong p K N) π) := by
  obtain ⟨v⟩ : Nonempty (SubspaceFlagVertex K N × G) := inferInstance
  obtain ⟨T, k⟩ := m.2.elim_finite_subcover (fun a => lat X v ⁻¹' {a}) (fun _ => lat_lc v _) fun y _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  convert smul_mem_tests_of_isLocallyConstant h m.1 (sum_mem (t := T) fun a _ =>
    (EquivariantOperator.isPull (G := G) (X := X) (π := π) h.1 ch cl).sub [v] f hf [a] [(default, v)] nofun trivial (by simp)) using 2 with z
  by_cases e : ψ (pt p S z) = 0
  · simp only [e, zero_smul]
  by_cases i : z.2 ∈ Ab.invs N S
  · obtain ⟨_, t, rfl⟩ := Set.mem_iUnion₂.1 (k (subset_tsupport _ e))
    rw [lat_pt h v i] at t
    simp [Set.indicator_apply, t]
  · simp [Set.indicator_apply, Ab.zker_eq_zero_of_not_mem_invs i]

end ArtinAllFields.SphereSpectrum.ZetaOperator₂
