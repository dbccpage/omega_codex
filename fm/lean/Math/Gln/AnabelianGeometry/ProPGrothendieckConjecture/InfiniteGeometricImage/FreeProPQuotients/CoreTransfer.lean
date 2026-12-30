import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Multiplicative Topology AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.C
open ProPGrothendieck.SO.U (IsFreeProPQuotient IsUniversalNormHom)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q B D : Type} [Group Q] [TopologicalSpace Q] [Group B] [TopologicalSpace B]
theorem exists_continuous_factor_of_ker_le₂ [Group D] [TopologicalSpace D] [CompactSpace Q] [T2Space B] (φ : Q →* B) (c : Continuous φ) (s : Function.Surjective φ) (f : Q →* D) (d : Continuous f) (k : φ.ker ≤ f.ker) : ∃ t : B →* D, Continuous t ∧ ∀ a, t (φ a) = f a :=
  have e := φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨f, k⟩
  ⟨_, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (d.congr fun a => (e a).symm), e⟩
omit [Fact p.Prime] in
theorem freeP_top_quotient_of_freeQuotient {K : Subgroup B} [K.Normal] (h : IsFreeProPQuotient p K) : IsFreeProP p (⊤ : Subgroup (B ⧸ K)) := by
  obtain ⟨n, x, h⟩ := h
  refine ⟨n, fun i => ⟨x i, trivial⟩, fun P _ _ g α => ?_⟩
  obtain ⟨t, ⟨a, b, c⟩, u⟩ := h P g α
  let j : B →* (⊤ : Subgroup (B ⧸ K)) := (QuotientGroup.mk' K).codRestrict _ fun _ => trivial
  refine ⟨(QuotientGroup.lift K t b).comp (Subgroup.subtype _), ⟨IsLocallyConstant.comp_continuous (g := QuotientGroup.lift K t b) (fun s => (QuotientGroup.isQuotientMap_mk K).isOpen_preimage.1 (a s)) continuous_subtype_val, congrFun c⟩,
    fun t' ⟨a', c'⟩ => MonoidHom.ext fun ⟨y, _⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  exact DFunLike.congr_fun (u (t'.comp j) ⟨a'.comp_continuous (QuotientGroup.continuous_mk.subtype_mk _), fun z m => (congrArg t' (Subtype.ext ((QuotientGroup.eq_one_iff z).2 m))).trans t'.map_one, funext c'⟩) y
variable [IsTopologicalGroup B] {O O' H : Subgroup Q} {φ : O →* B} (s : Function.Surjective φ) {N : Subgroup B} (e : ∀ y : O, y.1 ∈ O' ↔ φ y ∈ N) (o : IsOpen (N : Set B))
include s e o
omit [TopologicalSpace Q] in
theorem transfer_on_core_eq_sum_conjugates [N.FiniteIndex] {m : N →* Multiplicative ℤ_[p]} (c : Continuous m) {l : Q → ℤ_[p]} (h : ∀ (y : O) a, l y = (m ⟨φ y, a⟩).toAdd) (z : O) (k : ∀ y ∈ O, y⁻¹ * z * y ∈ O') :
    (m.transfer (φ z)).toAdd = AbsoluteGrothendieck.SurfaceGroupFreeCover.cor O O' l z := by
  have r (x y : O) : QuotientGroup.leftRel (O'.subgroupOf O) x y ↔ QuotientGroup.leftRel N (φ x) (φ y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, ← e]; rfl
  let E : O ⧸ O'.subgroupOf O ≃ B ⧸ N := .ofBijective (Quotient.map' φ fun x y => (r x y).1) ⟨Quotient.ind' fun x => Quotient.ind' fun y a => Quotient.sound' ((r x y).2 (Quotient.exact' a)),
    Quotient.ind' fun y => (s y).elim fun x a => ⟨Quotient.mk'' x, a ▸ rfl⟩⟩
  let σ : Sc N := ⟨fun q => φ (E.symm q).out, fun q => (congrArg E (E.symm q).out_eq').trans (E.apply_symm_apply q)⟩
  have g := gc_of o c σ
  rw [g.1.tr g.2, ← finsum_comp_equiv E]
  refine finsum_congr fun q => ?_
  have a : φ (q.out⁻¹ * z * q.out) ∈ N := (e _).1 (k _ q.out.2)
  refine .trans (congrArg (fun x => (m x).toAdd) (Subtype.ext ?_)) (h _ a).symm
  have : (φ z)⁻¹ • E q = E q := by
    rw [inv_smul_eq_iff, ← q.out_eq']
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using a)
  simp only [ka, this, σ, E.symm_apply_apply, map_mul, map_inv]
omit s e o
variable [IsTopologicalGroup Q] [CompactSpace Q] [CompactSpace B] [T2Space B] (c : Continuous φ) (oO : IsOpen (O : Set Q)) (k : ∀ y : O, φ y = 1 ↔ y.1 ∈ H) (le : H ≤ O) {l : Q → ℤ_[p]} (h : IsZeroExtendedHom O l) {t : B →* Multiplicative ℤ_[p]} (ht : ∀ y : O, l y = (t (φ y)).toAdd)
include c oO k le in
omit [IsTopologicalGroup Q] [CompactSpace Q] [CompactSpace B] [T2Space B] [IsTopologicalGroup B] in
theorem exists_open_subgroup_preimage_of_isOpen {N : Subgroup B} (o : IsOpen (N : Set B)) : ∃ O' ≤ O, IsOpen (O' : Set Q) ∧ H ≤ O' ∧ ∀ y : O, y.1 ∈ O' ↔ φ y ∈ N :=
  ⟨(N.comap φ).map O.subtype, map_subtype_le _, oO.isOpenMap_subtype_val _ (o.preimage c), fun y m => ⟨⟨y, le m⟩, (congrArg (· ∈ N) ((k ⟨y, le m⟩).2 m)).mpr (one_mem N), rfl⟩, fun _ => mem_map_iff_mem Subtype.val_injective⟩
include s c oO k in
omit [CompactSpace B] [IsTopologicalGroup B] in
theorem exists_open_subgroup_image_of_le (o : IsOpen (O' : Set Q)) (l : H ≤ O') : ∃ N : Subgroup B, IsOpen (N : Set B) ∧ ∀ y : O, y.1 ∈ O' ↔ φ y ∈ N := by
  have e (y : O) : y.1 ∈ O' ↔ φ y ∈ (O'.subgroupOf O).map φ := ⟨fun m => ⟨y, m, rfl⟩, fun ⟨x, m, a⟩ => by
    simpa using O'.mul_mem (x := x) m (l ((k (x⁻¹ * y)).1 (by rw [map_mul, map_inv, a, inv_mul_cancel])))⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  exact ⟨_, (c.isClosedMap.isQuotientMap c s).isOpen_preimage.1 ((congrArg IsOpen (Set.ext e)).mp (o.preimage continuous_subtype_val)), e⟩
include s c oO k le h ht
theorem nm_iff_universalNorm_bot : IsUniversalNormForm H O l ↔ IsUniversalNormHom ⊥ t := by
  refine ⟨fun n N _ o _ => ?_, fun u O' l' o' lH => ?_⟩
  · obtain ⟨O', l', o', lH, e⟩ := exists_open_subgroup_preimage_of_isOpen c oO k le o
    obtain ⟨l₁, ⟨-, a, b⟩, z⟩ := n O' l' o' lH
    have : CompactSpace O' := isCompact_iff_compactSpace.1 (O'.isClosed_of_isOpen o').isCompact
    obtain ⟨m, cm, hm⟩ := exists_continuous_factor_of_ker_le₂ ((φ.comp (inclusion l')).codRestrict N fun y => (e _).1 y.2) ((c.comp (continuous_inclusion l')).subtype_mk _) (fun ⟨y, m⟩ => by
      obtain ⟨y, rfl⟩ := s y
      exact ⟨⟨y, (e y).2 m⟩, rfl⟩) (.mk' (fun y => ofAdd (l₁ y)) fun x y => a.2.2 _ x.2 _ y.2) (a.1.comp continuous_subtype_val) fun y m => z _ ((k (inclusion l' y)).1 (congrArg Subtype.val m))
    refine ⟨m, cm, by simp, MonoidHom.ext (s.forall.2 fun y => toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 N.normalCore.index_ne_zero_of_finite) ?_))⟩
    have w : ∀ x ∈ O, x⁻¹ * (y ^ N.normalCore.index : O) * x ∈ O' := fun x i => (e (⟨x, i⟩⁻¹ * y ^ _ * ⟨x, i⟩)).2 (by simpa using N.normalCore.pow_index_mem (φ y) (φ ⟨x, i⟩)⁻¹)
    have := ((ht _).symm.trans (b _ w)).trans (transfer_on_core_eq_sum_conjugates s e o cm (fun y i => (congrArg toAdd (hm ⟨y, (e y).2 i⟩)).symm) _ w).symm
    simpa only [map_pow, toAdd_pow, nsmul_eq_mul] using this
  obtain ⟨N, o, e⟩ := exists_open_subgroup_image_of_le s c oO k o' lH
  have : N.FiniteIndex := @finiteIndex_of_finite_quotient _ _ _ (quotient_finite_of_isOpen _ o)
  obtain ⟨m, cm, -, rfl⟩ := u _ o bot_le
  obtain ⟨l₁, a, b⟩ := IR.exists_extension_of_additive_on_open o' (fun y => (m ⟨φ (inclusion l' y), (e _).1 y.2⟩).toAdd) (cm.comp ((c.comp (continuous_inclusion l')).subtype_mk _)) fun x y => by
    rw [← toAdd_mul, ← map_mul]; exact congrArg (fun x => (m x).toAdd) (Subtype.ext (by simp))
  refine ⟨l₁, ⟨h, a, fun z w => ?_⟩, fun y i => (b ⟨y, lH i⟩).trans ((congrArg (fun x => (m x).toAdd) (Subtype.ext ((k ⟨y, le i⟩).2 i))).trans (congrArg toAdd m.map_one))⟩
  have i : z ∈ O := l' (by simpa using w 1 (one_mem _))
  exact (ht ⟨z, i⟩).trans (transfer_on_core_eq_sum_conjugates s e o cm (fun y j => b ⟨y, (e y).2 j⟩) ⟨z, i⟩ w)
omit s c oO k le h ht
theorem c.freeGroupTowers_of (q1 : Q1) (q2 : Q2) (q3 : Q3) : C.CanonicalFreeQuotient := by
  classical
  intro p _ Y H V cH oV no
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have d : Dense (Subgroup.closure ((Finset.univ.image (Sum.elim Y.a Y.b) : Finset Y.Q) : Set Y.Q) : Set Y.Q) := fun y => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (Subgroup.topologicalClosure _) (isClosed_topologicalClosure _)
    (fun i => le_topologicalClosure _ (subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y
  have := profinite_of_isClosed₃ (V.isClosed_of_isOpen oV)
  have := (normal_subgroupOf_iff_le_normalizer no.1).2 no.2
  have := profinite_quo (H.subgroupOf V) (cH.preimage continuous_subtype_val)
  let f {O} (h : O ≤ V) := (QuotientGroup.mk' (H.subgroupOf V)).comp (inclusion h)
  let K (O : Subgroup Y.Q) : Subgroup Y.Q := if h : O ≤ V then ((DetectingSubgroupsIntersection p (f h).range).comap (f h).rangeRestrict).map O.subtype else ⊥
  have hK {O} (h : O ≤ V) (y : O) : y.1 ∈ K O ↔ (f h).rangeRestrict y ∈ DetectingSubgroupsIntersection p (f h).range := by simp only [K, dif_pos h]; exact mem_map_iff_mem Subtype.val_injective
  have lK {O} (h : O ≤ V) : K O ≤ O := by simp only [K, dif_pos h]; exact map_subtype_le _
  have cf {O} (h : O ≤ V) : Continuous (f h) := QuotientGroup.continuous_mk.comp (continuous_inclusion h)
  have kf {O} (h : O ≤ V) (y : O) : (f h).rangeRestrict y = 1 ↔ y.1 ∈ H := Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  have tr {O O'} (h : O ≤ V) (l : O' ≤ O) {N : Subgroup (f h).range} (e : ∀ y : O, y.1 ∈ O' ↔ (f h).rangeRestrict y ∈ N) (av : ∀ {T}, AV T → T p (f (l.trans h)).range) (y : O) (m : y.1 ∈ K O') : ∃ a, (⟨(f h).rangeRestrict y, a⟩ : N) ∈ DetectingSubgroupsIntersection p N := by
    have r : (f (l.trans h)).range ≤ (f h).range := by rintro _ ⟨x, rfl⟩; exact ⟨inclusion l x, rfl⟩
    obtain rfl : N = (f (l.trans h)).range.subgroupOf (f h).range := Subgroup.ext ((f h).rangeRestrict_surjective.forall.2 fun x => (e x).symm.trans ⟨fun m => ⟨⟨x, m⟩, rfl⟩, fun ⟨z, a⟩ =>
      (e x).2 ((show (f h).rangeRestrict (inclusion l z) = _ from Subtype.ext a) ▸ (e (inclusion l z)).1 z.2)⟩)
    exact ⟨_, (av q1).2.2.2.2.2 _ ⟨(subgroupOfEquivOfLe r).symm, (continuous_subtype_val.subtype_mk _).subtype_mk _, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ _ ((hK (l.trans h) ⟨y, lK (l.trans h) m⟩).1 m)⟩
  have pf {O} (h : O ≤ V) (o : IsOpen (O : Set Y.Q)) : MeasureValuedCocycles.Pf (f h).range := have := profinite_of_isClosed₃ (O.isClosed_of_isOpen o); profinite_of_isClosed₃ (isCompact_range (cf h)).isClosed
  have av {O} (h : O ≤ V) (o : IsOpen (O : Set Y.Q)) {T} (a : AV T) : T p (f h).range := by
    have := pf h o
    obtain ⟨t, b⟩ := fg_sub d o
    obtain ⟨u, w, x⟩ := proP_finitelyGenerated_of_surjective (pro_sub (proP_surfaceGroup Y) O) b (f h).rangeRestrict ((cf h).subtype_mk _) (f h).rangeRestrict_surjective
    exact a p _ w u x
  refine ⟨K, fun O h o lH => ?_⟩
  have := pf h o
  have := profinite_of_isClosed₃ (O.isClosed_of_isOpen o)
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := av h o q1
  have c : Continuous (f h).rangeRestrict := (cf h).subtype_mk _
  have s := (f h).rangeRestrict_surjective
  have hH : H ≤ K O := fun y m => (hK h ⟨y, lH m⟩).2 ((kf h ⟨y, lH m⟩).2 m ▸ one_mem _)
  have ds {l : Y.Q → ℤ_[p]} (a : IsZeroExtendedHom O l) (z : ∀ y ∈ H, l y = 0) : ∃ t : (f h).range →* Multiplicative ℤ_[p], Continuous t ∧ ∀ y : O, l y = (t ((f h).rangeRestrict y)).toAdd :=
    (exists_continuous_factor_of_ker_le₂ _ c s (.mk' (fun y => ofAdd (l y)) fun x y => a.2.2 _ x.2 _ y.2) (a.1.comp continuous_subtype_val) fun y m => z _ ((kf h y).1 m)).imp fun _ b => ⟨b.1, fun y => (congrArg toAdd (b.2 y)).symm⟩
  refine ⟨hH, ?_, fun k ck ke kH y m => ?_, fun O' l o' lH' y m => ?_, fun l a => ⟨(em (IsUniversalNormForm H O l)).imp_left fun n => ?_, fun z => ?_⟩⟩
  · have := profinite_quo _ a1
    exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, (QuotientGroup.mk' _).comp (f h).rangeRestrict, ⟨QuotientGroup.continuous_mk.comp c, (QuotientGroup.mk'_surjective _).comp s,
      fun y => (QuotientGroup.eq_one_iff _).trans (hK h y).symm⟩, lK h, freeP_top_quotient_of_freeQuotient a3⟩
  · let r : O →* O := (k.toMonoidHom.comp O.subtype).codRestrict O fun y => (ke.2 y).2 y.2
    obtain ⟨t, ct, ht⟩ := exists_continuous_factor_of_ker_le₂ _ c s ((f h).rangeRestrict.comp r) (c.comp ((ck.comp continuous_subtype_val).subtype_mk _)) fun y m => (kf h _).2 ((kH y).2 ((kf h y).1 m))
    let e := MulEquiv.ofBijective t ⟨(injective_iff_map_eq_one t).2 (s.forall.2 fun y m => (kf h y).2 ((kH y).1 ((kf h (r y)).1 ((ht y).symm.trans m)))),
      s.forall.2 fun y => ⟨_, (ht ⟨k⁻¹ y, (ke.inv.2 y).2 y.2⟩).trans (congrArg (f h).rangeRestrict (Subtype.ext (k.apply_symm_apply y)))⟩⟩
    exact (hK h (r ⟨y, lK h m⟩)).2 ((ht ⟨y, lK h m⟩).subst (motive := (· ∈ DetectingSubgroupsIntersection p (f h).range)) (a6 _ ⟨e, ct, ct.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩ _ ((hK h ⟨y, lK h m⟩).1 m)))
  · obtain ⟨N, oN, e⟩ := exists_open_subgroup_image_of_le s c o (kf h) o' lH'
    obtain ⟨_, b⟩ := tr h l e (av _ o') ⟨y, l (lK (l.trans h) m)⟩ m
    exact (hK h ⟨y, l (lK (l.trans h) m)⟩).2 (a5 _ oN b)
  · obtain ⟨l', ⟨-, -, b⟩, z⟩ := n O le_rfl o lH
    obtain ⟨t, -, ht⟩ := ds a fun y m => (b y fun x i => mul_mem (mul_mem (inv_mem i) (lH m)) i).trans (finsum_eq_zero_of_forall_eq_zero fun q => z _ ((mem_normalizer_iff''.1 (no.2 (h q.out.2)) y).1 m))
    obtain ⟨W₀, w⟩ := av h o q2
    obtain ⟨W, oW, nW, lW⟩ := exists_open_normal_subset₂ W₀.isOpen W₀.one_mem
    obtain ⟨O', l', o', lH', e⟩ := exists_open_subgroup_preimage_of_isOpen c o (kf h) lH oW
    refine ⟨O', l', o', lH', fun y m => ?_⟩
    obtain ⟨_, b⟩ := tr h l' e (av _ o') ⟨y, l' (lK (l'.trans h) m)⟩ m
    exact (ht ⟨y, l' (lK (l'.trans h) m)⟩).trans (congrArg toAdd (w W lW oW nW t ((nm_iff_universalNorm_bot s c o (kf h) lH a ht).1 n) _ b))
  obtain ⟨t, ct, ht⟩ := ds a fun y m => z y (hH m)
  exact (nm_iff_universalNorm_bot s c o (kf h) lH a ht).2 (av h o q3 t ct (s.forall.2 fun y m => (ht y).symm.trans (z _ ((hK h y).2 m))))
end ProPGrothendieck.SO.V
