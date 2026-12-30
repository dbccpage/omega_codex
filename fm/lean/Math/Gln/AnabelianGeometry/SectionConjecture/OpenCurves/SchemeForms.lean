import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.RationalPlaces
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.CuspsAndCentre

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂ IsLocalRing
open scoped Pointwise

variable {K : Type} [Field K] {U X : Over (Spec (.of K))}

theorem mem_decompositionSubgroup {F E : Type} [Field F] [Field E] [Algebra F E] (w : ValuationSubring E) (g : E ≃ₐ[F] E) :
    g ∈ w.decompositionSubgroup F ↔ Carries g w w := by
  change g • w = w ↔ _
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · conv_lhs => rw [← h]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    exact iff_of_eq (congrArg (· ∈ w) (g.apply_symm_apply x))

theorem carries_comap_iff {F E : Type} [Field F] [Field E] [Algebra F E] [Normal F E] (N : IntermediateField F E) [Normal F N]
    (w : ValuationSubring E) (r : N ≃ₐ[F] N) : Carries r (w.comap (algebraMap N E)) (w.comap (algebraMap N E)) ↔
      ∃ g ∈ w.decompositionSubgroup F, r = g.restrictNormal N := by
  constructor
  · intro h
    have : Normal N E := Normal.tower_top_of_normal F N E
    obtain ⟨d, hd⟩ := exists_carries (F := N) (w := push (r.liftNormal E) w) (w' := w) (by
      ext x
      obtain ⟨x, rfl⟩ := r.surjective x
      rw [h, ValuationSubring.mem_comap, ← r.liftNormal_commutes E, carries_push]
      rfl)
    refine ⟨d.restrictScalars F * r.liftNormal E, (mem_decompositionSubgroup _ _).2 fun x => (hd _).trans (carries_push _ _ x),
      AlgEquiv.ext fun x => (algebraMap N E).injective ?_⟩
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.mul_apply, r.liftNormal_commutes E]
    exact (d.commutes _).symm
  · rintro ⟨g, hg, rfl⟩ x
    rw [ValuationSubring.mem_comap, AlgEquiv.restrictNormal_commutes]
    exact (mem_decompositionSubgroup _ _).1 hg _

variable [CharZero K]

section
variable [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U.hom] [IsIntegral U.left] {S : Set (ValuationSubring (Fld U))}
  {ξ : GeomPoint U}

theorem exists_iso (hS : (gen U).Cusps S) : ∃ q : fib ((gen U).ext (unr K (Fld U) S)) ≅ genericFibre U,
    ∀ (p : genericFibre U ≅ fibre ξ) (g : Gal (Fld U)) (γ : EtaleFundamentalGroup ξ), IsImage p g γ ↔
      γ = (q ≪≫ p).symm ≪≫ galAut _ (gen U).η (g.restrictNormal (unr K (Fld U) S)) ≪≫ (q ≪≫ p) := by
  have := isIso_of_bijective _ fun Y => ⟨fibMap_injective_of_local _ _ Y, (gen U).split hS Y⟩
  let q : fib ((gen U).ext (unr K (Fld U) S)) ≅ fib ((gen U).ext (AlgebraicClosure (Fld U))) := @asIso _ _ _ _ _ this
  have hq (g : Gal (Fld U)) (Y : Cover U) (y : (fib ((gen U).ext (AlgebraicClosure (Fld U)))).obj Y) :
      lft (q.hom.app Y ((galAut _ (gen U).η (g.restrictNormal (unr K (Fld U) S))).hom.app Y (q.inv.app Y y))) = spec g ≫ lft y := by
    conv_rhs => rw [← hom_inv q y]
    change sp _ ≫ sp _ ≫ lft (q.inv.app Y y) = sp _ ≫ sp _ ≫ lft (q.inv.app Y y)
    rw [specMap_comp_assoc₂, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext fun x => AlgEquiv.restrictNormal_commutes g _ x
  refine ⟨q, fun p g γ => ⟨fun h => iso_ext fun Y y => ?_, ?_⟩⟩
  · conv_lhs => rw [← hom_inv p y]
    exact h Y _ _ (hq g Y _)
  · rintro rfl Y y y' e
    change p.hom.app Y (q.hom.app Y ((galAut _ (gen U).η _).hom.app Y (q.inv.app Y (p.inv.app Y (p.hom.app Y y))))) = _
    rw [inv_hom]
    exact congrArg (p.hom.app Y) (fibre_point_ext ((hq g Y y).trans e.symm))

theorem isDecomposition_iff (j : U ⟶ X) (hF : IsCurve K (Fld U)) (hS : (gen U).Cusps S)
    (p₀ : fib ((gen U).ext (unr K (Fld U) S)) ≅ fibre ξ) (e : FundamentalGroupOutside K (Fld U) S ≃ₜ* EtaleFundamentalGroup ξ)
    (he : ∀ g, e g = p₀.symm ≪≫ galAut _ (gen U).η g ≪≫ p₀) (z : X.left) (D : Subgroup (EtaleFundamentalGroup ξ)) :
    IsDecomposition j z D ↔ ∃ w : ValuationSubring (unr K (Fld U) S),
      IsCentre (generic U ≫ j.left) (w.comap (algebraMap (Fld U) _)) z ∧ ∀ g, e g ∈ D ↔ Carries g w w := by
  obtain ⟨q, hq⟩ := exists_iso (ξ := ξ) hS
  have hc (W : ValuationSubring (AlgebraicClosure (Fld U))) : IsCentre (genericBar U ≫ j.left) W z ↔ IsCentre (generic U ≫ j.left)
      ((W.comap (algebraMap (unr K (Fld U) S) _)).comap (algebraMap (Fld U) _)) z := by
    rw [genericBar, Category.assoc]
    exact isCentre_comap _ _ _ _
  constructor
  · rintro ⟨p, W, hW, hD⟩
    obtain ⟨δ, hδ⟩ := (gen U).galAut_surjective hF hS ((q ≪≫ p) ≪≫ p₀.symm)
    have h1 (r : FundamentalGroupOutside K (Fld U) S) : (q ≪≫ p).symm ≪≫ galAut _ (gen U).η r ≪≫ (q ≪≫ p) = e (δ * r * δ⁻¹) := by
      rw [he, map_mul, map_mul, map_inv, hδ]
      generalize q ≪≫ p = p'
      refine iso_ext fun Y y => ?_
      change _ = p₀.hom.app Y (p₀.inv.app Y (p'.hom.app Y ((galAut _ (gen U).η r).hom.app Y (p'.inv.app Y (p₀.hom.app Y (p₀.inv.app Y y))))))
      rw [hom_inv, hom_inv]
      rfl
    have h2 := carries_push δ (W.comap (algebraMap (unr K (Fld U) S) _))
    refine ⟨_, SurfaceGroups₃.Carries.comap_eq h2 ▸ (hc W).1 hW, fun g => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, g = δ * r * δ⁻¹ := ⟨δ⁻¹ * g * δ, by group⟩
    refine Iff.trans ?_ ((SurfaceGroups₃.conj_mem_stab h2 r).trans (carries_comap_iff _ W r)).symm
    simp only [hD, hq, h1, EmbeddingLike.apply_eq_iff_eq, mul_left_inj, mul_right_inj]
  · rintro ⟨w, hw, hD⟩
    obtain ⟨W, rfl⟩ := exists_comap_eq (E := AlgebraicClosure (Fld U)) w
    refine ⟨q.symm ≪≫ p₀, W, (hc W).2 hw, fun γ => ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective γ
    simp only [hD, carries_comap_iff, hq, Iso.self_symm_id_assoc, ← he, EmbeddingLike.apply_eq_iff_eq]
end

section
variable (j : U ⟶ X) [IsProper X.hom] [IsOpenImmersion j.left] [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U.hom]
  [IsIntegral U.left] (G : Generic X (Fld U)) (hη : G.η = generic U ≫ j.left) (hF : IsCurve K (Fld U))
  {S : Set (ValuationSubring (Fld U))} (hS : (gen U).Cusps S) (H : FixesIn K (Fld U) (unr K (Fld U) S)) {ξ : GeomPoint U}
include hη hF hS

omit [IsOpenImmersion j.left] [IsProper X.hom] in
theorem exists_galoisGroup_equiv_sections (ξ : GeomPoint U) : ∃ (ι : AlgebraicClosure K →ₐ[K] unr K (Fld U) S) (e : FundamentalGroupOutside K (Fld U) S ≃ₜ* EtaleFundamentalGroup ξ),
    (∀ g σ, Above (e g) σ ↔ pr (Fld U) ι g = σ) ∧
    (∀ z D, IsDecomposition j z D ↔ ∃ w : ValuationSubring (unr K (Fld U) S),
      IsCentre G.η (w.comap (algebraMap (Fld U) _)) z ∧ ∀ g, e g ∈ D ↔ Carries g w w) ∧
    (∀ (s : Section ξ) z, s.IsInDecompositionGroupAt j z ↔ ∃ w : ValuationSubring (unr K (Fld U) S),
      IsCentre G.η (w.comap (algebraMap (Fld U) _)) z ∧ ∀ σ, Carries (e.symm (s.toHom σ)) w w) ∧
    ∀ (s : Section ξ) (x : RatPoint U), s.IsSectionOfPoint x ↔ ∃ w, Lies (gen U) hF ι w x.geometricPoint₂ ∧ ∀ σ, Carries (e.symm (s.toHom σ)) w w := by
  obtain ⟨ι⟩ := nonempty_ι (k := K) (F := Fld U) S
  obtain ⟨w, h⟩ := exists_lies (gen U) hF ι hS ξ
  obtain ⟨e, he⟩ := (gen U).exists_equiv hF hS h.path
  have hd := hη ▸ isDecomposition_iff j hF hS h.path e he
  refine ⟨ι, e, fun g σ => he g ▸ h.above_iff h g σ, hd, fun s z => ⟨?_, ?_⟩,
    fun s => isOf_iff h s _ fun σ => (e.apply_symm_apply _).symm.trans (he _)⟩
  · rintro ⟨D, hD, hs⟩
    obtain ⟨v, hv, hv'⟩ := (hd z D).1 hD
    exact ⟨v, hv, fun σ => (hv' _).1 ((e.apply_symm_apply _).symm ▸ hs σ)⟩
  · rintro ⟨v, hv, hv'⟩
    refine ⟨(stab (Fld U) v).comap e.symm.toMulEquiv.toMonoidHom, (hd _ _).2 ⟨v, hv, fun g => ?_⟩, hv'⟩
    change Carries (e.symm (e g)) v v ↔ _
    rw [e.symm_apply_apply]

theorem isAt_iff_isOf (s : Section ξ) (x : RatPoint U) : s.IsInDecompositionGroupAt j (j.left x.point) ↔ s.IsSectionOfPoint x := by
  obtain ⟨ι, e, h1, -, h3, h4⟩ := exists_galoisGroup_equiv_sections j G hη hF hS ξ
  rw [h3, h4]
  refine exists_congr fun w => and_congr_left fun hw => ⟨fun h => ?_, fun h => ?_⟩
  · have hp := (isPlace_comap_iff w).1 (G.isPlace_of_isClosed hF h (point_comp j x ▸ isClosed_point _))
    rw [hη, isCentre_open] at h
    obtain ⟨c, hc, -⟩ := (isCentre_comap _ _ _ _).2 h
    obtain ⟨ξ', h'⟩ := exists_geomPoint (gen U) hF ι hS hp hc
    obtain ⟨x', rfl⟩ := h'.exists_ratPoint fun σ => ⟨_, (h1 _ _).1 ((e.apply_symm_apply _).symm ▸ s.above σ), hw σ⟩
    rwa [point_injective ((isCentre_unique h h'.isCentre).trans (point_eq x').symm)]
  · rw [hη, isCentre_open, point_eq]
    exact h.isCentre

omit [IsOpenImmersion j.left] in
theorem exists_isAt (hs : Split) (ξ : GeomPoint U) (x : RatPoint X) : ∃ s : Section ξ, s.IsInDecompositionGroupAt j x.point := by
  obtain ⟨ι, e, h1, -, h3, -⟩ := exists_galoisGroup_equiv_sections j G hη hF hS ξ
  obtain ⟨v, hv, hr, hc⟩ := G.exists_rational hF x
  obtain ⟨w, rfl⟩ := exists_comap_eq (E := unr K (Fld U) S) v
  obtain ⟨t, ht, ht'⟩ := hs K (Fld U) _ ι w hF ((isPlace_comap_iff w).1 hv) hr
  refine ⟨⟨(e : FundamentalGroupOutside K (Fld U) S →ₜ* EtaleFundamentalGroup ξ).comp t, fun σ => (h1 _ _).2 ((constantProjection_eq_iff ι _ _).2 (ht σ))⟩, (h3 _ _).2 ⟨w, hc, fun σ => ?_⟩⟩
  change Carries (e.symm (e (t σ))) w w
  rw [e.symm_apply_apply]
  exact ht' σ

omit [IsOpenImmersion j.left] in
theorem isClosed_of_not_mem {s : Section ξ} {z : X.left} (h : s.IsInDecompositionGroupAt j z) (hz : z ∉ Set.range j.left) : IsClosed {z} := by
  obtain ⟨ι, e, h1, -, h3, -⟩ := exists_galoisGroup_equiv_sections j G hη hF hS ξ
  obtain ⟨w, hw, hw'⟩ := (h3 _ _).1 h
  have hp := G.isPlace_of_ne hw fun e => hz ⟨generic U (closedPoint _), (Scheme.Hom.comp_apply _ _ _).symm.trans (hη ▸ e)⟩
  obtain ⟨x, rfl⟩ := G.exists_point hw (isRational_of_onto hF ι ((isPlace_comap_iff w).1 hp)
    fun σ => ⟨_, (h1 _ _).1 ((e.apply_symm_apply _).symm ▸ s.above σ), hw' σ⟩)
  exact isClosed_point x

include H
omit [IsOpenImmersion j.left] in
theorem exists_decomposition (s : Section ξ) : ∃ (x : RatPoint X) (D : Subgroup (EtaleFundamentalGroup ξ)), ∀ (z : X.left) (D' : Subgroup (EtaleFundamentalGroup ξ)),
    (IsClosed {z} ∧ IsDecomposition j z D' ∧ ∀ σ, s.toHom σ ∈ D') ↔ z = x.point ∧ D' = D := by
  obtain ⟨ι, e, h1, h2, -, -⟩ := exists_galoisGroup_equiv_sections j G hη hF hS ξ
  obtain ⟨w, hr, hw⟩ := H ι ((e.symm : EtaleFundamentalGroup ξ →ₜ* FundamentalGroupOutside K (Fld U) S).comp s.toHom)
    fun σ => (constantProjection_eq_iff ι _ _).1 ((h1 _ _).1 ((e.apply_symm_apply _).symm ▸ s.above σ))
  obtain ⟨hp, hf⟩ := (hw w).2 rfl
  obtain ⟨c, hc⟩ := (existsUnique_centre G.overK _ ((isPlace_comap_iff (F := Fld U) w).2 hp).mem).exists
  obtain ⟨x, hx⟩ := G.exists_point ⟨c, hc, rfl⟩ hr
  have hD (g) : e g ∈ (stab (Fld U) w).comap e.symm.toMulEquiv.toMonoidHom ↔ Carries g w w := by
    change Carries (e.symm (e g)) w w ↔ _
    rw [e.symm_apply_apply]
  refine ⟨x, _, fun z D' => ⟨fun ⟨hz, h, hs⟩ => ?_, fun ⟨hz, h⟩ => ⟨hz ▸ isClosed_point x,
    h ▸ (h2 _ _).2 ⟨w, ⟨c, hc, (hz.trans hx).symm⟩, hD⟩, h ▸ hf⟩⟩⟩
  obtain ⟨w', h3, h4⟩ := (h2 _ _).1 h
  obtain rfl := (hw w').1 ⟨(isPlace_comap_iff w').1 (G.isPlace_of_isClosed hF h3 hz),
    fun σ => (h4 _).1 ((e.apply_symm_apply _).symm ▸ hs σ)⟩
  refine ⟨isCentre_unique h3 ⟨c, hc, hx.symm⟩, Subgroup.ext fun γ => ?_⟩
  obtain ⟨g, rfl⟩ := e.surjective γ
  rw [h4, hD]

theorem dichotomy (s : Section ξ) :
    ((∃! x : RatPoint U, s.IsSectionOfPoint x) ∧ ¬ s.IsCuspidal j) ∨ ((∃! c : RatCusp j, s.IsInDecompositionGroupAt j c.1.point) ∧ ∀ x : RatPoint U, ¬ s.IsSectionOfPoint x) := by
  obtain ⟨x, D, h⟩ := exists_decomposition j G hη hF hS H s
  have h1 : s.IsInDecompositionGroupAt j x.point := ⟨D, ((h _ _).2 ⟨rfl, rfl⟩).2⟩
  have h2 {z} (hz : IsClosed {z}) : s.IsInDecompositionGroupAt j z → z = x.point := fun ⟨D', hD⟩ => ((h z D').1 ⟨hz, hD⟩).1
  have h3 (y : RatPoint U) (hy : s.IsSectionOfPoint y) : j.left y.point = x.point :=
    h2 (point_comp j y ▸ isClosed_point _) ((isAt_iff_isOf j G hη hF hS s y).2 hy)
  by_cases hx : x.point ∈ Set.range j.left
  · have hr : Set.range (rp x) ⊆ Set.range j.left := by
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim (α := PrimeSpectrum K) a (closedPoint K)]
    have e := IsOpenImmersion.lift_fac j.left (rp x) hr
    let y : RatPoint U := Over.homMk (IsOpenImmersion.lift j.left (rp x) hr) (by
      change _ ≫ U.hom = 𝟙 _
      rw [← Over.w j, ← Category.assoc, e, ratPoint_comp_hom])
    have hy : j.left y.point = x.point := (point_comp j y).symm.trans (congrArg RatPoint.point (Over.OverMorphism.ext e))
    exact .inl ⟨⟨y, (isAt_iff_isOf j G hη hF hS s y).1 (hy ▸ h1),
      fun y' h' => point_injective (j.left.isOpenEmbedding.injective ((h3 y' h').trans hy.symm))⟩,
      fun ⟨z, hz, hz'⟩ => hz (h2 (isClosed_of_not_mem j G hη hF hS hz' hz) hz' ▸ hx)⟩
  · exact .inr ⟨⟨⟨x, hx⟩, h1, fun c hc => Subtype.ext (point_injective (h2 (isClosed_point _) hc))⟩, fun y hy => hx ⟨_, h3 y hy⟩⟩

theorem openConclusion (hs : Split) : OpenConclusion j where
  basePoint :=
    haveI : Smooth U.hom := SmoothOfRelativeDimension.smooth 1 U.hom
    nonempty_geomPoint
  projection ξ := by
    obtain ⟨ι, e, h1, -⟩ := exists_galoisGroup_equiv_sections j G hη hF hS ξ
    refine ⟨(pr _ ι).comp (e.symm : EtaleFundamentalGroup ξ →ₜ* FundamentalGroupOutside K (Fld U) S), (constantProjection_surjective hF ι).comp e.symm.surjective, fun γ σ => ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective γ
    change pr _ ι (e.symm (e g)) = σ ↔ _
    rw [e.symm_apply_apply, h1]
  equivalence := equivalence_conj
  decomposition _ := exists_decomposition j G hη hF hS H
  interior _ := isAt_iff_isOf j G hη hF hS
  dichotomy _ := dichotomy j G hη hF hS H
  bijection ξ := by
    have (x : RatPoint U) : ∃ s : Section ξ, s.IsSectionOfPoint x :=
      (exists_isAt j G hη hF hS hs ξ (x ≫ j)).imp fun s h => (isAt_iff_isOf j G hη hF hS s x).1 (point_comp j x ▸ h)
    choose f hf using this
    have key (x : RatPoint U) (s : Section ξ) : Quot.mk Section.IsGeometricallyConjugate (f x) = Quot.mk _ s ↔ s.IsSectionOfPoint x := by
      rw [Quot.eq, (equivalence_conj ξ).eqvGen_iff]
      exact ⟨isOf_conj (hf x), conj_of_isOf (hf x)⟩
    refine ⟨⟨fun x => Quot.mk _ (f x), fun x x' e => ?_⟩, key, fun s => (exists_congr fun x => key x s).trans ?_⟩
    · rcases dichotomy j G hη hF hS H (f x') with h | h
      exacts [h.1.unique ((key _ _).1 e) (hf x'), (h.2 x' (hf x')).elim]
    · rcases dichotomy j G hη hF hS H s with h | ⟨⟨c, hc, -⟩, h⟩
      exacts [iff_of_true h.1.exists h.2, iff_of_false (not_exists.2 h) (not_not.2 ⟨_, c.2, hc⟩)]
  cuspidal ξ c := exists_isAt j G hη hF hS hs ξ c.1
end

theorem openConjecture_of_openForm (H : OpenForm) (hs : Split) : OpenConjecture := fun K _ _ U X j _ _ _ _ _ hg => by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have := isIntegral_of_smooth (X := X)
  have := smooth_of_open j
  have := separated_of_open j
  obtain ⟨G, hη⟩ := exists_generic_open j
  have hS : (gen U).Cusps {v | ¬ ∃ c : Spec (.of v) ⟶ U.left, sp v.subtype ≫ c = (gen U).η} := fun _ _ => not_not
  refine openConclusion j G hη G.isCurve hS (H K _ _ G.isCurve (.inl (hg.trans_le ?_))) hs
  exact add_le_add (mul_le_mul_right G.genus_le 2) (cuspDegree_le G G.isCurve j (gen U) hη hS)

theorem birationalConjecture_of_birationalForm (H : BirationalForm) (hs : Split) : BirationalConjecture := fun K _ _ X _ _ _ _ ι => by
  have hF := (gen X).isCurve
  have : CharZero (Fld X) := charZero_of_injective_algebraMap (algebraMap K (Fld X)).injective
  have hc (w : ValuationSubring (AlgebraicClosure (Fld X))) (z : X.left) :
      IsCentre (genericBar X) w z ↔ IsCentre (gen X).η (w.comap (algebraMap (Fld X) _)) z := isCentre_comap _ _ _ _
  refine ⟨⟨pr _ ι, constantProjection_surjective hF ι, fun g a => (ι_pr ι g a).symm⟩, fun s => ?_, fun x => ?_⟩
  · obtain ⟨w, hr, hw⟩ := H K _ hF ι s.toHom s.above
    obtain ⟨hp, hf⟩ := (hw w).2 rfl
    obtain ⟨c, hc'⟩ := (existsUnique_centre (gen X).overK _ ((isPlace_comap_iff (F := Fld X) w).2 hp).mem).exists
    obtain ⟨x, hx⟩ := (gen X).exists_point ⟨c, hc', rfl⟩ hr
    refine ⟨x, w, fun z w' => ?_⟩
    simp only [hc, mem_decompositionSubgroup]
    refine ⟨fun ⟨hz, h, h'⟩ => ?_, ?_⟩
    · obtain rfl := (hw w').1 ⟨(isPlace_comap_iff w').1 ((gen X).isPlace_of_isClosed hF h hz), h'⟩
      exact ⟨isCentre_unique h ⟨c, hc', hx.symm⟩, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨isClosed_point x, ⟨c, hc', hx.symm⟩, hf⟩
  · obtain ⟨v, hv, hr, h⟩ := (gen X).exists_rational hF x
    obtain ⟨w, rfl⟩ := exists_comap_eq (E := AlgebraicClosure (Fld X)) v
    obtain ⟨t, ht, ht'⟩ := hs K (Fld X) _ ι w hF ((isPlace_comap_iff w).1 hv) hr
    exact ⟨⟨t, ht⟩, w, (hc _ _).2 h, fun σ => (mem_decompositionSubgroup _ _).2 (ht' σ)⟩

end SectionsAndComplements.SchemesToFields
