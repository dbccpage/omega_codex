import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.Statement
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldDefs
import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Main
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂ IsLocalRing

variable {K : Type} [Field K] {U X : Over (Spec (.of K))}

theorem generic_over [IsIntegral X.left] : generic X ≫ X.hom = sp (algebraMap K (Fld X)) := (Spec.map_preimage _).symm

variable (X) in
def gen [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left] : Generic X (Fld X) :=
  have hg : ∀ {V : X.left.Opens}, (V : Set X.left).Nonempty → genericPoint X.left ∈ V := fun {V} h =>
    ((genericPoint_spec X.left).mem_open_set_iff V.isOpen).2 (by simpa using h)
  have top_le : ∀ {V : X.left.Opens}, (V : Set X.left).Nonempty → ⊤ ≤ generic X ⁻¹ᵁ V := fun {V} h =>
    top_le_of_closedPoint _ (by
      have := hg h
      rwa [← Scheme.fromSpecStalk_closedPoint (x := genericPoint X.left)] at this)
  ⟨generic X, generic_over, top_le, isDedekindDomain_of_smooth, fun {V} hV h => by
    have : Nonempty V := h.to_subtype
    have e : ev (generic X) V (top_le h) = (X.left.germToFunctionField V).hom :=
      ev_unique hV _ (hV.fromSpecStalk_eq_fromSpecStalk (hg h))
    have h1 := functionField_isFractionRing_of_isAffineOpen X.left V hV
    change @IsFractionRing Γ(X.left, V) _ X.left.functionField _ (ev (generic X) V (top_le h)).toAlgebra
    rw [e]
    exact h1⟩

theorem smooth_of_open (j : U ⟶ X) [SmoothOfRelativeDimension 1 X.hom] [IsOpenImmersion j.left] :
    SmoothOfRelativeDimension 1 U.hom := by
  rw [← Over.w j]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j.left ≫ X.hom))

theorem separated_of_open (j : U ⟶ X) [IsSeparated X.hom] [IsOpenImmersion j.left] : IsSeparated U.hom := by
  rw [← Over.w j]
  infer_instance

theorem exists_generic_open (j : U ⟶ X) [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left] [IsOpenImmersion j.left]
    [IsIntegral U.left] : ∃ G : Generic X (Fld U), G.η = generic U ≫ j.left := by
  have h1 (x : X.left) (hx : x = genericPoint X.left) : ∃ e : Fld X ≃+* X.left.presheaf.stalk x,
      sp (e : Fld X →+* X.left.presheaf.stalk x) ≫ generic X = X.left.fromSpecStalk x := by
    subst hx
    exact ⟨RingEquiv.refl _, (congrArg (· ≫ generic X) (specMap_id₈ _)).trans (Category.id_comp _)⟩
  obtain ⟨e₁, he₁⟩ := h1 _ (genericPoint_eq_of_isOpenImmersion j.left)
  let e : Fld X ≃+* Fld U := e₁.trans (asIso (j.left.stalkMap (genericPoint U.left))).commRingCatIsoToRingEquiv
  have he : sp (e : Fld X →+* Fld U) ≫ (gen X).η = generic U ≫ j.left := by
    refine Eq.trans ?_ (Scheme.SpecMap_stalkMap_fromSpecStalk j.left)
    rw [← he₁, ← Category.assoc, ← Spec.map_comp]
    rfl
  have ho : (generic U ≫ j.left) ≫ X.hom = sp (algebraMap K (Fld U)) := by rw [Category.assoc, Over.w j, generic_over]
  have tl {V : X.left.Opens} (h : (V : Set X.left).Nonempty) : ⊤ ≤ (generic U ≫ j.left) ⁻¹ᵁ V :=
    he ▸ top_le_comp _ ((gen X).top_le h)
  refine ⟨⟨_, ho, tl, (gen X).dedekind, fun {V} hV h => ?_⟩, rfl⟩
  let := (evK (gen X).overK hV ((gen X).top_le h)).toAlgebra
  let := (evK ho hV (tl h)).toAlgebra
  have := (gen X).frac hV h
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (Fn X V)) (S := Fld X)
    { e with commutes' := fun a => congr($(ev_comp _ he hV ((gen X).top_le h) (tl h)) a).symm }

section centre
variable {E L : Type} [Field E] [Field L]

theorem isCentre_unique [IsSeparated X.hom] {η : Spec (.of E) ⟶ X.left} {w : ValuationSubring E} {z z' : X.left}
    (h : IsCentre η w z) (h' : IsCentre η w z') : z = z' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  rw [centre_unique w (hc.trans hc'.symm)]

theorem isCentre_comap {Z : Scheme.{0}} (i : L →+* E) (η : Spec (.of L) ⟶ Z) (w : ValuationSubring E) (z : Z) :
    IsCentre (sp i ≫ η) w z ↔ IsCentre η (w.comap i) z := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', h1, rfl⟩ := exists_descend i w hc
    exact ⟨c', h1, (specMap_closedPoint _ _).symm⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨sp (incl i w) ≫ c, (specMap_comp_assoc₂ _ _ _).trans (specMap_comp_assoc₂ (w.comap i).subtype i c).symm, specMap_closedPoint _ _⟩

theorem isCentre_open {Y Z : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (η : Spec (.of E) ⟶ Y) (w : ValuationSubring E) (y : Y) :
    IsCentre (η ≫ j) w (j y) ↔ IsCentre η w y := by
  constructor
  · rintro ⟨c, hc, h⟩
    have H : Set.range c ⊆ Set.range j := by
      rintro _ ⟨a, rfl⟩
      exact top_le_of_closedPoint c (U := j.opensRange) ⟨y, h.symm⟩ (Set.mem_univ a)
    have e := IsOpenImmersion.lift_fac j c H
    refine ⟨IsOpenImmersion.lift j c H, (cancel_mono j).1 (by rw [Category.assoc, e, hc]), j.isOpenEmbedding.injective ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (e.symm ▸ h)
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c ≫ j, (Category.assoc _ _ _).symm, Scheme.Hom.comp_apply _ _ _⟩
end centre

theorem point_eq (x : RatPoint X) : x.point = gp x.geometricPoint₂ (closedPoint _) := (specMap_closedPoint _ (rp x)).symm

theorem point_comp (j : U ⟶ X) (x : RatPoint U) : RatPoint.point (x ≫ j) = j.left x.point := Scheme.Hom.comp_apply _ _ _

theorem isClosed_point [IsSeparated X.hom] (x : RatPoint X) : IsClosed {x.point} := by
  have : IsClosedImmersion (rp x ≫ X.hom) := by rw [ratPoint_comp_hom]; infer_instance
  have : IsClosedImmersion (rp x) := IsClosedImmersion.of_comp (rp x) X.hom
  convert (rp x).isClosedEmbedding.isClosed_range
  refine Set.ext fun z => ⟨fun h => ⟨closedPoint K, h.symm⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact congrArg (rp x) (Subsingleton.elim (α := PrimeSpectrum K) _ _)

theorem point_injective {x x' : RatPoint X} (h : x.point = x'.point) : x = x' := by
  obtain ⟨V, hV, -, h1⟩ := exists_affine (rp x)
  have h2 : ⊤ ≤ rp x' ⁻¹ᵁ V := top_le_of_closedPoint _ (show x'.point ∈ V from h ▸ h1 (Set.mem_univ (closedPoint K)))
  have e := comap_ev_eq (rp x) (rp x') hV h1 h2 h
  have o (y : RatPoint X) : rp y ≫ X.hom = sp (algebraMap K K) := (ratPoint_comp_hom y).trans (specMap_id₈ K).symm
  refine Over.OverMorphism.ext ((specMap_ev_comp_fromSpec (rp x) hV h1).symm.trans (Eq.trans ?_ (specMap_ev_comp_fromSpec (rp x') hV h2)))
  congr 2
  refine RingHom.ext fun a : Fn X V => ?_
  change evK (o x) hV h1 a = evK (o x') hV h2 a
  have h3 : a - algebraMap K (Fn X V) (evK (o x) hV h1 a) ∈ (maximalIdeal K).comap (evK (o x) hV h1 : Fn X V →+* K) := by
    simp [Ideal.mem_comap]
  have h4 : a - algebraMap K (Fn X V) (evK (o x) hV h1 a) ∈ (maximalIdeal K).comap (evK (o x') hV h2 : Fn X V →+* K) := e.le h3
  rw [maximalIdeal_eq_bot] at h4
  exact (sub_eq_zero.1 (by simpa [Ideal.mem_comap] using h4)).symm

variable {F : Type} [Field F] [Algebra K F] (G : Generic X F) {v v' : ValuationSubring F} {z : X.left}

theorem Generic.centre_over {c : Spec (.of v) ⟶ X.left} (hc : sp v.subtype ≫ c = G.η) :
    ∃ χ : K →+* v, sp χ = c ≫ X.hom ∧ ∀ a, (χ a : F) = algebraMap K F a := by
  obtain ⟨χ, hχ⟩ := exists_specMap_eq₃ (c ≫ X.hom)
  have e : v.subtype.comp χ = algebraMap K _ := specMap_injective₁₂ (by rw [← sp_comp, hχ, ← Category.assoc, hc, G.overK])
  exact ⟨χ, hχ, fun a => congr($e a)⟩

theorem Generic.eq_of_isCentre (h : IsCentre G.η v z) (h' : IsCentre G.η v' z) : v = v' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', e⟩ := h'
  obtain ⟨V, hV, hne, h1⟩ := exists_affine c
  have h2 : ⊤ ≤ c' ⁻¹ᵁ V := top_le_of_closedPoint _ (e ▸ h1 (Set.mem_univ (closedPoint v)))
  let := (evK G.overK hV (G.top_le hne)).toAlgebra
  have := G.frac hV hne
  have := G.dedekind hV hne
  have a1 (b : Fn X V) : (ev c V h1 b : F) = algebraMap (Fn X V) F b := congr($(ev_comp _ hc hV h1 (G.top_le hne)) b).symm
  have a2 (b : Fn X V) : (ev c' V h2 b : F) = algebraMap (Fn X V) F b := congr($(ev_comp _ hc' hV h2 (G.top_le hne)) b).symm
  have e' := comap_ev_eq c c' hV h1 h2 e.symm
  exact le_antisymm (valuationSubring_le_of_centre (B := Fn X V) _ _ a1 a2 e')
    (valuationSubring_le_of_centre (B := Fn X V) _ _ a2 a1 e'.symm)

theorem Generic.isPlace_of_ne (h : IsCentre G.η v z) (hz : G.η (closedPoint F) ≠ z) : IsPlace K v := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨?_, fun a => let ⟨χ, _, hχ⟩ := G.centre_over hc; hχ a ▸ (χ a).2⟩
  rintro rfl
  have : IsLocalHom (⊤ : ValuationSubring F).subtype :=
    ⟨fun a ha => .of_mul_eq_one ⟨a.1⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ ha.ne_zero))⟩
  exact hz (hc ▸ specMap_closedPoint _ c)

theorem Generic.exists_point (h : IsCentre G.η v z) (hv : IsRational K v) : ∃ x : RatPoint X, x.point = z := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨χ, hχ, hχ'⟩ := G.centre_over hc
  let e : K ≃+* ResidueField v := RingEquiv.ofBijective ((residue v).comp χ) ⟨RingHom.injective _, fun b => by
    obtain ⟨b, rfl⟩ := residue_surjective b
    obtain ⟨a, ha⟩ := hv b b.2
    refine ⟨a, (Ideal.Quotient.eq.2 ?_).symm⟩
    rw [← hχ'] at ha
    exact v.coe_mem_nonunits_iff.1 ha⟩
  let φ : v →+* K := (e.symm : ResidueField v →+* K).comp (residue v)
  refine ⟨Over.homMk (sp φ ≫ c) ?_, specMap_closedPoint φ c⟩
  change (sp φ ≫ c) ≫ X.hom = 𝟙 _
  rw [Category.assoc, ← hχ, sp_comp, ← specMap_id₈]
  exact congrArg sp (RingHom.ext e.symm_apply_apply)

variable [CharZero K] (hF : IsCurve K F)

theorem Lies.isCentre [IsSeparated X.hom] {G : Generic X F} {hF : IsCurve K F} {S : Set (ValuationSubring F)}
    {ι : AlgebraicClosure K →ₐ[K] unr K F S} {w : ValuationSubring (unr K F S)} {ξ : GeomPoint X} (h : Lies G hF ι w ξ) :
    IsCentre G.η (w.comap (algebraMap F _)) (gp ξ (closedPoint _)) := by
  obtain ⟨c, hc, e⟩ := h.centre
  exact (isCentre_comap _ _ _ _).1 ⟨c, hc, by rw [← e, specMap_closedPoint]⟩

include hF
theorem isRational_of_onto {E : Type} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E] [Algebra.IsAlgebraic F E]
    (ι : AlgebraicClosure K →ₐ[K] E) {w : ValuationSubring E} (hw : IsPlace K w)
    (h : ∀ σ, ∃ g : E ≃ₐ[F] E, pr F ι g = σ ∧ Carries g w w) : IsRational K (w.comap (algebraMap F E)) := fun y hy => by
  obtain ⟨a, ha⟩ := red_mem_range hF ι hw h y hy
  have := (red_eq_iff hF ι hw _ _).1 ha.symm
  refine ⟨a, (BU.nonunits_comap _ _ _).2 ?_⟩
  rwa [map_sub, ← IsScalarTower.algebraMap_apply, ← ι.commutes]

variable [IsProper X.hom]

theorem Generic.isPlace_of_isClosed (h : IsCentre G.η v z) (hz : IsClosed {z}) : IsPlace K v := by
  have : Nonempty X.left := ⟨z⟩
  obtain ⟨ξ⟩ := nonempty_geomPoint (X := X)
  obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
  obtain ⟨w, hw⟩ := exists_lies G hF ι G.cusps_empty ξ
  by_cases e : gp ξ (closedPoint _) = z
  · exact G.eq_of_isCentre hw.isCentre (e ▸ h) ▸ (isPlace_comap_iff (F := F) w).2 hw.place
  · exact G.isPlace_of_ne h (G.top_le (U := ⟨{z}ᶜ, hz.isOpen_compl⟩) ⟨_, e⟩ (Set.mem_univ (closedPoint F)))

theorem Generic.exists_rational (x : RatPoint X) : ∃ v, IsPlace K v ∧ IsRational K v ∧ IsCentre G.η v x.point := by
  obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
  obtain ⟨w, h⟩ := exists_lies G hF ι G.cusps_empty x.geometricPoint₂
  obtain ⟨e, he⟩ := G.exists_equiv hF h.cusps h.path
  obtain ⟨s, hs⟩ := exists_isOf x _ (h.above_one h)
  have ht (σ : Gal K) : s.toHom σ = h.path.symm ≪≫ galAut _ G.η (e.symm (s.toHom σ)) ≪≫ h.path :=
    (e.apply_symm_apply _).symm.trans (he _)
  obtain ⟨w', h', H⟩ := (isOf_iff h s _ ht x).1 hs
  exact ⟨_, (isPlace_comap_iff (F := F) w').2 h'.place,
    isRational_of_onto hF ι h'.place fun σ => ⟨_, (h.above_iff h _ _).1 (ht σ ▸ s.above σ), H σ⟩, point_eq x ▸ h'.isCentre⟩

theorem cuspDegree_le (j : U ⟶ X) (G' : Generic U F) (hη : G.η = G'.η ≫ j.left) {S : Set (ValuationSubring F)} (hS : G'.Cusps S) :
    cuspDegree j ≤ deg K F S := by
  obtain ⟨ι⟩ := nonempty_ι (k := K) (F := F) ∅
  have H (ζ : GeomPoint X) : ∃ (z : Red F (AlgebraicClosure K)) (c : Spec (.of z.W) ⟶ X.left), IsPlace K z.W ∧
      (∀ a : K, z.Sends (algebraMap K F a) (algebraMap K _ a)) ∧ sp z.W.subtype ≫ c = G.η ∧ sp z.r ≫ c = gp ζ := by
    obtain ⟨w, h⟩ := exists_lies G hF ι G.cusps_empty ζ
    obtain ⟨c, hc, e⟩ := h.centre
    obtain ⟨c', h1, rfl⟩ := exists_descend _ w hc
    have hp := (isPlace_comap_iff (F := F) w).2 h.place
    exact ⟨⟨_, (red hF ι h.place).comp (incl _ w), fun y => (red_eq_zero_iff hF ι h.place _).trans (BU.nonunits_comap _ _ _).symm⟩,
      c', hp, fun a => ⟨hp.mem a, red_algebraMap hF ι h.place a⟩, h1, (specMap_comp_assoc₂ _ _ _).symm.trans e⟩
  choose z c h1 h2 h3 h4 using H
  refine Cardinal.mk_le_of_injective (f := fun ζ => ⟨z ζ.1, ?_, h1 _, h2 _⟩) fun ζ ζ' e => ?_
  · by_contra hn
    obtain ⟨d, hd⟩ := (hS _ (h1 ζ.1)).1 hn
    have e : d ≫ j.left = c ζ.1 := centre_unique _ (by rw [← Category.assoc, hd, h3, hη])
    have e' : (sp (z ζ.1).r ≫ d) ≫ j.left = gp ζ.1 := by rw [Category.assoc, e, h4]
    refine ζ.2 (Over.homMk (sp (z ζ.1).r ≫ d) ?_) (Over.OverMorphism.ext e')
    change (sp (z ζ.1).r ≫ d) ≫ U.hom = _
    rw [← Over.w j, ← Category.assoc, e']
    exact geomPoint_comp_hom _
  · have key (z z' : Red F (AlgebraicClosure K)) (e : z = z') (c : Spec (.of z.W) ⟶ X.left) (c' : Spec (.of z'.W) ⟶ X.left)
        (h : sp z.W.subtype ≫ c = sp z'.W.subtype ≫ c') : sp z.r ≫ c = sp z'.r ≫ c' := by
      subst e
      rw [centre_unique _ h]
    exact Subtype.ext (Over.OverMorphism.ext ((h4 _).symm.trans
      ((key _ _ (congrArg Subtype.val e) _ _ ((h3 _).trans (h3 _).symm)).trans (h4 _))))

end SectionsAndComplements.SchemesToFields
