import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.GaloisFundamentalGroup

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

open scoped IntermediateField

section
variable {E L : Type} [Field E] [Field L]

theorem centre_unique [IsSeparated X.hom] (w : ValuationSubring E) {c c' : Spec (.of w) ⟶ X.left}
    (h : sp w.subtype ≫ c = sp w.subtype ≫ c') : c = c' := by
  have : IsDominant (sp w.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical w.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 w.subtype_injective]; exact bot_le)⟩
  have : X.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from X.hom]; infer_instance⟩
  exact ext_of_isDominant _ h

def incl (j : L →+* E) (w : ValuationSubring E) : w.comap j →+* w := (j.comp (w.comap j).subtype).codRestrict w fun x => x.2

instance instIsLocalHomSubtypeMemValuationSubringComapRingHomIncl (j : L →+* E) (w : ValuationSubring E) : IsLocalHom (incl j w) where
  map_nonunit x hx := by
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hy' : j x * y = 1 := congrArg w.subtype hy
    have h0 : (x : L) ≠ 0 := fun h => by simp [h] at hy'
    refine IsUnit.of_mul_eq_one ⟨(x : L)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ h0))
    change j _ ∈ w
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hy']
    exact y.2

theorem exists_descend (j : L →+* E) (w : ValuationSubring E) {Z : Scheme.{0}} {z : Spec (.of w) ⟶ Z} {y : Spec (.of L) ⟶ Z}
    (h : sp w.subtype ≫ z = sp j ≫ y) :
    ∃ c : Spec (.of (w.comap j)) ⟶ Z, sp (w.comap j).subtype ≫ c = y ∧ sp (incl j w) ≫ c = z := by
  obtain ⟨U, hU, -, hz⟩ := exists_affine z
  have h₁ : ⊤ ≤ (sp j ≫ y) ⁻¹ᵁ U := h ▸ top_le_comp _ hz
  have hy : ⊤ ≤ y ⁻¹ᵁ U := top_le_of_closedPoint y (by
    have := h₁ (Set.mem_univ (IsLocalRing.closedPoint E))
    rwa [Subsingleton.elim (IsLocalRing.closedPoint L) (sp j (IsLocalRing.closedPoint E))])
  have e : j.comp (ev y U hy) = w.subtype.comp (ev z U hz) :=
    (ev_comp j rfl hU hy h₁).symm.trans (ev_comp _ h hU hz h₁)
  have hm (a : Γ(Z, U)) : ev y U hy a ∈ w.comap j := by
    change j.comp (ev y U hy) a ∈ w
    rw [e]
    exact (ev z U hz a).2
  refine ⟨sp ((ev y U hy).codRestrict (w.comap j) hm) ≫ hU.fromSpec, ?_, ?_⟩
  · rw [specMap_comp_assoc₂]
    exact specMap_ev_comp_fromSpec y hU hy
  · rw [specMap_comp_assoc₂, ← specMap_ev_comp_fromSpec z hU hz]
    congr 2
    exact RingHom.ext fun a => Subtype.ext congr($e a)

theorem specMap_closedPoint {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ]
    {Z : Scheme.{0}} (c : Spec (.of R) ⟶ Z) : (sp φ ≫ c) (IsLocalRing.closedPoint S) = c (IsLocalRing.closedPoint R) :=
  (Scheme.Hom.comp_apply _ _ _).trans (congrArg c (IsLocalRing.comap_closedPoint φ))

theorem above_unique [CharZero K] {ξ ξ' : GeomPoint X} {p : fibre ξ ≅ fibre ξ'} {σ τ : Gal K} (h : Above p σ) (h' : Above p τ) :
    σ = τ := AlgEquiv.ext fun a => by
  have : FiniteDimensional K K⟮a⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  obtain ⟨Y, c, hc, H⟩ := exists_const_cover (X := X) K⟮a⟯
  obtain ⟨y, hy⟩ := H _ (gp ξ) (sp (algebraMap K⟮a⟯ (AlgebraicClosure K))) (by rw [geomPoint_comp_hom, sp_comp]; rfl)
  have := (h Y y _ c hc).symm.trans (h' Y y _ c hc)
  change spec σ ≫ lft y ≫ c = spec τ ≫ lft y ≫ c at this
  rw [hy] at this
  exact congr($(specMap_injective₁₂ ((sp_comp _ _).symm.trans (this.trans (sp_comp _ _)))) (IntermediateField.AdjoinSimple.gen K a))
end

variable {F : Type} [Field F] [Algebra K F] [CharZero K] [IsSeparated X.hom] (G : Generic X F) (hF : IsCurve K F)
  {S : Set (ValuationSubring F)} (ι : AlgebraicClosure K →ₐ[K] unr K F S) {w w' : ValuationSubring (unr K F S)}
  {ξ ξ' : GeomPoint X}

structure Lies (w : ValuationSubring (unr K F S)) (ξ : GeomPoint X) : Prop where
  cusps : G.Cusps S
  place : IsPlace K w
  centre : ∃ c : Spec (.of w) ⟶ X.left, sp w.subtype ≫ c = G.ext _ ∧ sp (red hF ι place) ≫ c = gp ξ

variable {G hF ι}

def Lies.path (h : Lies G hF ι w ξ) : fib (G.ext (unr K F S)) ≅ fibre ξ :=
  haveI := isIso_of_bijective _ (fibMap_bijective_subtype w h.centre.choose_spec.1)
  haveI := isIso_of_bijective (fibMap _ h.centre.choose_spec.2) fun Y => ⟨fibMap_injective_of_local _ _ Y,
    fibMap_surjective_of_split w _ _ h.centre.choose_spec.1 _ h.centre.choose_spec.2 Y (G.split h.cusps Y)⟩
  show fib _ ≅ fib (gp ξ) from (asIso (fibMap _ h.centre.choose_spec.1)).symm ≪≫ asIso (fibMap _ h.centre.choose_spec.2)

theorem Lies.exists_lift (h : Lies G hF ι w ξ) {Y : Cover X} (y : (fib (G.ext (unr K F S))).obj Y) :
    ∃ z : Spec (.of w) ⟶ Y.obj.left, sp w.subtype ≫ z = lft y :=
  let ⟨z, hz⟩ := (fibMap_bijective_subtype w h.centre.choose_spec.1 Y).2 y
  ⟨lft z, congrArg lft hz⟩

theorem Lies.pt_path (h : Lies G hF ι w ξ) {Y : Cover X} {y : (fib (G.ext (unr K F S))).obj Y}
    {z : Spec (.of w) ⟶ Y.obj.left} (hz : sp w.subtype ≫ z = lft y) :
    pt (h.path.hom.app Y y) = sp (red hF ι h.place) ≫ z := by
  have e : z ≫ Y.obj.hom = h.centre.choose :=
    centre_unique w (by rw [← Category.assoc, hz, lift_comp_coverHom, h.centre.choose_spec.1])
  obtain rfl : (fibMap _ h.centre.choose_spec.1).app Y (mkFib z e) = y := fibre_point_ext hz
  have := isIso_of_bijective _ (fibMap_bijective_subtype w h.centre.choose_spec.1)
  have e' := congr($((asIso (fibMap _ h.centre.choose_spec.1)).hom_inv_id_app Y) (mkFib z e))
  exact congrArg (fun t => sp (red hF ι h.place) ≫ lft t) e'

variable (G hF ι) in
theorem exists_lies (hS : G.Cusps S) (ξ : GeomPoint X) : ∃ w, Lies G hF ι w ξ := by
  obtain ⟨U, hU, hne, hξ⟩ := exists_affine (gp ξ)
  let := (evK G.overK hU (G.top_le hne)).toAlgebra
  have : IsScalarTower K (Fn X U) F := .of_algHom (evK G.overK hU (G.top_le hne))
  have := G.frac hU hne
  obtain ⟨w, hw, hA, H⟩ := exists_place_red hF ι (evK (geomPoint_comp_hom ξ) hU hξ)
  let χ : Γ(X.left, U) →+* w := ((algebraMap F (unr K F S)).comp (ev G.η U (G.top_le hne))).codRestrict w hA
  refine ⟨w, hS, hw, sp χ ≫ hU.fromSpec, ?_, ?_⟩
  · rw [specMap_comp_assoc₂, Generic.ext, ← specMap_ev_comp_fromSpec G.η hU (G.top_le hne), specMap_comp_assoc₂]
    rfl
  · rw [specMap_comp_assoc₂, ← specMap_ev_comp_fromSpec (gp ξ) hU hξ]
    congr 2
    exact RingHom.ext H

theorem Lies.unique (h : Lies G hF ι w ξ) (h' : Lies G hF ι w ξ') : ξ = ξ' := by
  obtain ⟨c, hc, e⟩ := h.centre
  obtain ⟨c', hc', e'⟩ := h'.centre
  obtain rfl := centre_unique w (hc.trans hc'.symm)
  exact Over.OverMorphism.ext (e.symm.trans e')

theorem specMap_subtype_hom {g : FundamentalGroupOutside K F S} (hg : Carries g w w') {Z : Scheme.{0}} (z : Spec (.of w) ⟶ Z) :
    sp w'.subtype ≫ sp hg.hom ≫ z = sp (g : unr K F S →+* unr K F S) ≫ sp w.subtype ≫ z := by
  rw [specMap_comp_assoc₂, specMap_comp_assoc₂]
  rfl

theorem specMap_red_hom (hw : IsPlace K w) (hw' : IsPlace K w') {g : FundamentalGroupOutside K F S} (hg : Carries g w w') {Z : Scheme.{0}}
    (z : Spec (.of w) ⟶ Z) : sp (red hF ι hw') ≫ sp hg.hom ≫ z = spec (pr F ι g) ≫ sp (red hF ι hw) ≫ z := by
  rw [spec, specMap_comp_assoc₂, specMap_comp_assoc₂]
  congr 2
  exact RingHom.ext (red_carries hF ι hw hw' hg)

theorem Lies.carries (h : Lies G hF ι w ξ) {g : FundamentalGroupOutside K F S} (hg : Carries g w w') (e : spec (pr F ι g) ≫ gp ξ = gp ξ') :
    Lies G hF ι w' ξ' := by
  obtain ⟨c, hc, hc'⟩ := h.centre
  exact ⟨h.cusps, hg.isPlace h.place, sp hg.hom ≫ c, by rw [specMap_subtype_hom, hc, specMap_galois_comp], by rw [specMap_red_hom h.place, hc', e]⟩

theorem Lies.pt_path_galAut (h : Lies G hF ι w ξ) (h' : Lies G hF ι w' ξ') {g : FundamentalGroupOutside K F S} (hg : Carries g w w') {Y : Cover X}
    (y : (fib (G.ext (unr K F S))).obj Y) :
    pt (h'.path.hom.app Y ((galAut _ G.η g).hom.app Y y)) = spec (pr F ι g) ≫ pt (h.path.hom.app Y y) := by
  obtain ⟨z, hz⟩ := h.exists_lift y
  rw [h.pt_path hz, h'.pt_path (z := sp hg.hom ≫ z) (by rw [specMap_subtype_hom, hz, lift_galAut]), specMap_red_hom h.place]

theorem Lies.eq_of_path_eq (h : Lies G hF ι w ξ) (h' : Lies G hF ι w' ξ) (e : h.path = h'.path) : w = w' := by
  ext a
  have : FiniteDimensional F F⟮a⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  obtain ⟨Y, y, N⟩ := exists_isNorm G hF F⟮a⟯ h.cusps F⟮a⟯.val
  let j := algebraMap F⟮a⟯ (unr K F S)
  let y' : (fib (G.ext (unr K F S))).obj Y := (fibMap (sp j) (by rw [specMap_comp_assoc₂]; rfl)).app Y y
  obtain ⟨z, hz⟩ := h.exists_lift y'
  obtain ⟨z', hz'⟩ := h'.exists_lift y'
  obtain ⟨c, hc, rfl⟩ := exists_descend j w (y := lft y) hz
  obtain ⟨c', hc', rfl⟩ := exists_descend j w' (y := lft y) hz'
  have := N.centre _ _ c c' hc hc' (by
    rw [← specMap_closedPoint (incl j w), ← specMap_closedPoint (incl j w'), ← specMap_closedPoint (red hF ι h.place),
      ← specMap_closedPoint (red hF ι h'.place), ← h.pt_path hz, ← h'.pt_path hz', e])
  exact SetLike.ext_iff.1 this (IntermediateField.AdjoinSimple.gen F a)

theorem ι_red (hw : IsPlace K w) (x : w) (hx : IsAlgebraic K (x : unr K F S)) : ι (red hF ι hw x) = x := by
  have h := (red_eq_iff hF ι hw x _).1 rfl
  have ha := hx.sub ((Algebra.IsAlgebraic.isAlgebraic (red hF ι hw x)).algHom ι)
  by_contra h0
  have h0 : (x : unr K F S) - ι (red hF ι hw x) ≠ 0 := fun e => h0 (sub_eq_zero.1 e).symm
  have hi := (w.valuation_le_one_iff _).2 (hw.mem_of_isAlgebraic ha.inv)
  rw [ValuationSubring.mem_nonunits_iff] at h
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at hi
  exact h.not_ge hi

theorem Lies.path_const (h : Lies G hF ι w ξ) {Y : Cover X} (y : (fib (G.ext (unr K F S))).obj Y) (L : Type) [Field L]
    [Algebra K L] [FiniteDimensional K L] (c : Y.obj.left ⟶ Spec (.of L)) (hc : c ≫ sp (algebraMap K L) = Y.obj.hom ≫ X.hom) :
    sp (ι : AlgebraicClosure K →+* unr K F S) ≫ pt (h.path.hom.app Y y) ≫ c = lft y ≫ c := by
  obtain ⟨z, hz⟩ := h.exists_lift y
  obtain ⟨χ, hχ⟩ := exists_specMap_eq₃ (z ≫ c)
  have e : (w.subtype.comp χ).comp (algebraMap K L) = algebraMap K _ := specMap_injective₁₂ (by
    rw [← sp_comp, ← sp_comp, hχ, Category.assoc, Category.assoc, hc, ← Category.assoc, hz, ← Category.assoc, lift_comp_coverHom, G.ext_over])
  rw [h.pt_path hz, ← hz, Category.assoc, Category.assoc, ← hχ, sp_comp, sp_comp, sp_comp]
  congr 1
  exact RingHom.ext fun a => ι_red h.place _ ((Algebra.IsAlgebraic.isAlgebraic a).algHom
    (⟨w.subtype.comp χ, fun b => congr($e b)⟩ : L →ₐ[K] unr K F S))

theorem Lies.above_iff (h : Lies G hF ι w ξ) (h' : Lies G hF ι w' ξ') (g : FundamentalGroupOutside K F S) (σ : Gal K) :
    Above (h.path.symm ≪≫ galAut _ G.η g ≪≫ h'.path) σ ↔ pr F ι g = σ := by
  have : Above (h.path.symm ≪≫ galAut _ G.η g ≪≫ h'.path) (pr F ι g) := fun Y y L _ _ _ c hc => by
    refine specMap_cancel₂ (ι : AlgebraicClosure K →+* unr K F S) ?_
    have e : h.path.hom.app Y (h.path.inv.app Y y) = y := congr($(h.path.inv_hom_id_app Y) y)
    have e₁ := h.path_const (h.path.inv.app Y y) L c hc
    refine (h'.path_const ((galAut _ G.η g).hom.app Y (h.path.inv.app Y y)) L c hc).trans ?_
    rw [lift_galAut, Category.assoc, ← e₁, e, spec, specMap_comp_assoc₂, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext fun a => (ι_pr ι g a).symm
  exact ⟨above_unique this, fun e => e ▸ this⟩

variable (G hF ι) in
theorem exists_geomPoint (hS : G.Cusps S) (hw : IsPlace K w) {c : Spec (.of w) ⟶ X.left} (hc : sp w.subtype ≫ c = G.ext _) :
    ∃ ξ, Lies G hF ι w ξ := by
  obtain ⟨χ, hχ⟩ := exists_specMap_eq₃ (c ≫ X.hom)
  have e : w.subtype.comp χ = algebraMap K _ := specMap_injective₁₂ (by rw [← sp_comp, hχ, ← Category.assoc, hc, G.ext_over])
  refine ⟨Over.homMk (sp (red hF ι hw) ≫ c) ?_, hS, hw, c, hc, rfl⟩
  change (sp _ ≫ c) ≫ X.hom = sp _
  rw [Category.assoc, ← hχ, sp_comp]
  congr 1
  refine RingHom.ext fun a => Eq.trans (congrArg (red hF ι hw) (Subtype.ext ?_)) (red_ι hF ι hw _)
  exact congr($e a).trans (ι.commutes a).symm

theorem Lies.exists_ratPoint (h : Lies G hF ι w ξ) (H : ∀ σ, ∃ g : FundamentalGroupOutside K F S, pr F ι g = σ ∧ Carries g w w) :
    ∃ x : RatPoint X, x.geometricPoint₂ = ξ := by
  obtain ⟨c, hc, e⟩ := h.centre
  obtain ⟨x, hx⟩ := exists_factor_of_fixed (gp ξ) (algebraMap K (AlgebraicClosure K))
    (Set.range fun σ : Gal K => (σ : AlgebraicClosure K →+* AlgebraicClosure K))
    (by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨g, rfl, hg⟩ := H σ
      have : sp hg.hom ≫ c = c := centre_unique w (by rw [specMap_subtype_hom, hc, specMap_galois_comp])
      rw [← e]
      exact (specMap_red_hom h.place h.place hg c).symm.trans (by rw [this]))
    fun a ha => (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 fun σ => ha _ ⟨σ, rfl⟩
  refine ⟨Over.homMk x (specMap_cancel₂ (algebraMap K (AlgebraicClosure K)) ?_), Over.OverMorphism.ext hx⟩
  change sp _ ≫ x ≫ X.hom = sp _ ≫ 𝟙 _
  rw [← Category.assoc, hx, geomPoint_comp_hom, Category.comp_id]

end SectionsAndComplements.SchemesToFields
