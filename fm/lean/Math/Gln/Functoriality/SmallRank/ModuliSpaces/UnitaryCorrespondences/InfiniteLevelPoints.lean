import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace DerivedPatching.InfiniteLevelPointLifts
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG
variable (c : Cy)

theorem sep : IsSeparated c.S.f := by
  obtain ⟨m, i, hi, e⟩ := c.proj
  have h1 : IsSeparated c.fb := by rw [← e]; infer_instance
  rw [← c.jf]; infer_instance

theorem sec_eq {a b : Sp c.𝒪 ⟶ c.S.X} (h : a ≫ c.S.f = b ≫ c.S.f)
    (hg : spm c.𝒪.subtype ≫ a = spm c.𝒪.subtype ≫ b) : a = b :=
  haveI := sep c
  _root_.UnitaryShimuraModels.IntegralClosureCorrespondence.ext_gen c.S.f a b h hg

theorem s_inj : Function.Injective c.sΩ := c.𝒪.subtype_injective.comp c.rinj

theorem isUnit_discriminant_generic₂ : IsUnit ((c.sΩ.comp c.s₀) c.D.dis) := c.ok.2.2.map c.sΩ

theorem sc_cancel {T : Type} [CommRing T] {x x' : Sp T ⟶ c.S.X} (h : x ≫ c.S.c = x' ≫ c.S.c) : x = x' :=
  haveI := c.S.cl
  (cancel_mono c.S.c).1 h

theorem at_eq {T : Type} [CommRing T] {s : c.O₀ →+* T} {x x' : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T}
    (h : c.toCx.At s x u) (h' : c.toCx.At s x' u) : x = x' :=
  sc_cancel c (h.trans h'.symm)

theorem point_eq_of_related_markings (lc : LevelStructureCalculus) {p p' : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)} {x x' : Sp c.Ω ⟶ c.S.X} {a : c.D.G} (ha : a ∈ c.i.K)
    (hr : Rel a p p') (h : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ p x) (h' : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ p' x') : x = x' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  have := (lc c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_generic₂ c)).2.2 p p' u u' hu hu'
  exact sc_cancel c (e.trans (((c.S.pt_iff c.sΩ u u').2 (this.2 ⟨a, ha, hr⟩)).trans e'.symm))

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem lift_ext {y y' : c.A.Lifts} (h : spm c.𝒪.subtype ≫ y.1 ≫ c.a = spm c.𝒪.subtype ≫ y'.1 ≫ c.a) : y = y' :=
  Subtype.ext (c.sq.hom_ext (sec_eq c ((lift_f c y).trans (lift_f c y').symm) h) (y.2.trans y'.2.symm))

theorem lift_ex {y : Sp c.𝒪 ⟶ c.S.X} (h : y ≫ c.S.f = spm c.r) : ∃ L : c.A.Lifts, L.1 ≫ c.a = y :=
  ⟨⟨c.sq.lift y (𝟙 _) (by rw [h, Category.id_comp]), c.sq.lift_snd _ _ _⟩, c.sq.lift_fst _ _ _⟩

theorem red_i (y : c.A.Lifts) : y.red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ y.1 := c.A.sqs.lift_fst _ _ _

theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]

theorem specMap_special_eq_residue_comp : spm c.sκ = spm (residue c.𝒪) ≫ spm c.r := _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃ _ _

theorem pts_s (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  rw [specMap_special_eq_residue_comp, ← pts_f c x]
  simp only [Cy.ia, Category.assoc, c.sq.w]

theorem pts_ext {x x' : c.A.Pts} (h : x.1 ≫ c.ia = x'.1 ≫ c.ia) : x = x' := by
  have w : x.1 ≫ c.A.i = x'.1 ≫ c.A.i := c.sq.hom_ext (by simpa only [Category.assoc, Cy.ia] using h)
    (by simpa only [Category.assoc] using (pts_f c x).trans (pts_f c x').symm)
  exact Subtype.ext (c.A.sqs.hom_ext w (x.2.trans x'.2.symm))

theorem lift_reduction_comp_inclusion₂ (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  rw [Cy.ia, ← Category.assoc, red_i, Category.assoc]

theorem red_eq {y : c.A.Lifts} {x : c.A.Pts} (h : spm (residue c.𝒪) ≫ y.1 ≫ c.a = x.1 ≫ c.ia) : y.red = x :=
  pts_ext c ((lift_reduction_comp_inclusion₂ c y).trans h)

theorem pts_lift (x : c.A.Pts) : ∃ y : c.A.Lifts, y.red = x := by
  haveI := c.S.flat
  haveI : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.D.g c.S.f
  let σ : c.O₀ →+* c.Ω := c.sΩ
  letI : Algebra c.O₀ c.Ω := σ.toAlgebra
  haveI : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (s_inj c)
  haveI : Algebra.IsAlgebraic c.O₀ c.Ω := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hP⟩ := c.alg z
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective σ.rangeRestrict σ.rangeRestrict_surjective P
    refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
    rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at hP
    exact hP
  obtain ⟨g, hg, hg'⟩ := _root_.UnitaryShimuraModels.SpecialisationLifting.exists_specializes_generic_of_flat c.O₀ c.S.X c.S.f ((x.1 ≫ c.ia).base (closedPoint _))
  obtain ⟨y, hy, hy'⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl c.S.X c.S.f (x.1 ≫ c.ia) (pts_s c x) ⟨g, hg, hg'⟩
  obtain ⟨L, hL⟩ := lift_ex c hy
  exact ⟨L, red_eq c (by rw [hL, hy'])⟩

theorem lift_p (oa : ObjAt) (lc : LevelStructureCalculus) (y : c.A.Lifts) :
    ∃ q : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀), c.toCx.IsImageOfInfiniteLevelPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) := by
  have hf : (spm c.𝒪.subtype ≫ y.1 ≫ c.a) ≫ c.S.f = spm c.sΩ := by
    rw [Category.assoc, lift_f, ← _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  obtain ⟨u, hu⟩ := (oa c.toCx).1 c.Ω c.sΩ _ hf
  have ad := (c.S.adm c.sΩ u (s_inj c)).1 ⟨_, hu⟩
  obtain ⟨q, hq⟩ := ((lc c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_generic₂ c)).1 u).1 ad
  exact ⟨q, u, hq, hu⟩

end DerivedPatching.InfiniteLevelPointLifts
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.InfiniteLevelPointLifts
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG
variable {c : Cy} {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {lw : LocalDataAtPlace₂ c.D c.L w v}

abbrev gp (R : GoodReductionPoints c w lw) (p : R.P) : Sp c.Ω ⟶ c.S.X := spm c.𝒪.subtype ≫ (R.pt p).1 ≫ c.a

theorem heckeDoubleCoset_nonempty (j : ℕ) : (UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j).Nonempty := by
  obtain ⟨ϖ, h⟩ := UnitarySimilitudeShimura.CC.ex_unif v
  have h1 : (1 : LocalGL4 v) ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 := by
    have : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (1 : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)) := fun a b => by
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨by simpa using this, by simpa using this⟩
  exact ⟨UnitarySimilitudeShimura.LocalHeckeLift.dj j (Units.mk0 ϖ (UnitarySimilitudeShimura.CC.unif_ne h)), 1, h1, 1, h1, ϖ, h, by simp [UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val]⟩

theorem markingRel_one_refl (rc : RelCalc) (p : InfiniteLevelPoint₃ c.D (c.sΩ.comp c.s₀)) : Rel 1 p p := (rc c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 p

theorem inc_k (dc : IsogenyLatticeDictionary₂) (lw : LocalDataAtPlace₂ c.D c.L w v) (a : LocalGL4 v) : lw.inc a ∈ c.i.K ↔ a ∈ KLf v :=
  (dc c.k c.D c.i c.L w E v lw c.Ω (c.sΩ.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant_generic₂ c) le_rfl (by omega)).1 a

theorem act_k (dc : IsogenyLatticeDictionary₂) (lc : LevelStructureCalculus) (R : GoodReductionPoints c w lw) (p : R.P) {a : LocalGL4 v} (ha : a ∈ KLf v) :
    R.pt (R.act p a) = R.pt p :=
  lift_ext c (point_eq_of_related_markings c lc ((inc_k dc lw a).2 ha) (R.rel p a) (R.gen p) (R.gen _)).symm

theorem pt_ex (oa : ObjAt) (lc : LevelStructureCalculus) (R : GoodReductionPoints c w lw) (y : c.A.Lifts) : ∃ p, R.pt p = y := by
  obtain ⟨q, hq⟩ := lift_p c oa lc y
  obtain ⟨p, -, h⟩ := R.surj y q hq
  exact ⟨p, h⟩

section
variable {j : ℕ} (dc : IsogenyLatticeDictionary₂) (cp : HeckeCorrGeometricPoints) (lc : LevelStructureCalculus) (rc : RelCalc) (J : HeckeCorrespondenceScheme₂ c.toCx w j) (R : GoodReductionPoints c w lw)
  (h₁ : 1 ≤ j) (h₂ : j ≤ 4)
include dc cp lc rc h₁ h₂

theorem z_ex (p : R.P) {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) :
    ∃ z, IsPt J c.sΩ (lw.inc δ) z (R.tpt p) (R.tpt (R.act p δ)) ∧ z ≫ J.c₂ = gp R p ∧
      z ≫ J.c₁ = gp R (R.act p δ) := by
  have P := cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ hδ
  obtain ⟨z, hz, -⟩ := P.1 _ _ (R.rel p δ)
  obtain ⟨a, b⟩ := P.2.1 z _ _ hz
  exact ⟨z, hz, point_eq_of_related_markings c lc c.i.K.one_mem (markingRel_one_refl rc _) a (R.gen p), point_eq_of_related_markings c lc c.i.K.one_mem (markingRel_one_refl rc _) b (R.gen _)⟩

theorem same_z (p : R.P) {δ δ' : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hδ' : δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) {z z' q q'}
    (hz : IsPt J c.sΩ (lw.inc δ) z (R.tpt p) q) (hz' : IsPt J c.sΩ (lw.inc δ') z' (R.tpt p) q') :
    z = z' ↔ δ⁻¹ * δ' ∈ KLf v := by
  rw [(cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ hδ).2.2.2.2 δ' hδ' _ _ _ _ _ _ hz hz', ← inc_k dc lw,
    map_mul, map_inv]
  constructor
  · rintro ⟨a, ha, hr, h⟩
    obtain rfl := (rc c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.2.2.2 c.i a _ ha hr
    simpa using h
  · exact fun h => ⟨1, c.i.K.one_mem, markingRel_one_refl rc _, by simpa using h⟩

theorem z_all (p : R.P) (z : Sp c.Ω ⟶ J.C) (hz : z ≫ J.c₂ = gp R p) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, IsPt J c.sΩ (lw.inc δ) z (R.tpt p) (R.tpt (R.act p δ)) ∧ z ≫ J.c₁ = gp R (R.act p δ) := by
  obtain ⟨δ₀, h₀⟩ := heckeDoubleCoset_nonempty (v := v) j
  have hof : c.toCx.IsImageOfInfiniteLevelPoint c.sΩ (R.tpt p) (z ≫ J.c₂) := hz ▸ R.gen p
  obtain ⟨δ, hδ, p', hI⟩ := (cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ₀ h₀).2.2.2.1 z _ hof
  obtain ⟨z₁, hz₁, -, e⟩ := z_ex dc cp lc rc J R h₁ h₂ p hδ
  obtain rfl := (same_z dc cp lc rc J R h₁ h₂ p hδ hδ hz₁ hI).2 (by rw [inv_mul_cancel]; exact one_mem _)
  exact ⟨δ, hδ, hz₁, e⟩

theorem z_bij (p : R.P) : ∃ f : {δ : LocalGL4 v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} → {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = gp R p},
    Function.Bijective f ∧ ∀ d, (f d).1 ≫ J.c₁ = gp R (R.act p d.1.out) := by
  choose g hI h2 h1 using fun d : {δ : LocalGL4 v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} => z_ex dc cp lc rc J R h₁ h₂ p d.2
  refine ⟨fun d => ⟨g d, h2 d⟩, ⟨fun d d' e => ?_, fun z => ?_⟩, h1⟩
  · have := (same_z dc cp lc rc J R h₁ h₂ p d.2 d'.2 (hI d) (hI d')).1 (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · obtain ⟨δ, hδ, hz, -⟩ := z_all dc cp lc rc J R h₁ h₂ p z.1 z.2
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ
    have hm : (δ : LocalGL4 v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j := by rw [hk]; exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 hδ
    refine ⟨⟨_, hm⟩, Subtype.ext ((same_z dc cp lc rc J R h₁ h₂ p hm hδ (hI ⟨_, hm⟩) hz).2 ?_)⟩
    rw [hk, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem k.2

variable (co : HeckeCorrIntegralPoints) (oa : ObjAt) (T : GenericallyEtaleCorrespondence c.A) (hT : IsBaseChangeHeckeCorr J T)
include co

theorem z_int (p : R.P) {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) :
    ∃ z : Sp c.𝒪 ⟶ J.C, z ≫ J.c₂ = (R.pt p).1 ≫ c.a ∧ z ≫ J.c₁ = (R.pt (R.act p δ)).1 ≫ c.a ∧
      IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) (R.tpt p) (R.tpt (R.act p δ)) := by
  obtain ⟨z₀, hI, h2, h1⟩ := z_ex dc cp lc rc J R h₁ h₂ p hδ
  obtain ⟨z, ⟨e1, e2⟩, -⟩ := ((co c w j J E v lw h₁ h₂).2.2.2 z₀ ((R.pt p).1 ≫ c.a) (lift_f c _)).1 h2
  refine ⟨z, e2, sec_eq c ?_ ?_, e1 ▸ hI⟩
  · rw [Category.assoc, J.ov, ← Category.assoc, e2, lift_f, lift_f]
  · rw [← Category.assoc, e1]; exact h1

include hT

theorem count (p : R.P) : ∃ e : {y : Sp c.𝒪 ⟶ T.C // y ≫ T.c₂ = (R.pt p).1} ≃
    {δ : LocalGL4 v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j}, ∀ y, y.1 ≫ T.c₁ = (R.pt (R.act p (e y).1.out)).1 := by
  obtain ⟨e₁, he⟩ := ((co c w j J E v lw h₁ h₂).2.1 T hT).2 (R.pt p)
  obtain ⟨f, hf, h1⟩ := z_bij dc cp lc rc J R h₁ h₂ p
  refine ⟨e₁.trans (Equiv.ofBijective f hf).symm, fun y => (he y _).2 ?_⟩
  have e := h1 ((Equiv.ofBijective f hf).symm (e₁ y))
  have t : f ((Equiv.ofBijective f hf).symm (e₁ y)) = e₁ y := (Equiv.ofBijective f hf).apply_symm_apply _
  rw [t] at e
  exact e

include oa

theorem rel_iff (x' x : c.A.Pts) : T.Rel x' x ↔
    ∃ p, ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, (R.pt p).red = x ∧ (R.pt (R.act p δ)).red = x' := by
  have hR := ((co c w j J E v lw h₁ h₂).2.1 T hT).1 x' x
  rw [hR]
  constructor
  · rintro ⟨z, e1, e2⟩
    obtain ⟨y, hy, hr⟩ := (co c w j J E v lw h₁ h₂).2.2.1 z (by rw [← Category.assoc, e2]; exact pts_s c x)
    obtain ⟨L, hL⟩ := lift_ex c (y := y ≫ J.c₂) (by rw [Category.assoc]; exact hy)
    obtain ⟨p, rfl⟩ := pt_ex oa lc R L
    obtain ⟨δ, hδ, -, h⟩ := z_all dc cp lc rc J R h₁ h₂ p (spm c.𝒪.subtype ≫ y) (by rw [Category.assoc, ← hL])
    have e : y ≫ J.c₁ = (R.pt (R.act p δ)).1 ≫ c.a := sec_eq c
      (by rw [Category.assoc, J.ov, hy, lift_f]) (by rw [← Category.assoc]; exact h)
    refine ⟨p, δ, hδ, red_eq c ?_, red_eq c ?_⟩
    · rw [hL, ← Category.assoc, hr, e2]
    · rw [← e, ← Category.assoc, hr, e1]
  · rintro ⟨p, δ, hδ, rfl, rfl⟩
    obtain ⟨z, e2, e1, -⟩ := z_int dc cp lc rc J R h₁ h₂ co p hδ
    exact ⟨spm (residue c.𝒪) ≫ z, by rw [Category.assoc, e1, lift_reduction_comp_inclusion₂], by rw [Category.assoc, e2, lift_reduction_comp_inclusion₂]⟩

theorem rep_iff (lw' : LocalDataAtPlace₂ c.D c.L w v) (x' x : c.A.Pts) (u u' : NaiveModuliObject₃ c.i c.κ) (hu : c.AtK x u) (hu' : c.AtK x' u') :
    T.Rel x' x ↔ ∃ z φ, J.Rep c.sκ z u u' φ ∧ TyL c.L w j u u' φ := by
  have hR := ((co c w j J E v lw' h₁ h₂).2.1 T hT).1 x' x
  rw [hR]
  constructor
  · rintro ⟨z, e1, e2⟩
    obtain ⟨φ, h⟩ := J.ex c.sκ z u u' (e2 ▸ hu) (e1 ▸ hu')
    exact ⟨z, φ, h, J.typ h⟩
  · rintro ⟨z, φ, h, -⟩
    exact ⟨z, at_eq c (J.at₁ h) hu', at_eq c (J.at₂ h) hu⟩
end
end DerivedPatching.InfiniteLevelPointLifts
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open DerivedPatching.InfiniteLevelPointLifts

theorem MiddleDegreeVanishing.HeckeCorrespondence.infiniteLevelPoints_geometry (dc : MiddleDegreeVanishing.HeckeCorrespondence.IsogenyLatticeDictionary₂) (cp : MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrGeometricPoints) (co : MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrIntegralPoints) (oa : MiddleDegreeVanishing.HeckeCorrespondence.ObjAt) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus)
    (rc : MiddleDegreeVanishing.SG.RelCalc) : MiddleDegreeVanishing.HeckeCorrespondence.ClosedPointLiftsAndCounts := by
  intro c w E _ _ v G
  have hy := pt_ex oa lc G.R
  refine ⟨fun p a ha => act_k dc lc G.R p ha, hy, fun x => ?_, fun j h₁ h₂ => ?_⟩
  · obtain ⟨y, rfl⟩ := pts_lift c x
    obtain ⟨p, rfl⟩ := hy y
    exact ⟨p, rfl⟩
  · have := G.hT j h₁ h₂
    exact ⟨count dc cp lc rc _ G.R h₁ h₂ co _ this,
      fun p δ hδ => z_int dc cp lc rc _ G.R h₁ h₂ co p hδ,
      rel_iff dc cp lc rc _ G.R h₁ h₂ co oa _ this,
      fun x' x u u' hu hu' => rep_iff dc cp lc rc _ h₁ h₂ co oa _ this G.lw x' x u u' hu hu'⟩

end
end
