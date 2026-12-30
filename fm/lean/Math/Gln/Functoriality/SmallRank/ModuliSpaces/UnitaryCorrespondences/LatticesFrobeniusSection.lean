import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace DerivedPatching.SpecialFibreFrobenius
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem mv_cancel (η : LocalGL4 v) (a : VLf v) : η.val *ᵥ (η⁻¹.val *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
theorem lat_mul (δ η : LocalGL4 v) (y : VLf v) : y ∈ UnitarySimilitudeShimura.lat v 4 δ ↔ η.val *ᵥ y ∈ UnitarySimilitudeShimura.lat v 4 (η * δ) := by
  constructor
  · rintro ⟨y₀, h, rfl⟩
    exact ⟨y₀, h, by rw [Units.val_mul, Matrix.mulVec_mulVec]⟩
  · rintro ⟨y₀, h, e⟩
    refine ⟨y₀, h, ?_⟩
    have e' : η.val *ᵥ y = η.val *ᵥ (δ.val *ᵥ y₀) := by rw [e, Units.val_mul, Matrix.mulVec_mulVec]
    have m2 : ∀ a : VLf v, η⁻¹.val *ᵥ (η.val *ᵥ a) = a := fun a => by simp
    rw [← m2 y, e', m2]
theorem flat_back {U : Submodule (DefiniteUnitaryGroup.Ew E v) (VLf v)} {η : LocalGL4 v} (h : IsFLat U η 1) :
    IsFLat (U.comap η.val.mulVecLin) 1 η⁻¹ := by
  have m2 : ∀ a : VLf v, η⁻¹.val *ᵥ (η.val *ᵥ a) = a := fun a => by simp
  have l1 : ∀ a : VLf v, a ∈ UnitarySimilitudeShimura.lat v 4 (1 : LocalGL4 v) ↔ η.val *ᵥ a ∈ UnitarySimilitudeShimura.lat v 4 η := fun a => by
    have := lat_mul 1 η a
    rwa [mul_one] at this
  intro y
  have e1 : y ∈ UnitarySimilitudeShimura.lat v 4 η⁻¹ ↔ η.val *ᵥ y ∈ UnitarySimilitudeShimura.lat v 4 (1 : LocalGL4 v) := by simpa using lat_mul η⁻¹ η y
  rw [e1, h (η.val *ᵥ y)]
  constructor
  · rintro ⟨a, ⟨ha, haU⟩, b, hb, c, hc, e⟩
    refine ⟨η⁻¹.val *ᵥ a, ⟨(l1 _).2 (by rwa [mv_cancel]), ?_⟩, η⁻¹.val *ᵥ b, (l1 _).2 (by rwa [mv_cancel]), c, hc, ?_⟩
    · show η.val.mulVecLin _ ∈ U
      rw [Matrix.mulVecLin_apply, mv_cancel]; exact haU
    · rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← e, m2]
  · rintro ⟨a, ⟨ha, haU⟩, b, hb, c, hc, rfl⟩
    exact ⟨η.val *ᵥ a, ⟨(l1 _).1 ha, haU⟩, η.val *ᵥ b, (l1 _).1 hb, c, hc, by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
variable {c : Cy} {w : c.D.I}
theorem isIntegralVector_single (j : Fin 4) : IsIntegralVector₄ (Pi.single j 1 : VLf v) := fun i => by
  by_cases h : i = j
  · subst h; simp
  · simp [h]
theorem inc_int (lw : LocalDataAtPlace₂ c.D c.L w v) {g : LocalGL4 v} (h : lw.inc g ∈ c.i.K) : g ∈ KLf v := by
  have m : ∀ a, lw.ι₁ a ∈ c.D.Λ ↔ IsIntegralVector₄ a := fun a => by
    have := lw.mem a 0 0 lw.Vo.zero_mem
    simpa [IsIntegralVector₄] using this
  have key : ∀ a, IsIntegralVector₄ (g.val *ᵥ a) ↔ IsIntegralVector₄ a := fun a => by
    rw [← m, ← m, ← lw.inc₁]; exact h.1 _
  refine Subgroup.subset_closure (show g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 from ⟨fun i j => ?_, fun i j => ?_⟩)
  · have := (key _).2 (isIntegralVector_single j) i
    simpa using this
  · have := (key (g⁻¹.val *ᵥ Pi.single j 1)).1 (by rw [mv_cancel]; exact isIntegralVector_single j) i
    simpa using this
theorem cls_eq (cp : HeckeCorrGeometricPoints) (lw : LocalDataAtPlace₂ c.D c.L w v) (R : GoodReductionPoints c w lw) (J : HeckeCorrespondenceScheme₂ c.toCx w 2) (p : R.P) {η₁ η₂ : LocalGL4 v}
    (h₁ : η₁⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2) (h₂ : η₂⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2) {z : Sp c.Ω ⟶ J.C}
    (i₁ : IsPt J c.sΩ (lw.inc η₁⁻¹) z (R.tpt (R.act p η₁)) (R.tpt p))
    (i₂ : IsPt J c.sΩ (lw.inc η₂⁻¹) z (R.tpt (R.act p η₂)) (R.tpt p)) : η₁⁻¹ * η₂ ∈ KLf v := by
  have inj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  obtain ⟨a, ha, hr, hk⟩ := ((cp c.toCx w 2 J E v lw c.Ω c.sΩ (by norm_num) (by norm_num) inj _ h₁).2.2.2.2 _ h₂ _ _ _ _ _ _
    i₁ i₂).1 rfl
  have rc := MiddleDegreeVanishing.SG.Done.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have r₃ := rc.2.1 _ _ _ _ _ (rc.2.1 _ _ _ _ _ (R.rel p η₁) hr) (rc.2.2.1 _ _ _ (R.rel p η₂))
  rw [map_inv, inv_inv, map_inv] at hk
  have e := rc.2.2.2.2.2 c.i _ _ hk r₃
  have e2 : a = lw.inc (η₁⁻¹ * η₂) := by
    rw [map_mul, map_inv]
    rw [mul_inv_eq_one] at e
    rw [← e]; group
  exact inc_int lw (e2 ▸ ha)
end DerivedPatching.SpecialFibreFrobenius
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace DerivedPatching.SpecialFibreFrobenius
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {c : Cy} {w : c.D.I}
theorem red_i (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  have : y.red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ y.1 := c.A.sqs.lift_fst _ _ _
  rw [Cy.ia, reassoc_of% this]
theorem sT_self : c.sT c.κ = c.sκ := RingHom.ext fun _ => rfl
theorem sp_eq (rq : RSysEq) (lt : HeckeTypeLattices) (G : LocalCorrespondenceData c w v) {p : G.R.P} {δ : LocalGL4 v} (ho : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p)))
    (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2) (hf : IsFLat (G.R.sys.W₁ p) 1 δ) (z : Sp c.𝒪 ⟶ (G.J 2 (by omega) (by omega)).C)
    (h₂ : z ≫ (G.J 2 (by omega) (by omega)).c₂ = (G.R.pt p).1 ≫ c.a)
    (h₁ : z ≫ (G.J 2 (by omega) (by omega)).c₁ = (G.R.pt (G.R.act p δ)).1 ≫ c.a)
    (hi : IsPt (G.J 2 (by omega) (by omega)) c.sΩ (G.lw.inc δ) (spm c.𝒪.subtype ≫ z) (G.R.tpt p) (G.R.tpt (G.R.act p δ))) :
    spm (residue c.𝒪) ≫ z = (G.R.pt p).red.1 ≫ G.Φ.sF := by
  have hz₂ : (spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₂ = (G.R.pt p).red.1 ≫ c.ia := by
    rw [red_i, Category.assoc, h₂]
  have hz₁ : (spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₁ = (G.R.pt (G.R.act p δ)).red.1 ≫ c.ia := by
    rw [red_i, Category.assoc, h₁]
  have a₂ : c.toCx.At c.sκ ((spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₂) (G.R.u p) := by
    rw [hz₂]; exact G.R.holds_at_field p
  have a₁ : c.toCx.At c.sκ ((spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₁) (G.R.u (G.R.act p δ)) := by
    rw [hz₁]; exact G.R.holds_at_field _
  obtain ⟨φ, hφ⟩ := (G.J 2 (by omega) (by omega)).ex c.sκ _ _ _ a₂ a₁
  have hred := G.R.redJ 2 _ p (by omega) (by omega) δ hδ z φ hi hφ
  have hb := ((lt E v c.L.l G.lw.deg).2.1 2 (by omega) δ hδ).1
  have ft := (((rq c.D.O c.D.I c.L c.D.g c.κ E v w c.i.t G.R.sys (lz c) G.lw.deg c.ht p δ δ 1 φ φ hb hb hred hred).2
    ho hδ rfl).2 hf)
  exact G.Φ.uniq c.κ _ _ _ _ φ (sT_self (c := c) ▸ hφ) ft hz₂
theorem frobeniusType_of_closedPoint (bc : BCCalc) (fo : KernelConditionOpenAtOrdinary) {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra c.κ T]
    [Module.Finite c.κ T] (π : T →ₐ[c.κ] c.κ) {uT vT : NaiveModuliObject₃ c.i T} {u₀ v₀ : NaiveModuliObject₃ c.i c.κ} {g : u₀.X.A ⟶ uT.X.A}
    {g' : v₀.X.A ⟶ vT.X.A} (hg : IsBaseChangeUpToBundles π.toRingHom uT u₀ g) (hg' : IsBaseChangeUpToBundles π.toRingHom vT v₀ g') {φ : Hom uT.X vT.X}
    {φ₀ : Hom u₀.X v₀.X} (cm : Hom.m φ₀ ≫ g' = g ≫ Hom.m φ) (rk : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u₀)) (ord : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u₀))
    (ty : TyL c.L w 2 uT vT φ) (ft₀ : FTy c.toCx w u₀ v₀ φ₀) : FTy c.toCx w uT vT φ := by
  have ob₁ : IsActionBaseChange₂ π.toRingHom (underlyingSchemeWithAction uT) (underlyingSchemeWithAction u₀) g := ⟨hg.1, hg.2.1⟩
  have ob₂ : IsActionBaseChange₂ π.toRingHom (underlyingSchemeWithAction vT) (underlyingSchemeWithAction v₀) g' := ⟨hg'.1, hg'.2.1⟩
  have h := (bc c.D.O c.D.I c.L c.D.g T c.κ π.toRingHom).2 (underlyingSchemeWithAction uT) (underlyingSchemeWithAction vT) (underlyingSchemeWithAction uT) (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction v₀) (underlyingSchemeWithAction u₀) g g' g ob₁ ob₂ ob₁
  have atPlace₃ : c.L.AtW w 1 (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction v₀) (_root_.UnitaryShimuraModels.Cl.pbc g (pcl uT)) (_root_.UnitaryShimuraModels.Cl.pbc g' (pcl vT)) φ₀ :=
    (h.2.2 φ φ₀ cm).2.2.2.2.1 w 1 (pcl uT) (pcl vT) ty.1.toAtW
  have ft₁ : c.L.IsFrobeniusType₂ w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction v₀) (_root_.UnitaryShimuraModels.Cl.pbc g (pcl uT)) (_root_.UnitaryShimuraModels.Cl.pbc g' (pcl vT)) φ₀ :=
    ⟨{ toAtW := atPlace₃, dv := ft₀.1.dv, dg := ft₀.1.dg, dgc := ft₀.1.dgc }, ft₀.2⟩
  exact fo c.D.O c.D.I c.L c.D.g c.κ T π w (underlyingSchemeWithAction uT) (underlyingSchemeWithAction vT) (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction v₀) g g' (pcl uT) (pcl vT)
    φ φ₀ (lz c) ob₁ ob₂ cm rk ord ty.1 ft₁
theorem sec_eq (st : StrMem) (oa : ObjAt) (bc : BCCalc) (fo : KernelConditionOpenAtOrdinary) {J : HeckeCorrespondenceScheme₂ c.toCx w 2} (Φ : FrobeniusSectionData₃ c w J) {x : c.A.Pts}
    (hx : x.pt ∉ c.clo (c.NonordinaryStratum w)) {T : Type} [CommRing T] [IsLocalRing T] [Algebra c.κ T] [Module.Finite c.κ T]
    (π : T →ₐ[c.κ] c.κ) (t : Sp T ⟶ J.C) (xT : Sp T ⟶ c.A.Xs) (hf : xT ≫ c.A.fs = spm (algebraMap c.κ T))
    (h₁ : spm π.toRingHom ≫ t = x.1 ≫ Φ.sF) (h₂ : t ≫ J.c₂ = xT ≫ c.ia) : t = xT ≫ Φ.sF := by
  have : IsNoetherianRing T := IsNoetherianRing.of_finite c.κ T
  have o₂ : (t ≫ J.c₂) ≫ c.S.f = spm (c.sT T) := by rw [h₂]; exact specialFibre_point_over_base hf
  have o₁ : (t ≫ J.c₁) ≫ c.S.f = spm (c.sT T) := by rw [Category.assoc, J.ov, ← Category.assoc]; exact o₂
  obtain ⟨uT, huT⟩ := (oa c.toCx).1 T (c.sT T) _ o₂
  obtain ⟨vT, hvT⟩ := (oa c.toCx).1 T (c.sT T) _ o₁
  obtain ⟨φ, hφ⟩ := J.ex (c.sT T) t uT vT huT hvT
  have hσ : π.toRingHom.comp (c.sT T) = c.sT c.κ := RingHom.ext fun y => π.commutes _
  have q₂ : (spm π.toRingHom ≫ t ≫ J.c₂) ≫ c.S.f = spm (π.toRingHom.comp (c.sT T)) := by
    rw [Category.assoc, o₂]; exact (specMap_comp₁₆ _ _).symm
  have q₁ : (spm π.toRingHom ≫ t ≫ J.c₁) ≫ c.S.f = spm (π.toRingHom.comp (c.sT T)) := by
    rw [Category.assoc, o₁]; exact (specMap_comp₁₆ _ _).symm
  obtain ⟨u₀, hu₀⟩ := (oa c.toCx).1 c.κ _ _ q₂
  obtain ⟨v₀, hv₀⟩ := (oa c.toCx).1 c.κ _ _ q₁
  obtain ⟨g, hg⟩ := ((oa c.toCx).2.2.1 T c.κ (c.sT T) π.toRingHom _ uT u₀ huT).1 hu₀
  obtain ⟨g', hg'⟩ := ((oa c.toCx).2.2.1 T c.κ (c.sT T) π.toRingHom _ vT v₀ hvT).1 hv₀
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T c.κ π.toRingHom c.D.g c.D.g uT.X u₀.X g vT.X v₀.X g' hg.1 hg'.1
  have cm := (hb φ).1
  have rep := J.bc π.toRingHom u₀ v₀ (b φ) g g' hφ hg hg' cm
  rw [hσ, h₁] at rep
  have ft₀ := Φ.ft c.κ x.1 u₀ v₀ (b φ) rep
  have at₀ : c.AtK x u₀ := by
    have := J.at₂ rep
    rw [Category.assoc, Φ.s₂, sT_self] at this
    exact this
  obtain ⟨-, rk, hY, -⟩ := (st c w).2.2.2 x u₀ at₀
  have ord : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u₀) := not_not.1 (mt hY.2 hx)
  exact Φ.uniq T xT t uT vT φ hφ (frobeniusType_of_closedPoint bc fo π hg hg' cm rk ord (J.typ hφ) ft₀) h₂
end DerivedPatching.SpecialFibreFrobenius
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace DerivedPatching.SpecialFibreFrobenius
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {c : Cy} {w : c.D.I}
abbrev J2 (G : LocalCorrespondenceData c w v) : HeckeCorrespondenceScheme₂ c.toCx w 2 := G.J 2 (by omega) (by omega)
abbrev LatticeClassesOverPlane (U : Submodule (DefiniteUnitaryGroup.Ew E v) (VLf v)) : Type := {η : LocalGL4 v ⧸ KLf v // η.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2 ∧ IsFLat U η.out 1}
theorem per (st : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gf : CorrespondenceClosedPointProperties) (rs : ReductionSystemSubspaces₂) (G : LocalCorrespondenceData c w v) (p' : G.R.P)
    (ord' : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p'))) {η : LocalGL4 v} (hT : η⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2) (h : IsFLat (G.R.sys.W₁ p') η 1) :
    IsFLat (G.R.sys.W₁ (G.R.act p' η)) 1 η⁻¹ ∧ (G.R.pt (G.R.act p' η)).red.pt ∉ c.clo (c.NonordinaryStratum w) ∧
      (G.R.pt (G.R.act p' η)).red.map G.Φ.F G.Φ.ov = (G.R.pt p').red := by
  have back : G.R.act (G.R.act p' η) η⁻¹ = p' := by rw [← G.R.act_mul, mul_inv_cancel, G.R.act_one]
  have fl : IsFLat (G.R.sys.W₁ (G.R.act p' η)) 1 η⁻¹ := by
    have e : G.R.sys.W₁ (G.R.act p' η) = (G.R.sys.W₁ p').comap η.val.mulVecLin :=
      (rs c.D.O c.D.I c.L c.D.g c.κ E v w c.i.t G.R.sys (lz c) G.lw.deg c.ht p').1 η |>.1
    rw [e]; exact flat_back h
  have rel : (G.T 2).Rel (G.R.pt p').red (G.R.pt (G.R.act p' η)).red :=
    (((ga c w E v G.toGD₀).2.2.2 2 (by omega) (by omega)).2.2.1 _ _).2 ⟨_, η⁻¹, hT, rfl, by rw [back]⟩
  have hY' : (G.R.pt p').red.pt ∉ c.clo (c.NonordinaryStratum w) := fun h =>
    (((st c w).2.2.2 _ _ (G.R.holds_at_field p')).2.2.1.1 h) ord'
  have hY := fun h => hY' ((((gb c w E v G.toGD₀).2.2.1 w 2 (by omega) (by omega) _ _ rel).1).2 h)
  have hm := (gf c w E v G).2.1 _ η⁻¹ hY fl
  rw [back] at hm
  exact ⟨fl, hY, hm.symm⟩
theorem fam (st : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gf : CorrespondenceClosedPointProperties) (rs : ReductionSystemSubspaces₂) (rq : RSysEq) (lt : HeckeTypeLattices) (cp : HeckeCorrGeometricPoints) (cl : ClosedPointsClosure)
    (fr : FrobeniusRadicial₂) (G : LocalCorrespondenceData c w v) (x' : c.A.Pts) (hx' : x' ∉ c.NonordinaryStratum w) :
    ∃ (x : c.A.Pts) (p' : G.R.P) (I : Type) (_ : Finite I) (z : I → (Sp c.𝒪 ⟶ (J2 G).C)), Nat.card I = c.L.l ^ 4 ∧
      x.pt ∉ c.clo (c.NonordinaryStratum w) ∧ x.map G.Φ.F G.Φ.ov = x' ∧ (G.R.pt p').red = x' ∧ Function.Injective z ∧
      (∀ i, z i ≫ (J2 G).c₁ = (G.R.pt p').1 ≫ c.a) ∧ ∀ i, spm (residue c.𝒪) ≫ z i = x.1 ≫ G.Φ.sF := by
  obtain ⟨p', rfl⟩ := (ga c w E v G.toGD₀).2.2.1 x'
  have ord' : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p')) := by_contra fun h => hx' ⟨_, G.R.holds_at_field p', h⟩
  have W := rs c.D.O c.D.I c.L c.D.g c.κ E v w c.i.t G.R.sys (lz c) G.lw.deg c.ht p'
  obtain ⟨-, -, hc⟩ := (lt E v c.L.l G.lw.deg).2.2 _ (W.2.2.2.2.1 ord').2
  have hl : c.L.l ^ 4 ≠ 0 := pow_ne_zero _ c.L.prime.ne_zero
  have hfin := Nat.finite_of_card_ne_zero (hc ▸ hl)
  have hne := (Nat.card_pos_iff.1 (hc ▸ Nat.pos_of_ne_zero hl)).1
  obtain ⟨i₀⟩ := hne
  have P := fun i : LatticeClassesOverPlane (G.R.sys.W₁ p') =>
    per st ga gb gf rs G p' ord' i.2.1 i.2.2
  have same : ∀ i : LatticeClassesOverPlane (G.R.sys.W₁ p'), (G.R.pt (G.R.act p' i.1.out)).red = (G.R.pt (G.R.act p' i₀.1.out)).red := fun i => by
    have e : SmoothAmbientOverTrait.Pts.pt ((G.R.pt (G.R.act p' i.1.out)).red.map G.Φ.F G.Φ.ov) =
      SmoothAmbientOverTrait.Pts.pt ((G.R.pt (G.R.act p' i₀.1.out)).red.map G.Φ.F G.Φ.ov) := by rw [(P i).2.2, (P i₀).2.2]
    exact (cl c.κ c.A.Xs c.A.fs).2.2.2.1 (F_inj fr G.Φ e)
  have hz : ∀ i : LatticeClassesOverPlane (G.R.sys.W₁ p'),
      ∃ z : Sp c.𝒪 ⟶ (J2 G).C, z ≫ (J2 G).c₁ = (G.R.pt p').1 ≫ c.a ∧
        IsPt (J2 G) c.sΩ (G.lw.inc i.1.out⁻¹) (spm c.𝒪.subtype ≫ z) (G.R.tpt (G.R.act p' i.1.out)) (G.R.tpt p') ∧
        spm (residue c.𝒪) ≫ z = (G.R.pt (G.R.act p' i₀.1.out)).red.1 ≫ G.Φ.sF := fun i => by
    have back : G.R.act (G.R.act p' i.1.out) i.1.out⁻¹ = p' := by rw [← G.R.act_mul, mul_inv_cancel, G.R.act_one]
    obtain ⟨z, h₂, h₁, hi⟩ := ((ga c w E v G.toGD₀).2.2.2 2 (by omega) (by omega)).2.1 (G.R.act p' i.1.out) _ i.2.1
    have ho : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u (G.R.act p' i.1.out))) :=
      not_not.1 (mt ((st c w).2.2.2 _ _ (G.R.holds_at_field _)).2.2.1.2 (P i).2.1)
    have e := sp_eq rq lt G ho i.2.1 (P i).1 z h₂ h₁ hi
    rw [same i] at e
    rw [back] at h₁ hi
    exact ⟨z, h₁, hi, e⟩
  choose z h₁ hi hs using hz
  refine ⟨_, p', _, hfin, z, hc, (P i₀).2.1, (P i₀).2.2, rfl, fun i j e => ?_, h₁, hs⟩
  have hij := cls_eq cp G.lw G.R (J2 G) p' i.2.1 j.2.1 (hi i) (e ▸ hi j)
  refine Subtype.ext ?_
  rw [← QuotientGroup.out_eq' i.1, ← QuotientGroup.out_eq' j.1]
  exact QuotientGroup.eq.2 hij
end DerivedPatching.SpecialFibreFrobenius
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace DerivedPatching.SpecialFibreFrobenius
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {c : Cy} {w : c.D.I}
theorem lenT (st : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gf : CorrespondenceClosedPointProperties) (rs : ReductionSystemSubspaces₂) (rq : RSysEq) (lt : HeckeTypeLattices) (cp : HeckeCorrGeometricPoints) (cl : ClosedPointsClosure)
    (fr : FrobeniusRadicial₂) (oa : ObjAt) (bc : BCCalc) (fo : KernelConditionOpenAtOrdinary) (sl : SecLen) (cj : HeckeCorrLegsProper) (G : LocalCorrespondenceData c w v) (x' : c.A.Pts) (hx' : x' ∉ c.NonordinaryStratum w) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.κ T) (_ : Module.Finite c.κ T) (x : Sp T ⟶ c.A.Xs),
      c.L.l ^ 4 ≤ Module.finrank c.κ T ∧ Mono x ∧ x ≫ G.Φ.F = spm (algebraMap c.κ T) ≫ x'.1 := by
  obtain ⟨x, p', I, _, z, hc, hY, hF, hp, hz, h₁, hs⟩ := fam st ga gb gf rs rq lt cp cl fr G x' hx'
  have := (cj c.toCx w 2 (J2 G)).1
  have e := Finite.equivFinOfCardEq hc
  have hx : x'.1 ≫ c.ia = spm (residue c.𝒪) ≫ (G.R.pt p').1 ≫ c.a := by rw [← hp]; exact red_i _
  have hF' : x.1 ≫ G.Φ.F = x'.1 := congrArg Subtype.val hF
  have hsec : (x.1 ≫ G.Φ.sF) ≫ (J2 G).c₁ = spm (residue c.𝒪) ≫ (G.R.pt p').1 ≫ c.a := by
    rw [Category.assoc, G.Φ.s₁, reassoc_of% hF', hx]
  have hz' : ∀ a b : Fin (c.L.l ^ 4), pullback.lift (z (e.symm a)) (𝟙 _) (by rw [h₁, Category.id_comp]) =
      pullback.lift (f := (J2 G).c₁) (g := (G.R.pt p').1 ≫ c.a) (z (e.symm b)) (𝟙 _) (by rw [h₁, Category.id_comp]) → e.symm a = e.symm b :=
    fun a b h => hz (by
      have e : _ ≫ pullback.fst _ _ = _ ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst (J2 G).c₁ ((G.R.pt p').1 ≫ c.a)) h
      rwa [pullback.lift_fst, pullback.lift_fst] at e)
  obtain ⟨T, iR, iL, iA, iF, t, π, hN, hm, ho, hπ⟩ := sl c.𝒪 (pullback (J2 G).c₁ ((G.R.pt p').1 ≫ c.a)) (pullback.snd _ _) (c.L.l ^ 4)
    (fun k => pullback.lift (z (e.symm k)) (𝟙 _) (by rw [h₁, Category.id_comp]))
    (pullback.lift (x.1 ≫ G.Φ.sF) (spm (residue c.𝒪)) hsec) (Nat.pow_pos c.L.prime.pos)
    (fun a b h => e.symm.injective (hz' a b h)) (fun _ => pullback.lift_snd _ _ _)
    (fun k => pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hs])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]))
  have hS : t ≫ pullback.snd _ _ = spm (algebraMap c.κ T) ≫ spm (residue c.𝒪) := by rw [ho]; exact specMap_comp₁₆ _ _
  have hJ : (t ≫ pullback.fst _ _) ≫ (J2 G).c₁ = (spm (algebraMap c.κ T) ≫ x'.1) ≫ c.ia := by
    rw [Category.assoc, pullback.condition, reassoc_of% hS, Category.assoc, hx]
  have hf' : (spm (algebraMap c.κ T) ≫ x'.1) ≫ c.A.fs = spm (algebraMap c.κ T) := by
    rw [Category.assoc, x'.2, Category.comp_id]
  have o : ((t ≫ pullback.fst _ _) ≫ (J2 G).c₂) ≫ c.S.f = spm (c.sT T) := by
    rw [Category.assoc, ← (J2 G).ov, ← Category.assoc, hJ]; exact specialFibre_point_over_base hf'
  obtain ⟨xT, h₂, hf⟩ := exists_specialFibre_lift _ o
  have hπ' : spm π.toRingHom ≫ t ≫ pullback.fst _ _ = x.1 ≫ G.Φ.sF := by
    rw [← Category.assoc, hπ, pullback.lift_fst]
  have key := sec_eq st oa bc fo G.Φ hY π _ xT hf hπ' h₂.symm
  refine ⟨T, iR, iA, iF, xT, hN, ⟨fun {Z} a b hab => ?_⟩, specialFibre_ext_of_comp_eq ?_ ?_⟩
  · refine (cancel_mono t).1 (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, key, reassoc_of% hab]
    · rw [Category.assoc, Category.assoc, hS, ← hf, Category.assoc, reassoc_of% hab]
  · rw [Category.assoc, ← G.Φ.s₁, ← Category.assoc, ← key, ← hJ]
  · rw [Category.assoc, G.Φ.ov, hf, hf']
end DerivedPatching.SpecialFibreFrobenius
namespace MiddleDegreeVanishing.HeckeCorrespondence
open DerivedPatching.SpecialFibreFrobenius
theorem superspecialCodimFour_of_heckeCorrLegsProper (ld : LenDim) (st : StrMem) (ga : ClosedPointLiftsAndCounts) (gb : StrataStabilityOffBasicLocus) (gf : CorrespondenceClosedPointProperties) (rs : ReductionSystemSubspaces₂) (rq : RSysEq) (lt : HeckeTypeLattices) (cp : HeckeCorrGeometricPoints)
    (cl : ClosedPointsClosure) (fr : FrobeniusRadicial₂) (oa : ObjAt) (bc : BCCalc) (fo : KernelConditionOpenAtOrdinary) (sl : SecLen) (cj : HeckeCorrLegsProper) : SuperspecialCodimFour :=
  fun c w E _ _ v G m hd hm => by
  have := F_fin fr G.Φ
  exact ld c.κ c.L.l c.D.g 4 m c.A.Xs c.A.fs G.Φ.F G.S (c.clo (c.PS w)) (c.NonordinaryStratum w)ᶜ G.Φ.ov G.S_over₂ isClosed_closure hm
    (fun x hx => (gf c w E v G).2.2.1 x hx) hd (fun x' hx' => lenT st ga gb gf rs rq lt cp cl fr oa bc fo sl cj G x' hx')
    (fun T _ _ _ _ σ x₁ x₂ hσ h₁ h₂ e => fr c w _ G.Φ T σ x₁ x₂ hσ h₁ h₂ e)
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
