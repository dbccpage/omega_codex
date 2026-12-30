import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.MarkingsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ShimuraVarietyExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LieAlgebraStatements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomomorphismDescent
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (spm)
namespace ModuliTestPoints
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
open ShimuraModelExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {K K' : Type} [Field K] [Field K']
  [Algebra K K'] {s₀ : 𝓞 k →+* K} (S : Sh i s₀)

theorem isReduced_pullback_field_extension₂ [CharZero K] : IsReduced (pullback S.c (pullback.fst S.π (spm (algebraMap K K')))) := by
  have := S.red
  have := S.cl
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  have g := geometricallyReduced_of_isReduced_of_charZero K S.f
  have h := (geometricallyReduced_iff _).1 g
  have h1 : IsReduced (pullback S.f (spm (algebraMap K K'))) := pullback_of_geometrically h K' _
  exact isReduced_of_isOpenImmersion (isPullback_model_localization S K').isoPullback.hom

def fldSh [CharZero K] : Sh i ((algebraMap K K').comp s₀) where
  toMod := locMod S K' qProjBC
  X := pullback S.c (pullback.fst S.π (spm (algebraMap K K')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_model_localization S K') S.flat
  red := isReduced_pullback_field_extension₂ S
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap K K')) u (hs.comp (algebraMap K K').injective))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap K K'))) hx).trans (locMod_pt_fst S K' qProjBC s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S K' qProjBC).pt s u) (by rw [hx]; exact (locMod_pt_fst S K' qProjBC s u).symm),
        pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap K K'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x) =
          (spm (algebraMap K K')).base ((pullback.snd S.π (spm (algebraMap K K'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap K K') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap K K'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (algebraMap K K').injective
    change (pullback.fst S.π (spm (algebraMap K K'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap K K')))).base z, pt_cond _ _ z⟩

end ModuliTestPoints

theorem shField_holds : ShField := by
  intro k _ _ D i K K' _ _ _ σ s₀ S hs
  letI : Algebra K K' := σ.toAlgebra
  have := S.cl
  have := ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  refine ⟨ModuliTestPoints.fldSh S, pullback.fst _ _, pullback.fst _ _, ShimuraModelExistence.isPullback_model_localization S K', pullback.condition,
    fun T _ s u => ShimuraModelExistence.locMod_pt_fst S K' ShimuraModelExistence.qProjBC s u, fun n h => ?_⟩
  exact ShimuraModelAssembly.comp_dim σ S.f _ _ (ShimuraModelExistence.isPullback_model_localization S K') n h
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (bcQ app_pointBaseChange pointBaseChange_eq_of_comp pointBaseChange_injective exists_torsion_pointBaseChange_eq pointBaseChange_comp₂ oLinear_baseChange)
open AbS Cl Lvc Polarisation
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {σ : Ω →+* Ω'} {g g' : ℕ}
  {X : AbS Ω g} {X' : AbS Ω' g} {gA : X'.A ⟶ X.A} {Y : AbS Ω g'} {Y' : AbS Ω' g'} {gB : Y'.A ⟶ Y.A}





theorem exists_marking_baseChange₂ [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] {X : AbS Ω D.g} {X' : AbS Ω' D.g} {gA : X'.A ⟶ X.A}
    (hb : IsBC σ X X' gA) {ι : D.O →+* End X} {ι' : D.O →+* End X'}
    (hi : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) {L : X.A.Modules} {L' : X'.A.Modules}
    (hL : LocallyIsomorphicOnBase X' (pb gA L) L') {t : ℕ} (μ : Mark D X ι L t) :
    ∃ μ' : Mark D X' ι' L' t, ∀ y, (μ'.η y).1 ≫ gA = spm σ ≫ (μ.η y).1 := by
  obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field X'.f _ _).1 hL
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have ht : ∀ (m : ℕ) (y : D.V), m • y ∈ D.Λ → m • bcQ hb (μ.η y) = 0 := fun m y h => by
    rw [← map_nsmul, ← map_nsmul, (μ.ker _).2 h, map_zero]
  refine ⟨⟨(bcQ hb).comp μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_,
    ⟨(Units.map σ.toMonoidHom).comp ζ, ?_, fun m y y' hm h1 h2 => ?_⟩⟩, fun y => pointBaseChange_comp₂ hb _⟩
  · change bcQ hb (μ.η (b • y)) = orderActionOnPoints ι' b (bcQ hb (μ.η y))
    rw [μ.lin]; exact (app_pointBaseChange hb hb (End.h (ι b)) (End.h (ι' b)) (hi b) _).symm
  · change bcQ hb (μ.η y) = 0 ↔ _
    rw [← μ.ker y, map_eq_zero_iff _ (pointBaseChange_injective hb)]
  · obtain ⟨x0, h0, rfl⟩ := exists_torsion_pointBaseChange_eq hb n hn x hx
    obtain ⟨y, rfl⟩ := μ.surj x0 n hn h0
    exact ⟨y, rfl⟩
  · exact (Units.map_injective σ.injective).comp hζ
  · exact W.iso e.symm (W.bc hb (pointBaseChange_comp₂ hb _) (pointBaseChange_comp₂ hb _) (ht m y h1) (hw m y y' hm h1 h2))
end
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

omit [CharZero Ω'] in
theorem exists_infiniteLevelPoint_baseChange₃ (hOB : ObjectBaseChangeCompatibility) (hs : IsUnit (s D.dis)) (p : InfiniteLevelPoint₃ D s) : ∃ p' : InfiniteLevelPoint₃ D (σ.comp s), InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p' := by
  obtain ⟨-, h2, h3⟩ := hOB k D Ω Ω' σ
  obtain ⟨u', gA, hu⟩ := h2 1 p.toPObj
  obtain ⟨μ', hμ⟩ := exists_marking_baseChange₂ hu.1 hu.2.1 hu.2.2 p.μ
  have hK := (h3 p.X u'.X gA p.i u'.i hu.1 hu.2.1).1 s hs p.kott
  have hP : Pos u'.X u'.L := fun κ _ _ sk => by
    obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1 hu.2.2
    rw [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback σ p.X.f u'.X.f gA hu.1.pb p.L u'.L e κ sk]
    exact p.pos κ _
  exact ⟨{ toPObj := u', pos := hP, kott := hK, μ := μ' }, gA, hu, hμ⟩

omit [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω'] in
theorem marking_eta_eq_baseChange {p : InfiniteLevelPoint₃ D s} {p' : InfiniteLevelPoint₃ D (σ.comp s)} {g : p'.X.A ⟶ p.X.A} (hb : IsBC σ p.X p'.X g)
    (h : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1) (y : D.V) : p'.μ.η y = bcQ hb (p.μ.η y) :=
  (pointBaseChange_eq_of_comp hb (h y)).symm

theorem rel_fwd (bh : HomBaseChange) {p q : InfiniteLevelPoint₃ D s} {p' q' : InfiniteLevelPoint₃ D (σ.comp s)} {δ : D.G} (hp : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p')
    (hq : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ q q') (h : Rel δ p q) : Rel δ p' q' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨gq, hq1, hq2⟩ := hq
  obtain ⟨m, c, c', φ, hm, hc, hc', hl, hcl, hη⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp q.X q'.X gq hp1.1 hq1.1
  have hw := (hb φ).1
  refine ⟨m, c, c', b φ, hm, hc, hc', oLinear_baseChange hq1.1 hp1.2.1 hq1.2.1 hw hl, ?_, fun y => ?_⟩
  · rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q'.inv p'.inv]
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q.inv p.inv] at hcl
    intro T t x y
    have e : ∀ z : p'.X.Pt t, Obj.pu hq1.1 t _ rfl (Hom.app (b φ) t z) = Hom.app φ _ (Obj.pu hp1.1 t _ rfl z) :=
      fun z => Subtype.ext (by
        change (z.1 ≫ Hom.m (b φ)) ≫ gq = (z.1 ≫ gp) ≫ Hom.m φ
        rw [Category.assoc, hw, Category.assoc])
    rw [Obj.pairing_baseChange hq1.1 q.inv q'.inv hq1.2.2 rfl, Obj.pairing_baseChange hp1.1 p.inv p'.inv hp1.2.2 rfl, e, e]
    exact hcl _ _ _ _
  · rw [marking_eta_eq_baseChange hp1.1 hp2, marking_eta_eq_baseChange hq1.1 hq2, app_pointBaseChange hp1.1 hq1.1 φ (b φ) hw, hη]
end SG.ModuliTestPoints

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (isDifferential_comp₅ isIso_baseChange lIso_iff_cl_eq oLinear_baseChange specMap_algebraMap_comm)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem marking_point_comp_eq_of_baseChange {i : Lev D} {p : InfiniteLevelPoint₃ D s} {p' : InfiniteLevelPoint₃ D (σ.comp s)} {u : NaiveModuliObject₃ i Ω} {u' : NaiveModuliObject₃ i Ω'} {gp : p'.X.A ⟶ p.X.A}
    {g : u'.X.A ⟶ u.X.A} (hu : IsBC σ u.X u'.X g) (hp : ∀ y, (p'.μ.η y).1 ≫ gp = spm σ ≫ (p.μ.η y).1)
    {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X} (hw : Hom.m θ' ≫ g = gp ≫ Hom.m θ) (z : D.V) (P : u.X.Pt (𝟙 _))
    (P' : u'.X.Pt (𝟙 _)) (hP : P'.1 ≫ g = spm σ ≫ P.1)
    (h : (p.μ.η z).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1) :
    (p'.μ.η z).1 ≫ Hom.m θ' = spm (algebraMap Ω' Ω') ≫ P'.1 := by
  refine hu.pb.hom_ext ?_ ?_
  · rw [Category.assoc, hw, ← Category.assoc, hp z, Category.assoc, h, Category.assoc, hP, ← Category.assoc,
      ← Category.assoc, specMap_algebraMap_comm]
  · rw [Category.assoc, Hom.over, (p'.μ.η z).2, Category.assoc, P'.2, Category.comp_id]

theorem level_image_baseChange (bh : HomBaseChange) {i : Lev D} {p : InfiniteLevelPoint₃ D s} {p' : InfiniteLevelPoint₃ D (σ.comp s)} {u : NaiveModuliObject₃ i Ω} {u' : NaiveModuliObject₃ i Ω'}
    {g : u'.X.A ⟶ u.X.A} (hp : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p') (hu : u.IsNaiveObjectBaseChange₃ σ u' g) (h : IsImageAtLevel₃ i p u) : IsImageAtLevel₃ i p' u' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨hu1, hu2, ⟨eL⟩, hu4, hu5⟩ := hu
  obtain ⟨θ, hiso, hl, hL, h4, h5⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp u.X u'.X g hp1.1 hu1
  have hw := (hb θ).1
  have hU : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have hU' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  refine ⟨b θ, isIso_baseChange hp1.1 hu1 θ _ hw hiso, oLinear_baseChange hu1 hp1.2.1 hu2 hw hl, ?_,
    fun j => marking_point_comp_eq_of_baseChange hu1 hp2 hw _ (u.u.P j) (u'.u.P j) (hu4 j) (h4 j),
    fun r => marking_point_comp_eq_of_baseChange hu1 hp2 hw _ (u.Q r) (u'.Q r) (hu5 r) (h5 r)⟩
  have c1 := (lIso_iff_cl_eq (invertible_pullback _ hU) (invertible_tensorPower p.inv _)).1 hL
  have c2 := (lIso_iff_cl_eq (invertible_pullback gp p.inv) p'.inv).1 hp1.2.2
  have c3 : cl _ (invertible_pullback g hU) = cl _ hU' := cl_eq.2 ⟨eL⟩
  rw [lIso_iff_cl_eq (invertible_pullback _ hU') (invertible_tensorPower p'.inv _), cl_pullback₂ _ hU', ← c3, cl_pullback₂ g hU, picPullback_comp, hw, ← picPullback_comp,
    ← cl_pullback₂ (Hom.m θ) hU (invertible_pullback _ hU), c1, cl_tensorPower p.inv, map_nsmul, cl_tensorPower p'.inv, ← c2, cl_pullback₂ gp p.inv]


theorem lie_vec (hD : ExistsUniqueLieDifferential) (p : InfiniteLevelPoint₃ D s) (j : D.I) (d : p.X.Lie) (Da : Module.End Ω d.V)
    (hDa : Lie.IsDifferentialOf d d (End.h (p.i D.α)) Da) : ∃ v : d.V, v ≠ 0 ∧ Da v = s (D.τ j D.α) • v := by
  obtain ⟨d₀, Dv, hv, hr⟩ := p.kott
  have h0 : LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End Ω d₀.V)) ≠ ⊥ := fun h => by
    have h1 := hr j ⟨⊥, Ideal.isPrime_bot⟩
    rw [h, Module.rankAtStalk_eq_zero_of_subsingleton] at h1
    simp at h1
  obtain ⟨v₀, hv₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨D0, e0, -⟩ := hD Ω _ _ p.X p.X d₀ d (Hom.id p.X)
  obtain ⟨D1, e1, -⟩ := hD Ω _ _ p.X p.X d d₀ (Hom.id p.X)
  have i0 : Lie.IsDifferentialOf d₀ d₀ (Hom.id p.X) LinearMap.id := Adm.isD_id d₀
  have c1 : D1 ∘ₗ D0 = LinearMap.id := (hD Ω _ _ p.X p.X d₀ d₀ (Hom.id p.X)).unique
    (by simpa using isDifferential_comp₅ e1 e0) i0
  have c2 : Da ∘ₗ D0 = D0 ∘ₗ Dv D.α := (hD Ω _ _ p.X p.X d₀ d (End.h (p.i D.α))).unique
    (by simpa using isDifferential_comp₅ hDa e0) (by simpa using isDifferential_comp₅ e0 (hv D.α))
  refine ⟨D0 v₀, fun h => hne ?_, ?_⟩
  · have := LinearMap.congr_fun c1 v₀
    simpa [h] using this.symm
  · have h2 := LinearMap.congr_fun c2 v₀
    have h3 : Dv D.α v₀ = s (D.τ j D.α) • v₀ := by
      have := LinearMap.mem_ker.1 hv₀
      simpa [sub_eq_zero] using this
    simp only [LinearMap.comp_apply] at h2
    rw [h2, h3, map_smul]
end SG.ModuliTestPoints

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem hom_det (rig : Rigid) (bh : HomBaseChange) {p : InfiniteLevelPoint₃ D s} {p' : InfiniteLevelPoint₃ D (σ.comp s)} (hp : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p') {δ : D.G} {m : ℕ}
    {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {g : p'.X.A ⟶ p.X.A} (hb : p.toPObj.IsPolarisedBaseChange₂ σ p'.toPObj g)
    (hg : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1)
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) : Hom.m φ' ≫ g = g ≫ Hom.m φ := by
  obtain ⟨b, hbb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X g p.X p'.X g hb.1 hb.1
  have hw := (hbb φ).1
  have : b φ = φ' := HeckeRelationCalculus.ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    have e : y = δ • (δ⁻¹ • y) := (smul_inv_smul δ y).symm
    rw [e, h2, marking_eta_eq_baseChange hb.1 hg, app_pointBaseChange hb.1 hb.1 φ (b φ) hw, h1, ← marking_eta_eq_baseChange hb.1 hg]
  rw [← this]; exact hw

theorem lie_scalar_baseChange (rig : Rigid) (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) (bh : HomBaseChange) {p : InfiniteLevelPoint₃ D s} {p' : InfiniteLevelPoint₃ D (σ.comp s)}
    (hp : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p') {δ : D.G} {m : ℕ} {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {μ : Ω} {μ' : Ω'}
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) {j : D.I} (l1 : LieScal j p φ μ) (l2 : LieScal j p' φ' μ') :
    μ' = σ μ := by
  obtain ⟨g, hb, hg⟩ := id hp
  have hw := hom_det rig bh hp hb hg h1 h2
  obtain ⟨d, Da, Dφ, a1, a2, a3⟩ := l1
  obtain ⟨d', Da', Dφ', b1, b2, b3⟩ := l2
  obtain ⟨v, hv, hav⟩ := lie_vec hD p j d Da a1
  letI : Algebra Ω Ω' := σ.toAlgebra
  obtain ⟨e, he⟩ := hB Ω Ω' D.g p.X p'.X g hb.1 d d'
  have c1 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he (p.i D.α) (p'.i D.α) (hb.2.1 _)
  have c2 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he φ φ' hw
  rw [← Adm.eq_Dv_of_isD d hD _ _ a1, ← Adm.eq_Dv_of_isD d' hD _ _ b1] at c1
  rw [← Adm.eq_Dv_of_isD d hD _ _ a2, ← Adm.eq_Dv_of_isD d' hD _ _ b2] at c2
  have ts : ∀ (c : Ω) (w : d.V), (1 : Ω') ⊗ₜ[Ω] (c • w) = σ c • ((1 : Ω') ⊗ₜ[Ω] w) := fun c w => by
    have : σ c = c • (1 : Ω') := by rw [Algebra.smul_def, mul_one]; rfl
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, this, TensorProduct.smul_tmul]
  have app : ∀ (E : Module.End Ω d.V) (w : d.V), e.conj (E.baseChange Ω') (e (1 ⊗ₜ w)) = e (1 ⊗ₜ E w) :=
    fun E w => by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have hv' : e (1 ⊗ₜ v) ≠ 0 := fun h => hv (by
    have h1 : (1 : Ω') ⊗ₜ[Ω] v = 0 := e.map_eq_zero_iff.1 h
    have := Module.FaithfullyFlat.tensorProduct_mk_injective (A := Ω) (B := Ω') d.V
    exact this (by simpa using h1))
  have e1 : Da' (e (1 ⊗ₜ v)) = (σ.comp s) (D.τ j D.α) • e (1 ⊗ₜ v) := by
    rw [c1, app, hav, ts, map_smul]; rfl
  have e2 := b3 _ e1
  rw [c2, app, a3 v hav, ts, map_smul] at e2
  exact (smul_left_injective _ hv' e2).symm
end SG.ModuliTestPoints

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange ClRigid LieAlgebraBaseChange ExistsUniqueLieDifferential Rigid)
namespace ModuliTestPoints
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange pointBaseChange_injective epi_g hom_desc isBaseChange_comp_iso lIso_iff_cl_eq)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

def levelWithoutPoints (D : Dat k) : Lev D where
  n := 3
  t := 4
  r := 0
  m := 1
  x := Fin.elim0
  hn := le_rfl
  ht := le_rfl
  hm := one_pos
  hx := fun s => s.elim0


theorem exists_desc (ent : Entry) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint₃ D s} {q₁' q' : InfiniteLevelPoint₃ D (σ.comp s)} {g₁ : q₁'.X.A ⟶ q₁.X.A}
    {g₂ : q'.X.A ⟶ q.X.A} (h₁ : IsBC σ q₁.X q₁'.X g₁) (h₂ : IsBC σ q.X q'.X g₂) (θ' : Hom q₁'.X q'.X) :
    ∃ v : Hom q₁.X q.X, Hom.m θ' ≫ g₂ = g₁ ≫ Hom.m v := by
  obtain ⟨u₁, θ₁, i₁, -⟩ := ent k D Ω s (levelWithoutPoints D) q₁
  obtain ⟨u₂, θ₂, i₂, -⟩ := ent k D Ω s (levelWithoutPoints D) q
  obtain ⟨w, hw⟩ := hom_desc bh (isBaseChange_comp_iso h₁ θ₁ i₁) (isBaseChange_comp_iso h₂ θ₂ i₂) u₁.u.pol u₁.u.pol_isInvertible u₁.u.pol_veryAmple
    u₂.u.pol u₂.u.pol_isInvertible u₂.u.pol_veryAmple θ'
  haveI := i₂
  obtain ⟨ι, hι⟩ := Lvc.exists_inv θ₂
  refine ⟨Hom.comp ι (Hom.comp w θ₁), ?_⟩
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ₂)]
  simpa [Category.assoc] using hw

theorem rel_desc (rc : RelCalc) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint₃ D s}
    {q₁' q' : InfiniteLevelPoint₃ D (σ.comp s)} (h₁ : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ q₁ q₁') (h₂ : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ q q') (h : Rel 1 q₁' q') : Rel 1 q₁ q := by
  obtain ⟨g₁, b₁, e₁⟩ := h₁
  obtain ⟨g₂, b₂, e₂⟩ := h₂
  obtain ⟨θ', ⟨-, hl, hL⟩, hη⟩ := (rc k D Ω' (σ.comp s)).2.2.2.1 q₁' q' h
  obtain ⟨v, hv⟩ := exists_desc ent bh b₁.1 b₂.1 θ'
  haveI := epi_g b₁.1
  refine ⟨1, 1, 1, v, one_pos, one_pos, one_pos, fun b => Hom.ext' ?_, ?_, fun y => ?_⟩
  · have e := congrArg Hom.m (hl b)
    simp only [Hom.comp_m] at e ⊢
    rw [← cancel_epi g₁, ← Category.assoc, ← b₁.2.1, Category.assoc, ← hv, ← Category.assoc, e, Category.assoc,
      b₂.2.1, ← Category.assoc, hv, Category.assoc]
  · have iM := invertible_tensorPower (invertible_pullback (Hom.m v) q.inv) 1
    have iN := invertible_tensorPower q₁.inv 1
    refine ((cr Ω Ω' σ D.g q₁.X q₁'.X g₁ _ _ b₁.1 iM iN).2.2 inferInstance σ.injective).1 ?_
    have c1 := (lIso_iff_cl_eq (invertible_pullback g₁ q₁.inv) q₁'.inv).1 b₁.2.2
    have c2 := (lIso_iff_cl_eq (invertible_pullback g₂ q.inv) q'.inv).1 b₂.2.2
    have c3 := (lIso_iff_cl_eq (invertible_pullback _ q'.inv) q₁'.inv).1 hL
    have hc : cl _ (invertible_pullback g₁ iM) = cl _ (invertible_pullback g₁ iN) := by
      rw [cl_pullback₂ _ iM, cl_pullback₂ _ iN, cl_tensorPower (invertible_pullback _ q.inv), cl_tensorPower q₁.inv, one_smul, one_smul, cl_pullback₂ _ q.inv, picPullback_comp,
        ← hv, ← picPullback_comp, ← cl_pullback₂ g₂ q.inv (invertible_pullback _ q.inv), c2, ← cl_pullback₂ _ q'.inv (invertible_pullback _ q'.inv), c3, ← c1,
        cl_pullback₂ _ q₁.inv]
    rw [sameCl_iff (invertible_pullback g₁ iM) (invertible_pullback g₁ iN)]
    intro T t x y
    rw [hc]
  · apply pointBaseChange_injective b₂.1
    rw [one_smul, one_smul, ← app_pointBaseChange b₁.1 b₂.1 v θ' hv, ← marking_eta_eq_baseChange b₁.1 e₁, ← marking_eta_eq_baseChange b₂.1 e₂]
    have := hη y
    exact this

theorem rel_iff (hOB : ObjectBaseChangeCompatibility) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange)
    (hs : IsUnit (s D.dis)) {p q : InfiniteLevelPoint₃ D s} {p' q' : InfiniteLevelPoint₃ D (σ.comp s)} (δ : D.G) (hp : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p')
    (hq : InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ q q') : Rel δ p q ↔ Rel δ p' q' := by
  refine ⟨rel_fwd bh hp hq, fun h => ?_⟩
  obtain ⟨q₁, h₁⟩ := act k D Ω s p δ hs
  obtain ⟨q₁', b₁⟩ := exists_infiniteLevelPoint_baseChange₃ (σ := σ) hOB hs q₁
  have h₂ : Rel δ p' q₁' := rel_fwd bh hp b₁ h₁
  have R := rc k D Ω' (σ.comp s)
  have h₃ : Rel 1 q₁' q' := by
    have := R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ h₂) h
    rwa [inv_mul_cancel] at this
  have := (rc k D Ω s).2.1 _ _ _ _ _ h₁ (rel_desc rc ent cr bh b₁ hq h₃)
  rwa [mul_one] at this
end ModuliTestPoints

theorem towerPointCalculus_of_rigidity (hOB : ObjectBaseChangeCompatibility) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) (rig : Rigid)
    (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) : TowerPointCalculus := by
  intro k _ _ D Ω Ω' _ _ _ _ _ _ s s' σ hσ hs
  subst hσ
  refine ⟨fun p => ModuliTestPoints.exists_infiniteLevelPoint_baseChange₃ hOB hs p, fun p q p' q' δ hp hq => ModuliTestPoints.rel_iff hOB rc act ent cr bh hs δ hp hq,
    fun p p' p'' h h' => ModuliTestPoints.rel_fwd bh h h' ((rc k D Ω s).1 p), ?_, ?_⟩
  · rintro i p p' u u' g hp hu h
    exact ModuliTestPoints.level_image_baseChange bh hp hu h
  · rintro p p' δ m φ φ' μ μ' hp h1 h2 j l1 l2
    exact ModuliTestPoints.lie_scalar_baseChange rig hD hB bh hp h1 h2 l1 l2
end SG

end
end
end MiddleDegreeVanishing
end
end
