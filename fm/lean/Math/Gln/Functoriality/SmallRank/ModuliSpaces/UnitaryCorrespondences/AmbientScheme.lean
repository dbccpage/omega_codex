import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open MiddleDegreeVanishing.SG
def AmbientSchemeExists : Prop := ∀ (c : Cx) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω)
  [EtaleCohomologyTheory.Trait 𝒪 Ω] (r : c.O₀ →+* 𝒪) [IsLocalHom r], Function.Injective r →
  (∀ x : Ω, IsAlgebraic (𝒪.subtype.comp r).range x) → Algebra.IsAlgebraic ℚ Ω → HasValuesInNumberField r →
  ∃ (A : SmoothAmbientOverTrait 𝒪 Ω c.D.g) (a : A.X ⟶ c.S.X), IsPullback a A.f c.S.f (spm r)
namespace AmbientCorrespondenceLifts
theorem qcS (c : Cx) : QuasiCompact c.S.f := by
  have := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj _ c.S.qp
  have := c.S.cl
  unfold MiddleDegreeVanishing.SG.Sh.f
  infer_instance
theorem sepOf {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R) [IsSeparated f] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩
end AmbientCorrespondenceLifts
theorem AmbientCorrespondenceLifts.ambientSchemeExists_holds : AmbientSchemeExists := by
  intro c Ω _ _ _ 𝒪 _ r _ _ _ _ _
  have P := IsPullback.of_hasPullback c.fb (spm r)
  have Q := IsPullback.of_hasPullback c.j (pullback.fst c.fb (spm r))
  have PQ : IsPullback (pullback.fst c.j (pullback.fst c.fb (spm r)))
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) c.S.f (spm r) := by
    have := Q.paste_vert P
    rwa [c.jf] at this
  have := AmbientCorrespondenceLifts.qcS c
  have hpr : IsProper (pullback.snd c.fb (spm r)) := (c.proj.bc r P).isProper
  have hqc : QuasiCompact (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) :=
    MorphismProperty.of_isPullback PQ ‹_›
  have hsm : SmoothOfRelativeDimension c.D.g
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.g)
    exact MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.D.g f) PQ c.sm
  have hcp : CompactSpace ↥(pullback c.j (pullback.fst c.fb (spm r))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r))
  have hsp := AmbientCorrespondenceLifts.sepOf (pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r))
  let f := pullback.snd c.j (pullback.fst c.fb (spm r)) ≫ pullback.snd c.fb (spm r)
  exact ⟨{ X := _, f := f, qs := ⟨hcp, hsp⟩, Xb := _, fb := pullback.snd c.fb (spm r), proj := c.proj.bc r P,
           j := pullback.snd c.j (pullback.fst c.fb (spm r)), jf := rfl,
           Xe := pullback f (spm (algebraMap 𝒪 Ω)), g := pullback.fst _ _, fe := pullback.snd _ _,
           sqe := IsPullback.of_hasPullback _ _,
           Xs := pullback f (spm (residue 𝒪)), i := pullback.fst _ _, fs := pullback.snd _ _,
           sqs := IsPullback.of_hasPullback _ _ }, pullback.fst _ _, PQ⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open MiddleDegreeVanishing.SG
namespace AmbientCorrespondenceLifts
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
  IsPullback.lift_fst IsPullback.lift_snd IsPullback.lift_fst_assoc IsPullback.lift_snd_assoc
section
variable {A S B' B C T : SmallScheme₄} {a : A ⟶ S} {fA : A ⟶ B'} {fS : S ⟶ B} {b : B' ⟶ B}
  {c₁ c₂ : C ⟶ S} {bT : T ⟶ C} {t₁ t₂ : T ⟶ A}
theorem isPullback_other_leg₂ (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) : IsPullback bT t₁ c₁ a := by
  have h := hb.paste_vert sq
  rw [← ov, ← ovT] at h
  exact h.of_bot h1.symm sq
theorem fin_lift (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) (hf : IsFinite (pullback.lift c₁ c₂ ov)) :
    IsFinite (pullback.lift t₁ t₂ ovT) := by
  let μ : pullback fA fA ⟶ pullback fS fS := pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _ ≫ a)
    (by simp only [Category.assoc, sq.w, pullback.condition_assoc])
  have hc : bT ≫ pullback.lift c₁ c₂ ov = pullback.lift t₁ t₂ ovT ≫ μ := by
    apply pullback.hom_ext <;> simp [μ, h1, hb.w]
  have P : IsPullback bT (pullback.lift t₁ t₂ ovT) (pullback.lift c₁ c₂ ov) μ := by
    refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hb.lift s.fst (s.snd ≫ pullback.snd _ _) ?_) (fun s => hb.lift_fst _ _ _) ?_ ?_⟩⟩
    · have := congr($(s.condition) ≫ pullback.snd _ _)
      simpa [μ] using this
    · intro s
      have e₁ := congr($(s.condition) ≫ pullback.fst _ _)
      simp only [Category.assoc, pullback.lift_fst, μ] at e₁
      apply pullback.hom_ext
      · apply sq.hom_ext
        · simp [h1, e₁]
        · simp [ovT, pullback.condition]
      · simp
    · intro s m h₁ h₂
      apply hb.hom_ext
      · simpa using h₁
      · simp [← h₂]
  exact MorphismProperty.of_isPullback P hf
end
variable (c : Cy)
theorem specMap_algebraMap_comp_generic₂ : spm (algebraMap c.𝒪 c.Ω) ≫ spm c.r = spm c.sΩ := by
  rw [← Spec.map_comp]; rfl
theorem eq_gen {y₁ y₂ : Sp c.𝒪 ⟶ c.S.X} (h₁ : y₁ ≫ c.S.f = y₂ ≫ c.S.f)
    (h : spm c.𝒪.subtype ≫ y₁ = spm c.𝒪.subtype ≫ y₂) : y₁ = y₂ := by
  have := c.proj.isProper
  have hu := (_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 c.fb (spm c.𝒪.subtype ≫ y₁ ≫ c.j) (y₁ ≫ c.S.f)
    (by simp [c.jf])).unique (y₁ := y₁ ≫ c.j) (y₂ := y₂ ≫ c.j)
    ⟨by simp [c.jf], by simp⟩ ⟨by simp [c.jf, h₁], by simp [reassoc_of% h]⟩
  exact (cancel_mono c.j).1 hu
theorem alg_sΩ : letI := c.sΩ.toAlgebra; Algebra.IsAlgebraic c.O₀ c.Ω := by
  let _ := c.sΩ.toAlgebra
  refine ⟨fun x => (c.alg x).of_ringHom_of_comp_eq c.sΩ.rangeRestrict (RingHom.id _)
    c.sΩ.rangeRestrict_surjective Function.injective_id ?_⟩
  rfl
variable {c} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j)
theorem lift_closed (hp : IsProper J.c₂) (z : Sp c.κ ⟶ J.C) (hz : z ≫ J.c₂ ≫ c.S.f = spm c.sκ) :
    ∃ y : Sp c.𝒪 ⟶ J.C, y ≫ J.c₂ ≫ c.S.f = spm c.r ∧ spm (residue c.𝒪) ≫ y = z := by
  let _ := c.sΩ.toAlgebra
  have := J.flat
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have hinj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have := alg_sΩ c
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 J.C _ (J.c₂ ≫ c.S.f) _ _
    (IsPullback.of_hasPullback _ (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1 (z (closedPoint _))
  exact _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl J.C (J.c₂ ≫ c.S.f) z hz hg
theorem exists_isBaseChangeHeckeCorr (hp : IsProper J.c₁ ∧ IsProper J.c₂) (het : ∀ (Ce : SmallScheme₄) (gC : Ce ⟶ J.C) (d : Ce ⟶ c.A.Xe),
    IsPullback gC d J.c₂ (c.A.g ≫ c.a) → IsFinite d ∧ Etale d) : ∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T := by
  have hb := IsPullback.of_hasPullback J.c₂ c.a
  obtain ⟨h₁, h₂⟩ := hp
  have hw : (pullback.fst J.c₂ c.a ≫ J.c₁) ≫ c.S.f = (pullback.snd J.c₂ c.a ≫ c.A.f) ≫ spm c.r := by
    simp only [Category.assoc, J.ov, ← c.sq.w]
    rw [← Category.assoc, hb.w, Category.assoc]
  have e₁ := c.sq.lift_fst _ _ hw
  have ov := c.sq.lift_snd _ _ hw
  have L := isPullback_other_leg₂ c.sq J.ov ov hb e₁
  have Q := IsPullback.of_hasPullback (pullback.snd J.c₂ c.a) c.A.g
  obtain ⟨f, e⟩ := het _ _ _ (Q.paste_horiz hb)
  have hd : (pullback.fst (pullback.snd J.c₂ c.a) c.A.g ≫ c.sq.lift _ _ hw) ≫ c.A.f =
      (pullback.snd (pullback.snd J.c₂ c.a) c.A.g ≫ c.A.fe) ≫ spm (algebraMap c.𝒪 c.Ω) := by
    rw [Category.assoc, ov, ← Category.assoc, Q.w, Category.assoc, Category.assoc, c.A.sqe.w]
  exact ⟨{ C := _, c₁ := c.sq.lift _ _ hw, c₂ := pullback.snd J.c₂ c.a, ov := ov,
           fin := fin_lift c.sq J.ov ov hb e₁ J.fin, pr₁ := MorphismProperty.of_isPullback L h₁,
           pr₂ := MorphismProperty.of_isPullback hb h₂, Ce := _, gC := pullback.fst _ c.A.g,
           d₁ := c.A.sqe.lift _ _ hd, d₂ := pullback.snd _ c.A.g, sq₂ := Q, w₁ := c.A.sqe.lift_fst _ _ hd,
           fin₂ := f, et₂ := e }, _, hb, e₁⟩
theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]
theorem rel_iff {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (x' x : c.A.Pts) : T.Rel x' x ↔
    ∃ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = x'.1 ≫ c.ia ∧ z ≫ J.c₂ = x.1 ≫ c.ia := by
  obtain ⟨b, hb, e₁⟩ := hT
  constructor
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z ≫ b, by rw [Category.assoc, ← e₁, reassoc_of% h₁], by rw [Category.assoc, hb.w, reassoc_of% h₂]⟩
  · rintro ⟨z, h₁, h₂⟩
    have hl : z ≫ J.c₂ = (x.1 ≫ c.A.i) ≫ c.a := by simpa using h₂
    refine ⟨hb.lift z _ hl, ?_, hb.lift_snd _ _ hl⟩
    apply c.sq.hom_ext
    · rw [Category.assoc, e₁, hb.lift_fst_assoc, h₁]; simp
    · rw [Category.assoc, T.ov, hb.lift_snd_assoc]; simp [pts_f]
theorem lifts_eq (hp : IsProper J.c₂) {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (y : c.A.Lifts) :
    ∃ e : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} ≃
        {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a},
      ∀ z (y' : c.A.Lifts), z.1 ≫ T.c₁ = y'.1 ↔ (e z).1 ≫ J.c₁ = spm c.𝒪.subtype ≫ y'.1 ≫ c.a := by
  obtain ⟨b, hb, e₁⟩ := hT
  have hz : ∀ z : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1}, (z.1 ≫ b) ≫ J.c₂ = y.1 ≫ c.a := fun z => by
    rw [Category.assoc, hb.w, reassoc_of% z.2]
  let F : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} →
      {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a} :=
    fun z => ⟨spm c.𝒪.subtype ≫ z.1 ≫ b, by rw [Category.assoc, hz z]⟩
  have inj : Function.Injective F := fun z z' h => Subtype.ext (hb.hom_ext
    ((_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ (F z).1 (y.1 ≫ c.a) (F z).2).unique ⟨hz z, rfl⟩
      ⟨hz z', (congrArg Subtype.val h).symm⟩) (z.2.trans z'.2.symm))
  have surj : Function.Surjective F := fun u => by
    obtain ⟨y₀, ⟨h₁, h₂⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ u.1 (y.1 ≫ c.a) u.2
    exact ⟨⟨hb.lift y₀ y.1 h₁, hb.lift_snd _ _ h₁⟩, Subtype.ext (by simp [F, h₂])⟩
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun z y' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _
    rw [← h]; simp [e₁]
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _ at h
    have hf : z.1 ≫ T.c₁ ≫ c.A.f = y'.1 ≫ c.A.f := by
      rw [T.ov, reassoc_of% z.2, y.2, y'.2]
    refine c.sq.hom_ext (eq_gen c ?_ ?_) (by simpa using hf)
    · simp only [Category.assoc, c.sq.w]; rw [reassoc_of% hf]
    · simpa [e₁] using h
end AmbientCorrespondenceLifts
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
theorem ambEx : AmbientSchemeExists := AmbientCorrespondenceLifts.ambientSchemeExists_holds
theorem heckeCorrIntegralPoints_of_proper_of_finiteEtale₂ (hP : HeckeCorrLegsProper) (hE : HeckeCorrLegsFiniteEtale) : HeckeCorrIntegralPoints := by
  intro c w j J E _ _ v lw h1 h4
  obtain ⟨p₁, p₂⟩ := hP c.toCx w j J
  refine ⟨AmbientCorrespondenceLifts.exists_isBaseChangeHeckeCorr J ⟨p₁, p₂⟩ fun Ce gC d h => ?_, fun T hT => ⟨AmbientCorrespondenceLifts.rel_iff J hT, AmbientCorrespondenceLifts.lifts_eq J p₂ hT⟩,
    AmbientCorrespondenceLifts.lift_closed J p₂, fun z y _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have pb := c.A.sqe.paste_horiz c.sq
    rw [AmbientCorrespondenceLifts.specMap_algebraMap_comp_generic₂] at pb
    exact hE c.toCx w j J E v lw c.Ω c.sΩ c.A.Xe Ce (c.A.g ≫ c.a) c.A.fe gC d h1 h4
      (Subtype.val_injective.comp c.rinj) pb (Or.inl h)
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₁ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
