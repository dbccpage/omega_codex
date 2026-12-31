import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
section
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.UnitaryShimuraModels.FrobeniusSymmetricTensors _root_.UnitaryShimuraModels.UnitaryAlgebraSetting
namespace FinitePresentationTower

theorem fp_tower {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] (s : Finset A) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (f : C →ₐ[R] A), Module.FinitePresentation R C ∧
      Algebra.FinitePresentation R C ∧ ∀ a ∈ s, a ∈ f.range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, Algebra.ofId R A, inferInstance, inferInstance, by simp⟩
  | insert a s _ ih =>
    obtain ⟨C, _, _, f, h1, h2, h3⟩ := ih
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    have hq : (p.map (algebraMap R C)).Monic := hp.map _
    have hz : (p.map (algebraMap R C)).eval₂ (f : C →+* A) a = 0 := by
      rw [Polynomial.eval₂_map]
      have : (f : C →+* A).comp (algebraMap R C) = algebraMap R A := f.comp_algebraMap
      rwa [this]
    let q := p.map (algebraMap R C)
    let u : AdjoinRoot q →ₐ[R] A := AdjoinRoot.liftAlgHom q f a hz
    have b := AdjoinRoot.powerBasis' hq
    haveI : Module.Finite C (AdjoinRoot q) := b.finite
    haveI : Module.Free C (AdjoinRoot q) := Module.Free.of_basis b.basis
    haveI : Module.FinitePresentation C (AdjoinRoot q) := Module.finitePresentation_of_projective _ _
    haveI : Algebra.FinitePresentation C (AdjoinRoot q) :=
      Algebra.FinitePresentation.quotient ⟨{q}, by simp⟩
    refine ⟨AdjoinRoot q, inferInstance, inferInstance, u, Module.FinitePresentation.trans R _ C,
      Algebra.FinitePresentation.trans R C _, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨AdjoinRoot.root q, by simp [u]⟩
    · obtain ⟨y, rfl⟩ := h3 x hx
      exact ⟨AdjoinRoot.of q y, by simp [u]⟩

theorem fp_of_finite (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Algebra.FinitePresentation R A] : Module.FinitePresentation R A := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  obtain ⟨C, _, _, f, h1, h2, h3⟩ := fp_tower (R := R) s
  have hsurj : Function.Surjective f := by
    have : (⊤ : Subalgebra R A) ≤ f.range := by
      rw [← hs]; exact Algebra.adjoin_le fun x hx => h3 x hx
    exact fun x => this (Algebra.mem_top (x := x))
  have hk := Algebra.FinitePresentation.ker_fG_of_surjective f hsurj
  refine Module.finitePresentation_of_surjective f.toLinearMap hsurj ?_
  haveI : Module.Finite C (RingHom.ker f.toRingHom) := .of_fg hk
  haveI : Module.Finite R (RingHom.ker f.toRingHom) := Module.Finite.trans C _
  have : LinearMap.ker f.toLinearMap = (RingHom.ker f.toRingHom).restrictScalars R := by ext; rfl
  rw [this, ← Module.Finite.iff_fg]
  assumption

theorem lfp_cancel {R : Type} [CommRing R] {X Y : SmallScheme₄} (pX : X ⟶ Sp R) (pY : Y ⟶ Sp R) (h : X ⟶ Y)
    (e : h ≫ pY = pX) [LocallyOfFinitePresentation pX] [LocallyOfFinitePresentation pY] :
    LocallyOfFinitePresentation h := by
  subst e
  refine ⟨fun {U} hU {V} hV hle => ?_⟩
  have h1 := pY.finitePresentation_appLE (isAffineOpen_top _) hU (U := ⊤) (V := U) le_top
  have h2 := (h ≫ pY).finitePresentation_appLE (isAffineOpen_top _) hV (U := ⊤) (V := V) le_top
  rw [← Scheme.Hom.appLE_comp_appLE h pY ⊤ U V le_top hle] at h2
  exact RingHom.FinitePresentation.of_comp_finiteType _ h2 (RingHom.FiniteType.of_finitePresentation h1)

theorem surjective_and_flat_of_isFinite_for_isogeny {R : Type} [CommRing R] {g : ℕ} (X Y : AbS R g) (φ : Hom X Y) (hfin : IsFinite (Hom.m φ)) :
    Surjective (Hom.m φ) ∧ Flat (Hom.m φ) := by
  have hSurj : Surjective (Hom.m φ) := ⟨fun y => by
    obtain ⟨φ0, X', Y', gX, gY, φ', hι, hX, hY, hc, hpb⟩ := isogeny_fibre_baseChange_key X Y φ (Y.f y)
    obtain ⟨y', hy'⟩ := exists_point_of_isPullback hY.pb y (IsLocalRing.closedPoint ((Sp R).residueField (Y.f y)))
      (by rw [hι]; exact (Scheme.fromSpecResidueField_apply (Y.f y) _).symm)
    have : IsFinite (Hom.m φ') := MorphismProperty.of_isPullback hpb hfin
    obtain ⟨x', hx'⟩ := (surjective_and_flat_of_isFinite_hom_field_for_isogeny X' Y' φ').1.surj y'
    refine ⟨gX x', ?_⟩
    show (gX ≫ Hom.m φ) x' = y
    rw [← hc]; show gY (Hom.m φ' x') = y
    rw [hx', hy']⟩
  have := X.bundle.smooth
  have := Y.bundle.smooth
  refine ⟨hSurj, flat_of_locallyOfFinitePresentation_of_forall_flat_pullback_snd_fibre X.f Y.f (Hom.m φ)
    (Hom.over φ) fun s => ?_⟩
  obtain ⟨φ0, X', Y', gX, gY, φ', hι, hX, hY, hc, hpb⟩ := isogeny_fibre_baseChange_key X Y φ s
  have : IsFinite (Hom.m φ') := MorphismProperty.of_isPullback hpb hfin
  have hfl' := (surjective_and_flat_of_isFinite_hom_field_for_isogeny X' Y' φ').2
  have hF : IsPullback (Y.f.fiberι s) (Y.f.fiberToSpecResidueField s) Y.f ((Sp R).fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have hY' : IsPullback gY Y'.f Y.f ((Sp R).fromSpecResidueField s) := by
    have h := hY.pb; rwa [hι] at h
  let e := hF.isoIsPullback _ _ hY'
  have he : e.hom ≫ gY = Y.f.fiberι s := hF.isoIsPullback_hom_fst _ _ hY'
  let top := hpb.lift (pullback.fst (Hom.m φ) (Y.f.fiberι s)) (pullback.snd _ _ ≫ e.hom)
    (by rw [Category.assoc, he, pullback.condition])
  have big : IsPullback (top ≫ gX) (pullback.snd (Hom.m φ) (Y.f.fiberι s)) (Hom.m φ) (e.hom ≫ gY) := by
    rw [hpb.lift_fst, he]; exact IsPullback.of_hasPullback _ _
  have sq := IsPullback.of_right big (hpb.lift_snd _ _ _) hpb
  exact MorphismProperty.of_isPullback sq hfl'

end FinitePresentationTower
end MiddleDegreeVanishing.SG
end
end
section
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.UnitaryShimuraModels.FrobeniusSymmetricTensors _root_.UnitaryShimuraModels.UnitaryAlgebraSetting
namespace FrobeniusIsogenyKernel
open FinitePresentationTower

theorem ker_rep {R : Type} [CommRing R] {g g' : ℕ} (X : AbS R g)
    (Y : AbS R g') (φ : Hom X Y) [IsFinite (Hom.m φ)] [Flat (Hom.m φ)] (z : Sp R ⟶ Y.A) (hzY : z ≫ Y.f = 𝟙 _)
    (hzero : ∀ (T : Type) [CommRing T] [Algebra R T], (0 : Y.P T).1 = spm (algebraMap R T) ≫ z) :
    ∃ (𝒦 : Type) (_ : CommRing 𝒦) (_ : Algebra R 𝒦) (k₀ : X.P 𝒦), Module.Finite R 𝒦 ∧ Module.Projective R 𝒦 ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
        Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[R] T, P.map X h k₀ = x) ∧
      ∀ (T : Type) [CommRing T] (h h' : 𝒦 →+* T), spm h ≫ k₀.1 = spm h' ≫ k₀.1 →
        h.comp (algebraMap R 𝒦) = h'.comp (algebraMap R 𝒦) → h = h' := by
  haveI : IsFinite (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : Flat (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : IsAffine (pullback (Hom.m φ) z) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) z)
  let φ₀ : CommRingCat.of R ⟶ Γ(pullback (Hom.m φ) z, ⊤) := Spec.preimage ((pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z)
  have hφ₀ : Spec.map φ₀ = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := Spec.map_preimage _
  letI : Algebra R Γ(pullback (Hom.m φ) z, ⊤) := φ₀.hom.toAlgebra
  have hspm : spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := hφ₀
  have hfin : Module.Finite R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : IsFinite (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact (IsFinite.SpecMap_iff φ₀).1 this
  have hflat : Module.Flat R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : Flat (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact Flat.SpecMap_iff.1 this
  haveI := hfin
  haveI := hflat
  have := X.bundle.smooth
  have := Y.bundle.smooth
  haveI : LocallyOfFinitePresentation (Hom.m φ) := lfp_cancel X.f Y.f _ (Hom.over φ)
  haveI : LocallyOfFinitePresentation (Spec.map φ₀) := by rw [hφ₀]; infer_instance
  haveI : Algebra.FinitePresentation R Γ(pullback (Hom.m φ) z, ⊤) :=
    RingHom.finitePresentation_algebraMap.1 ((LocallyOfFinitePresentation.SpecMap_iff φ₀).1 this)
  haveI : Module.FinitePresentation R Γ(pullback (Hom.m φ) z, ⊤) := fp_of_finite R _
  have hfree : Module.Projective R Γ(pullback (Hom.m φ) z, ⊤) := Module.Flat.projective_of_finitePresentation
  have hfstX : pullback.fst (Hom.m φ) z ≫ X.f = pullback.snd (Hom.m φ) z := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, hzY, Category.comp_id]
  let k₀ : X.P Γ(pullback (Hom.m φ) z, ⊤) := ⟨(pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _, by rw [Category.assoc, hfstX, hspm]⟩
  have hker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      Hom.app φ _ x = 0 ↔ x.1 ≫ Hom.m φ = spm (algebraMap R T) ≫ z := by
    intro T _ _ x
    rw [← hzero]
    exact ⟨fun h => by rw [← h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨Γ(pullback (Hom.m φ) z, ⊤), inferInstance, inferInstance, k₀, hfin, hfree, fun T _ _ x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · have w := (hker T x).1 hx
    have hr : Spec.map (Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)) =
        pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom := Spec.map_preimage _
    set r := Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)
    have hcomm : r.hom.comp (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = algebraMap R T := by
      have e1 : Spec.map r ≫ Spec.map φ₀ = spm (algebraMap R T) := by
        rw [hr, hφ₀, Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.lift_snd _ _ _
      rw [← Spec.map_comp] at e1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    refine ⟨{ r.hom with commutes' := fun a => RingHom.congr_fun hcomm a }, ?_⟩
    apply Subtype.ext
    show Spec.map (CommRingCat.ofHom r.hom) ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _ = x.1
    rw [CommRingCat.ofHom_hom, hr, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  · rintro ⟨h, rfl⟩
    rw [hker]
    show (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _) ≫ Hom.m φ = _
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc (pullback (Hom.m φ) z).isoSpec.inv, ← hspm, ← Category.assoc, specMap_algHom_comp_algebraMap₂]
  · intro T _ h h' e hc
    have hsn : ∀ u : Γ(pullback (Hom.m φ) z, ⊤) →+* T, u.comp (algebraMap R _) = h'.comp (algebraMap R _) →
        (spm u ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.snd (Hom.m φ) z = spm (h'.comp (algebraMap R _)) := by
      intro u hu
      rw [Category.assoc, ← hspm, ← hu, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have e1 : (spm h ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ =
        (spm h' ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ := by
      simp only [Category.assoc]
      exact e
    have e2 : spm h ≫ (pullback (Hom.m φ) z).isoSpec.inv = spm h' ≫ (pullback (Hom.m φ) z).isoSpec.inv :=
      pullback.hom_ext e1 (by rw [hsn h hc, hsn h' rfl])
    have e3 := Spec.map_injective ((cancel_mono _).1 e2)
    exact congrArg CommRingCat.Hom.hom e3

theorem exists_verschiebung_comp_frobenius (T : Type) [CommRing T] (p f g : ℕ) (σ : T →+* T) (X X' : AbS T g)
    (gA : X'.A ⟶ X.A) (hp : p.Prime) (hpT : (p : T) = 0) (hσ : ∀ y, σ y = y ^ p ^ f) (hBC : IsBC σ X X' gA)
    (F : Hom X X') (h1 : Hom.m F ≫ gA = X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT))
    (hF : IsFrob gA (p ^ f) F) : ∃ V : Hom X' X, Hom.comp V F = p ^ f • Hom.id X := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI hfin : IsFinite (Hom.m F) := isFinite_frob F h1
  obtain ⟨hs, hfl⟩ := surjective_and_flat_of_isFinite_for_isogeny X X' F hfin
  haveI := hfl
  obtain ⟨𝒦, _, _, k₀, hf1, hf2, hk, hu⟩ := ker_rep X X' F (X'.L.one (𝟙 (Sp T))).1 (X'.L.one (𝟙 (Sp T))).2
    (fun S _ _ => (congrArg Subtype.val (X'.L.one_natural (𝟙 _) (spm (algebraMap T S)) (spm (algebraMap T S))
      (Category.comp_id _))).symm)
  haveI := hf1
  haveI := hf2
  have hp𝒦 : (p : 𝒦) = 0 := by rw [← map_natCast (algebraMap T 𝒦), hpT, map_zero]
  obtain ⟨ε, hε⟩ := (hk T 0).1 (map_zero _)
  have hker : Hom.app F _ k₀ = 0 := (hk 𝒦 k₀).2 ⟨AlgHom.id T 𝒦, pmap_id X k₀⟩
  let φ : 𝒦 →+* 𝒦 := powCharRingHom 𝒦 p f hp hp𝒦
  have hφ : φ = (algebraMap T 𝒦).comp (σ.comp ε.toRingHom) := by
    refine hu 𝒦 φ _ ?_ ?_
    · have e1 := hF 𝒦 φ k₀ (fun y => rfl)
      rw [hker, zero_comp_baseChange₃ hBC] at e1
      rw [← e1, zero_val X (spm (algebraMap T T)) (spm (algebraMap T 𝒦) ≫ spm σ) (spm (algebraMap T 𝒦) ≫ spm σ)
        (by rw [show algebraMap T T = RingHom.id T from rfl, specMap_id₁₀, Category.comp_id])]
      have e2 : spm ε.toRingHom ≫ k₀.1 = (0 : X.P T).1 := congrArg Subtype.val hε
      rw [← e2, specMap_comp₂₈, specMap_comp₂₈]
      simp only [Category.assoc]
    · ext t
      show (algebraMap T 𝒦 t) ^ p ^ f = algebraMap T 𝒦 (σ (ε (algebraMap T 𝒦 t)))
      rw [AlgHom.commutes, show algebraMap T T t = t from rfl, hσ, map_pow]
  have hD : ∀ d : 𝒦, d ^ (p ^ f) ∈ (⊥ : Subalgebra T 𝒦) := fun d => by
    have : d ^ (p ^ f) = algebraMap T 𝒦 (σ (ε d)) := RingHom.congr_fun hφ d
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  have hkill : (p ^ f) • k₀ = 0 := kill F hp𝒦 k₀ hk (fun S _ _ h h' e => AlgHom.coe_ringHom_injective
    (hu S h.toRingHom h'.toRingHom (congrArg Subtype.val e) (RingHom.ext fun t => by
      show h (algebraMap T 𝒦 t) = h' (algebraMap T 𝒦 t)
      rw [AlgHom.commutes, AlgHom.commutes]))) ε hε hD
  obtain ⟨V, hV, -⟩ := factor_holds T g g g X X' X F (p ^ f • Hom.id X) ⟨hfin, hfl, hs⟩ (fun S _ _ x hx => by
    obtain ⟨h, rfl⟩ := (hk S x).1 hx
    rw [Hom.app_nsmul_id, ← map_nsmul, hkill, map_zero])
  exact ⟨V, hV⟩


theorem frob_unique {T : Type} [CommRing T] {p f g : ℕ} {X X' : AbS T g} {gA : X'.A ⟶ X.A} {σ : T →+* T}
    (hp : p.Prime) (hpT : (p : T) = 0) (hBC : IsBC σ X X' gA) {F F₀ : Hom X X'} (hF : IsFrob gA (p ^ f) F)
    (hF₀ : IsFrob gA (p ^ f) F₀) : F = F₀ := by
  apply Subtype.ext
  apply UnitaryAlgebraSetting.pt_eq_of_affine X'
  intro S _ _ u hu
  have hpS : (p : S) = 0 := by rw [← map_natCast (algebraMap T S), hpT, map_zero]
  apply Subtype.ext
  apply hBC.pb.hom_ext
  · exact (hF S (powCharRingHom S p f hp hpS) ⟨u, hu⟩ (fun y => rfl)).trans
      (hF₀ S (powCharRingHom S p f hp hpS) ⟨u, hu⟩ (fun y => rfl)).symm
  · rw [(Pt.res X' u hu F.1).2, (Pt.res X' u hu F₀.1).2]

theorem frob_gen {T : Type} [CommRing T] {p g : ℕ} {σ : T →+* T} {X X' : AbS T g} {gA : X'.A ⟶ X.A}
    (hp : p.Prime) (hpT : (p : T) = 0) (hσ : ∀ y, σ y = y ^ p) (hBC : IsBC σ X X' gA) :
    ∃ (F : Hom X X') (V : Hom X' X), IsFrob gA p F ∧ Hom.comp V F = p • Hom.id X := by
  have hσ1 : ∀ y, σ y = y ^ p ^ 1 := fun y => by rw [pow_one]; exact hσ y
  obtain ⟨F, h1, hF, -⟩ := frob_ex T p 1 g σ X X' gA hp hpT hσ1 hBC
  obtain ⟨V, hV⟩ := exists_verschiebung_comp_frobenius T p 1 g σ X X' gA hp hpT hσ1 hBC F h1 hF
  rw [pow_one] at hF hV
  exact ⟨F, V, hF, hV⟩

theorem frob_isog {T : Type} [CommRing T] {p g : ℕ} {σ : T →+* T} {X X' : AbS T g} {gA : X'.A ⟶ X.A}
    (hp : p.Prime) (hpT : (p : T) = 0) (hσ : ∀ y, σ y = y ^ p) (hBC : IsBC σ X X' gA) {F : Hom X X'}
    (hF : IsFrob gA p F) : IsIsog F := by
  have hσ1 : ∀ y, σ y = y ^ p ^ 1 := fun y => by rw [pow_one]; exact hσ y
  obtain ⟨F₀, h1, hF₀, -⟩ := frob_ex T p 1 g σ X X' gA hp hpT hσ1 hBC
  have e : F = F₀ := frob_unique (f := 1) hp hpT hBC (by rwa [pow_one]) hF₀
  subst e
  haveI : Fact p.Prime := ⟨hp⟩
  have hfin : IsFinite (Hom.m F) := isFinite_frob F h1
  obtain ⟨hs, hfl⟩ := surjective_and_flat_of_isFinite_for_isogeny X X' F hfin
  exact ⟨hfin, hfl, hs⟩
end FrobeniusIsogenyKernel
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseMatrixExistence
open FrobeniusIsogenyKernel
variable {T : Type} [CommRing T] {g : ℕ}

theorem lie_nsmul {X : AbS T g} (d : X.Lie) (n : ℕ) :
    Lie.IsDifferentialOf d d (n • Hom.id X) (n • (LinearMap.id : d.V →ₗ[T] d.V)) := by
  intro A _ _ I h a v
  rw [Hom.app_nsmul_id, ← map_nsmul, ← TensorProduct.tmul_smul]
  rfl

theorem nat_unit {ℓ m : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (hm : ¬ ℓ ∣ m) : IsUnit (m : T) := by
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have e := congrArg (Int.cast : ℤ → T) h
  push_cast at e
  rw [hT, mul_zero, zero_add] at e
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact e)

theorem mat_comp {W Z : Type} [AddCommGroup W] [Module T W] [AddCommGroup Z] [Module T Z] {n : ℕ}
    (B : W →ₗ[T] Z) {w x : Fin n → W} {y : Fin n → Z} {N P : Matrix (Fin n) (Fin n) T}
    (hN : ∀ j, w j = ∑ l, N l j • x l) (hP : ∀ j, B (x j) = ∑ l, P l j • y l) :
    ∀ j, B (w j) = ∑ l, (P * N) l j • y l := fun j => by
  rw [hN, map_sum]
  simp only [map_smul, hP, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem mat_col {W : Type} [AddCommGroup W] [Module T W] {n : ℕ} {y : Fin n → W} (h : LinearIndependent T y)
    {A B : Matrix (Fin n) (Fin n) T} (e : ∀ j, ∑ l, A l j • y l = ∑ l, B l j • y l) : A = B :=
  Matrix.transpose_injective (Om.mat_eq h e)

theorem det_unit {X Y : AbS T g} {e : X.Lie} {e' : Y.Lie} {b : Module.Basis (Fin g) T e.V}
    {b' : Module.Basis (Fin g) T e'.V} {N : Matrix (Fin g) (Fin g) T} {φ : Hom X Y} {ψ : Hom Y X} {m : ℕ}
    {Dφ : e.V →ₗ[T] e'.V} (hm : IsUnit (m : T)) (h : Hom.comp ψ φ = m • Hom.id X) (hD : Lie.IsDifferentialOf e e' φ Dφ)
    (hN : ∀ j, Dφ (b j) = ∑ l, N l j • b' l) : IsUnit N.det := by
  obtain ⟨Dψ, hDψ, -⟩ := lieD_holds T g g Y X e' e ψ
  have hc : Dψ ∘ₗ Dφ = m • LinearMap.id := (lieD_holds T g g X X e e (Hom.comp ψ φ)).unique
    (Om.isDifferential_comp₄ hD hDψ) (by rw [h]; exact lie_nsmul e m)
  let P : Matrix (Fin g) (Fin g) T := Matrix.of fun l j => b.repr (Dψ (b' j)) l
  have hP : ∀ j, Dψ (b' j) = ∑ l, P l j • b l := fun j => (b.sum_repr _).symm
  have hPN : P * N = (m : T) • (1 : Matrix (Fin g) (Fin g) T) := mat_col b.linearIndependent fun j => by
    rw [← mat_comp Dψ hN hP j]
    have := LinearMap.congr_fun hc (b j)
    simp only [LinearMap.comp_apply] at this
    rw [this]
    simp [Matrix.one_apply, Nat.cast_smul_eq_nsmul]
  have hd := congrArg Matrix.det hPN
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact isUnit_of_mul_isUnit_right (hd ▸ hm.pow _)

theorem frob_nat {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) {σ : T →+* T} {X Y X' Y' : AbS T g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hB : IsBC σ Y Y' gY) {F : Hom X X'} {F₂ : Hom Y Y'} {φ : Hom X Y} {φ' : Hom X' Y'}
    (hF : IsFrob gX ℓ F) (hF₂ : IsFrob gY ℓ F₂) (hc : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) :
    Hom.comp F₂ φ = Hom.comp φ' F := by
  apply Hom.ext'
  show Hom.m φ ≫ Hom.m F₂ = Hom.m F ≫ Hom.m φ'
  apply hB.pb.hom_ext
  · apply Om.hom_ext_aff
    intro W _ x
    obtain ⟨ρ, hρ⟩ : ∃ ρ : T →+* W, x ≫ X.f = spm ρ := ⟨(Spec.preimage (x ≫ X.f)).hom, (Spec.map_preimage _).symm⟩
    have hW : (ℓ : W) = 0 := by rw [← map_natCast ρ, hT, map_zero]
    let σW : W →+* W := powCharRingHom W ℓ 1 hp hW
    have hσW : ∀ y, σW y = y ^ ℓ := fun y => by simp [σW, powCharRingHom_apply]
    have e1 := Om.frob_pt hF ρ σW hσW x hρ
    have e2 := Om.frob_pt hF₂ ρ σW hσW (x ≫ Hom.m φ) (by rw [Category.assoc, Hom.over, hρ])
    calc x ≫ (Hom.m φ ≫ Hom.m F₂) ≫ gY = (x ≫ Hom.m φ) ≫ Hom.m F₂ ≫ gY := by simp only [Category.assoc]
      _ = (spm σW ≫ x) ≫ Hom.m φ := by rw [e2, Category.assoc]
      _ = (x ≫ Hom.m F ≫ gX) ≫ Hom.m φ := by rw [e1]
      _ = x ≫ (Hom.m F ≫ Hom.m φ') ≫ gY := by simp only [Category.assoc, hc]
  · simp only [Category.assoc, Hom.over]

theorem v_nat {X Y X' Y' : AbS T g} {F : Hom X X'} {F₂ : Hom Y Y'} {V : Hom X' X} {V₂ : Hom Y' Y} {φ : Hom X Y}
    {φ' : Hom X' Y'} {n : ℕ} (hFi : IsIsog F) (hV : Hom.comp V F = n • Hom.id X)
    (hV₂ : Hom.comp V₂ F₂ = n • Hom.id Y) (hn : Hom.comp F₂ φ = Hom.comp φ' F) :
    Hom.comp V₂ φ' = Hom.comp φ V := by
  have a1 : Hom.comp (Hom.comp V₂ φ') F = n • φ := by
    rw [Hom.comp_assoc, ← hn, ← Hom.comp_assoc, hV₂, Hom.nsmul_id_comp]
  have a2 : Hom.comp (Hom.comp φ V) F = n • φ := by
    rw [Hom.comp_assoc, hV, Hom.comp_nsmul_id]
  obtain ⟨χ, -, hχ⟩ := factor_holds T g g g X X' Y F (n • φ) hFi (fun A _ _ x hx => by
    rw [← a2, Hom.comp_app, hx, map_zero])
  rw [hχ _ a1, ← hχ _ a2]

theorem exists_isHasseMatrix₃ {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (X : AbS T g) (e : X.Lie)
    (b : Module.Basis (Fin g) T e.V) : ∃ M, IsHasseMatrix₃ ℓ X e b M := by
  let σ : T →+* T := powCharRingHom T ℓ 1 hp hT
  have hσ : ∀ y, σ y = y ^ ℓ := fun y => by simp [σ, powCharRingHom_apply]
  obtain ⟨X', gA, hB⟩ := bcEx_holds T T σ g X
  obtain ⟨F, V, hF, hV⟩ := frob_gen hp hT hσ hB
  obtain ⟨⟨e'⟩, -⟩ := lieEx_holds T g X'
  obtain ⟨c, hc⟩ := Om.tan_ex hB e e' b
  obtain ⟨DV, hDV, -⟩ := lieD_holds T g g X' X e' e V
  exact ⟨Matrix.of fun l j => b.repr (DV (c j)) l, σ, X', gA, F, V, e', c, DV, hσ, hB, hF, hV, hc, hDV,
    fun j => (b.sum_repr _).symm⟩

theorem det_hasseMatrix_isogeny {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (X Y : AbS T g) (e : X.Lie) (e' : Y.Lie)
    (b : Module.Basis (Fin g) T e.V) (b' : Module.Basis (Fin g) T e'.V) (M M' N : Matrix (Fin g) (Fin g) T)
    (φ : Hom X Y) (ψ : Hom Y X) (m : ℕ) (Dφ : e.V →ₗ[T] e'.V) (hX : IsHasseMatrix₃ ℓ X e b M) (hY : IsHasseMatrix₃ ℓ Y e' b' M')
    (hψ : Hom.comp ψ φ = m • Hom.id X) (hm : ¬ ℓ ∣ m) (hD : Lie.IsDifferentialOf e e' φ Dφ)
    (hN : ∀ j, Dφ (b j) = ∑ l, N l j • b' l) : M.det = N.det ^ (ℓ - 1) * M'.det := by
  obtain ⟨σ, X', gA, F, V, e₁, c, DV, hσ, hB, hF, hV, hTn, hDV, hM⟩ := hX
  obtain ⟨σ₂, Y', gY, F₂, V₂, e₂, c₂, DV₂, hσ₂, hB₂, hF₂, hV₂, hT₂, hDV₂, hM₂⟩ := hY
  obtain rfl : σ₂ = σ := RingHom.ext fun y => by rw [hσ, hσ₂]
  obtain ⟨bH, hbH⟩ := bcHom_holds T T σ₂ g g X X' gA Y Y' gY hB hB₂
  have hc := (hbH φ).1
  have hvn := v_nat (frob_isog hp hT hσ hB hF) hV hV₂ (frob_nat hp hT hB₂ hF hF₂ hc)
  obtain ⟨Dφ', hDφ', -⟩ := lieD_holds T g g X' Y' e₁ e₂ (bH φ)
  have hcomp : DV₂ ∘ₗ Dφ' = Dφ ∘ₗ DV := (lieD_holds T g g X' Y e₁ e' (Hom.comp V₂ (bH φ))).unique
    (Om.isDifferential_comp₄ hDφ' hDV₂) (by rw [hvn]; exact Om.isDifferential_comp₄ hDV hD)
  have tD : IsTangentBaseChange σ₂ e' e₂ gY (fun j => Dφ (b j)) (fun j => Dφ' (c j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D hc hD hDφ' (Om.tangentBaseChange_iff_forall.1 hTn j)
  have tl := Om.tan_lin hB₂ tD hT₂ (fun j l => N l j) hN
  let Nσ : Matrix (Fin g) (Fin g) T := σ₂.mapMatrix N
  have hL := mat_comp DV₂ (N := Nσ) (w := fun j => Dφ' (c j)) tl hM₂
  have hR := mat_comp Dφ (N := M) (w := fun j => DV (c j)) hM hN
  have heq : M' * Nσ = N * M := mat_col b'.linearIndependent fun j => by
    rw [← hL j, ← hR j]; exact LinearMap.congr_fun hcomp (c j)
  have hd := congrArg Matrix.det heq
  have hσd : Nσ.det = N.det ^ ℓ := by
    simp only [Nσ]
    rw [← RingHom.map_det, hσ₂]
  rw [Matrix.det_mul, Matrix.det_mul, hσd] at hd
  obtain ⟨q, rfl⟩ : ∃ q, ℓ = q + 1 := ⟨ℓ - 1, by have := hp.pos; omega⟩
  refine (det_unit (nat_unit hp hT hm) hψ hD hN).mul_left_cancel ?_
  rw [Nat.add_sub_cancel, ← hd, pow_succ]
  ring
end HasseMatrixExistence

theorem hasse_invariant_isogeny : HasseIsog := fun _ _ _ _ hp hT =>
  ⟨HasseMatrixExistence.exists_isHasseMatrix₃ hp hT, HasseMatrixExistence.det_hasseMatrix_isogeny hp hT⟩
end MiddleDegreeVanishing.SG
end
end
