import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.NilpotentLiftLocal
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.NilpotentLiftAffine
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

variable {R : Type} [CommRing R] {g : ℕ} {O : Type} [Ring O] {I : Ideal R} {X X' : AbS R g}
  {ι : O →+* End X} {ι' : O →+* End X'}
def IdealKillsAlgebra (I : Ideal R) (T : Type) [CommRing T] [Algebra R T] : Prop := ∀ a ∈ I, algebraMap R T a = 0
abbrev ExtendedIdeal₂ (I : Ideal R) (T : Type) [CommRing T] [Algebra R T] : Ideal T := I.map (algebraMap R T)
abbrev mq (I : Ideal R) (T : Type) [CommRing T] [Algebra R T] : T →ₐ[R] T ⧸ ExtendedIdeal₂ I T := Ideal.Quotient.mkₐ R _
theorem kl_quot (I : Ideal R) (T : Type) [CommRing T] [Algebra R T] : IdealKillsAlgebra I (T ⧸ ExtendedIdeal₂ I T) := fun a ha => by
  rw [← (mq I T).commutes]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
theorem act_map (b : O) {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T')
    (x : X.P T) : orderActionOnPoints ι b (P.map X u x) = P.map X u (orderActionOnPoints ι b x) := app_map _ _ _
structure Cor (I : Ideal R) {X X' : AbS R g} (ι : O →+* End X) (ι' : O →+* End X') where
  Θ : ∀ (T : Type) [CommRing T] [Algebra R T], IdealKillsAlgebra I T → X.P T ≃+ X'.P T
  nat : ∀ (T T' : Type) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (h : IdealKillsAlgebra I T) (h' : IdealKillsAlgebra I T')
    (u : T →ₐ[R] T') (x : X.P T), Θ T' h' (P.map X u x) = P.map X' u (Θ T h x)
  lin : ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (b : O) (x : X.P T),
    Θ T h (orderActionOnPoints ι b x) = orderActionOnPoints ι' b (Θ T h x)
def Cor.symm (c : Cor I ι ι') : Cor I ι' ι where
  Θ T _ _ h := (c.Θ T h).symm
  nat T T' _ _ _ _ h h' u x := by
    rw [AddEquiv.symm_apply_eq, c.nat T T' h h', AddEquiv.apply_symm_apply]
  lin T _ _ h b x := by rw [AddEquiv.symm_apply_eq, c.lin, AddEquiv.apply_symm_apply]

theorem mono_baseChange_quotient {X₀ : AbS (R ⧸ I) g} {gA : X₀.A ⟶ X.A} (H : IsBC (Ideal.Quotient.mk I) X X₀ gA) : Mono gA := by
  have : IsClosedImmersion (spm (Ideal.Quotient.mk I)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion gA := MorphismProperty.of_isPullback H.pb.flip this
  infer_instance

theorem exists_cor {X₀ X₀' : AbS (R ⧸ I) g} {ι₀ : O →+* End X₀} {ι₀' : O →+* End X₀'} {gA : X₀.A ⟶ X.A}
    {gA' : X₀'.A ⟶ X'.A} (H : IsBC (Ideal.Quotient.mk I) X X₀ gA) (H' : IsBC (Ideal.Quotient.mk I) X' X₀' gA')
    (e : ∀ b, Hom.m (End.h (ι₀ b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (e' : ∀ b, Hom.m (End.h (ι₀' b)) ≫ gA' = gA' ≫ Hom.m (End.h (ι' b)))
    (θ : Hom X₀ X₀') [IsIso (Hom.m θ)] (ol : IsOrderLinearHom ι₀ ι₀' θ) :
    ∃ c : Cor I ι ι', ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (x : X.P T) (x' : X'.P T),
      c.Θ T h x = x' ↔ ∃ x₀, x₀ ≫ gA = x.1 ∧ x₀ ≫ Hom.m θ ≫ gA' = x'.1 := by
  have := mono_baseChange_quotient H
  have A : ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T), ∃ Θ : X.P T ≃+ X'.P T, ∀ x x',
      Θ x = x' ↔ ∃ x₀, x₀ ≫ gA = x.1 ∧ x₀ ≫ Hom.m θ ≫ gA' = x'.1 := fun T _ _ h => by
    letI : Algebra (R ⧸ I) T := (Ideal.Quotient.lift I (algebraMap R T) h).toAlgebra
    haveI : IsScalarTower R (R ⧸ I) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hθ : Function.Bijective (Hom.app θ (spm (algebraMap (R ⧸ I) T))) := by
      refine ⟨fun x y hxy => Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val hxy)), fun y => ?_⟩
      refine ⟨⟨y.1 ≫ inv (Hom.m θ), ?_⟩, Subtype.ext (by simp)⟩
      rw [← Hom.over θ, Category.assoc, IsIso.inv_hom_id_assoc, y.2]
    let β := AddEquiv.ofBijective _ (baseChangePoint_bijective (X := X) (R' := R ⧸ I) H T)
    let β' := AddEquiv.ofBijective _ (baseChangePoint_bijective (X := X') (R' := R ⧸ I) H' T)
    refine ⟨β.symm.trans ((AddEquiv.ofBijective _ hθ).trans β'), fun x x' => ?_⟩
    have h1 : (β.symm x).1 ≫ gA = x.1 := congrArg Subtype.val (β.apply_symm_apply x)
    constructor
    · rintro rfl
      exact ⟨_, h1, (Category.assoc _ _ _).symm⟩
    · rintro ⟨x₀, h2, h3⟩
      obtain rfl : x₀ = (β.symm x).1 := (cancel_mono gA).1 (h2.trans h1.symm)
      exact Subtype.ext ((Category.assoc _ _ _).trans h3)
  choose Θ hΘ using A
  refine ⟨⟨Θ, fun T T' _ _ _ _ h h' u x => ?_, fun T _ _ h b x => ?_⟩, hΘ⟩
  · obtain ⟨x₀, h1, h2⟩ := (hΘ T h x _).1 rfl
    exact (hΘ T' h' _ _).2 ⟨spm u.toRingHom ≫ x₀, by rw [Category.assoc, h1]; rfl, by rw [Category.assoc, h2]; rfl⟩
  · obtain ⟨x₀, h1, h2⟩ := (hΘ T h x _).1 rfl
    refine (hΘ T h _ _).2 ⟨x₀ ≫ Hom.m (End.h (ι₀ b)), by rw [Category.assoc, e, ← Category.assoc, h1]; rfl, ?_⟩
    have := congrArg Hom.m (ol b)
    rw [Hom.comp_m, Hom.comp_m] at this
    rw [Category.assoc, reassoc_of% this, e', Hom.app_val, ← h2]; simp

section
variable (c : Cor I ι ι') {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
def Cor.IsLiftOfReducedImage (x : X.P T) (x' : X'.P T) : Prop :=
  c.Θ _ (kl_quot I T) (P.map X (mq I T) x) = P.map X' (mq I T) x'
def fac (u : T →ₐ[R] T') (h : IdealKillsAlgebra I T') : (T ⧸ ExtendedIdeal₂ I T) →ₐ[R] T' :=
  Ideal.Quotient.liftₐ _ u fun a ha => by
    have : ExtendedIdeal₂ I T ≤ RingHom.ker u := Ideal.map_le_iff_le_comap.2 fun r hr => by
      simpa using h r hr
    exact this ha
theorem fac_mk (u : T →ₐ[R] T') (h : IdealKillsAlgebra I T') : (fac u h).comp (mq I T) = u := by ext; rfl
variable {c}
theorem Cor.IsLiftOfReducedImage.kl {x : X.P T} {x' : X'.P T} (H : c.IsLiftOfReducedImage x x') (u : T →ₐ[R] T') (h : IdealKillsAlgebra I T') :
    c.Θ _ h (P.map X u x) = P.map X' u x' := by
  rw [← fac_mk u h, ← map_map, ← map_map, c.nat _ _ (kl_quot I T), H]
theorem Cor.IsLiftOfReducedImage.map {x : X.P T} {x' : X'.P T} (H : c.IsLiftOfReducedImage x x') (u : T →ₐ[R] T') :
    c.IsLiftOfReducedImage (P.map X u x) (P.map X' u x') := by
  unfold Cor.IsLiftOfReducedImage; rw [map_map, map_map]; exact H.kl _ _
theorem Cor.lifts_theta_of_idealKillsAlgebra (h : IdealKillsAlgebra I T) (x : X.P T) : c.IsLiftOfReducedImage x (c.Θ T h x) := c.nat _ _ _ _ _ _
theorem Cor.IsLiftOfReducedImage.add {x y : X.P T} {x' y' : X'.P T} (H : c.IsLiftOfReducedImage x x') (H' : c.IsLiftOfReducedImage y y') : c.IsLiftOfReducedImage (x + y) (x' + y') := by
  unfold Cor.IsLiftOfReducedImage at *; rw [map_add, map_add, map_add, H, H']
theorem Cor.IsLiftOfReducedImage.act {x : X.P T} {x' : X'.P T} (H : c.IsLiftOfReducedImage x x') (b : O) : c.IsLiftOfReducedImage (orderActionOnPoints ι b x) (orderActionOnPoints ι' b x') := by
  unfold Cor.IsLiftOfReducedImage at *; rw [← act_map, ← act_map, c.lin, H]
theorem Cor.IsLiftOfReducedImage.symm {x : X.P T} {x' : X'.P T} (H : c.IsLiftOfReducedImage x x') : c.symm.IsLiftOfReducedImage x' x :=
  (AddEquiv.symm_apply_eq _).2 (Eq.symm H)
theorem Cor.IsLiftOfReducedImage.uniq {x : X.P T} {x' x'' : X'.P T} (H : c.IsLiftOfReducedImage x x') (H' : c.IsLiftOfReducedImage x x'') :
    P.map X' (mq I T) (x' - x'') = 0 := by
  unfold Cor.IsLiftOfReducedImage at *; rw [map_sub, ← H, ← H', sub_self]
end

theorem alg_of {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (u : Sp T' ⟶ Sp T)
    (hu : u ≫ spm (algebraMap R T) = spm (algebraMap R T')) : ∃ h : T →ₐ[R] T', spm h.toRingHom = u := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective u
  rw [← Spec.map_comp] at hu
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective hu)
  exact ⟨⟨φ.hom, fun r => DFunLike.congr_fun this r⟩, rfl⟩

theorem Cor.chart (c : Cor I ι ι') (hI : I * I = ⊥) {S : SmallScheme₄} (t : S ⟶ Sp R) (x : X.Pt t) (p : S) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (u : Sp E ⟶ S) (hu : u ≫ t = spm (algebraMap R E))
      (x' : X'.P E), IsOpenImmersion u ∧ (∃ q, u q = p) ∧ c.IsLiftOfReducedImage (Pt.res X u hu x) x' := by
  obtain ⟨i, q, rfl⟩ := S.affineOpenCover.openCover.exists_eq p
  let C : Type := S.affineOpenCover.X i
  let v : Sp C ⟶ S := S.affineOpenCover.f i
  have hv0 : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (S.affineOpenCover.f i))
  letI alg : Algebra R C := (Spec.preimage (v ≫ t)).hom.toAlgebra
  have hv : v ≫ t = spm (algebraMap R C) := by
    show v ≫ t = Spec.map (CommRingCat.ofHom (Spec.preimage (v ≫ t)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let y : X.P C := Pt.res X v hv x
  let y₀ := c.Θ _ (kl_quot I C) (P.map X (mq I C) y)
  have hn : IsNilpotent (ExtendedIdeal₂ I C) := ⟨2, by rw [sq, ← Ideal.map_mul, hI, Ideal.map_bot]; rfl⟩
  haveI := X'.bundle.smooth
  obtain ⟨J, a, ha, hl⟩ := Smooth.exists_span_eq_top_and_forall_exists_lift_away_of_isNilpotent X'.f (ExtendedIdeal₂ I C) hn
    (spm (algebraMap R C)) y₀.1 (by rw [y₀.2, ← Spec.map_comp]; rfl)
  obtain ⟨j, q', hq⟩ := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of C) a ha).openCover.exists_eq q
  obtain ⟨z, hz1, hz2⟩ := hl j
  let E := Localization.Away (a j)
  let f : C →ₐ[R] E := IsScalarTower.toAlgHom R C E
  have hf : spm (algebraMap C E) ≫ spm (algebraMap R C) = spm (algebraMap R E) := specMap_algebraMap_tower₃ E
  refine ⟨E, inferInstance, inferInstance, spm (algebraMap C E) ≫ v, by rw [Category.assoc, hv, hf],
    ⟨z, hz1.trans hf⟩, inferInstance, ⟨q', ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply]; exact congrArg v hq
  · have hle : (ExtendedIdeal₂ I C).map (algebraMap C E) ≤ ExtendedIdeal₂ I E := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    have e1 : Pt.res X (spm (algebraMap C E) ≫ v) (by rw [Category.assoc, hv, hf]) x = P.map X f y :=
      Subtype.ext (Category.assoc _ _ _)
    unfold Cor.IsLiftOfReducedImage
    rw [e1, map_map, ← fac_mk ((mq I E).comp f) (kl_quot I E), ← map_map, c.nat _ _ (kl_quot I C)]
    apply Subtype.ext
    have := congrArg (fun m => spm (Ideal.Quotient.factor hle) ≫ m) hz2
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at this
    refine Eq.trans ?_ this.symm
    rw [map_val]; congr 3
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem Cor.ext (c : Cor I ι ι') (hI : I * I = ⊥) {g' : ℕ} (Y : AbS R g') {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t)
    (P Q : Y.Pt t) (h : ∀ (E : Type) [CommRing E] [Algebra R E] (u : Sp E ⟶ S) (hu : u ≫ t = spm (algebraMap R E))
      (x' : X'.P E), c.IsLiftOfReducedImage (Pt.res X u hu x) x' → Pt.res Y u hu P = Pt.res Y u hu Q) : P = Q := by
  choose E i1 i2 u hu x' h1 h2 h3 using c.chart hI t x
  apply Subtype.ext
  apply (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) S (fun p => Sp (E p)) u
    (fun p => by obtain ⟨q, hq⟩ := h2 p; exact ⟨p, q, hq⟩) h1).hom_ext
  intro p
  exact congrArg Subtype.val (h (E p) (u p) (hu p) (x' p) (h3 p))

theorem res_res {S S' S'' : SmallScheme₄} {t : S ⟶ Sp R} {t' : S' ⟶ Sp R} {t'' : S'' ⟶ Sp R} (u : S' ⟶ S) (hu : u ≫ t = t')
    (v : S'' ⟶ S') (hv : v ≫ t' = t'') (x : X.Pt t) :
    Pt.res X v hv (Pt.res X u hu x) = Pt.res X (v ≫ u) (by rw [Category.assoc, hu, hv]) x :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem Cor.drinfeld (c : Cor I ι ι') (hI : I * I = ⊥) (b : O)
    (hb : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X'.P T), P.map X' (mq I T) x = 0 → orderActionOnPoints ι' b x = 0) :
    ∃ φ : Hom X X', ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (x' : X'.P T),
      c.IsLiftOfReducedImage x x' → Hom.app φ _ x = orderActionOnPoints ι' b x' := by
  have U : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (x' x'' : X'.P T), c.IsLiftOfReducedImage x x' → c.IsLiftOfReducedImage x x'' →
      orderActionOnPoints ι' b x' = orderActionOnPoints ι' b x'' := fun T _ _ x x' x'' h h' => by
    rw [← sub_eq_zero, ← map_sub]; exact hb T _ (h.uniq h')
  choose E i1 i2 u hu y h1 h2 h3 using c.chart hI X.f ⟨𝟙 _, Category.id_comp _⟩
  have h4 : ∀ p (T : Type) [CommRing T] [Algebra R T] (v : Sp T ⟶ Sp (E p)) (x : X.P T) (x' : X'.P T),
      v ≫ u p = x.1 → c.IsLiftOfReducedImage x x' → v ≫ (orderActionOnPoints ι' b (y p)).1 = (orderActionOnPoints ι' b x').1 := fun p T _ _ v x x' hv hx => by
    obtain ⟨f, rfl⟩ := alg_of (R := R) v (by rw [← hu, ← Category.assoc, hv, x.2])
    have := (h3 p).map f
    rw [show P.map X f _ = x from Subtype.ext (by rw [← hv]; simp [map_val])] at this
    rw [← U T x _ _ this hx, act_map]; rfl
  let 𝒰 : X.A.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X.A (fun p => Sp (E p)) u
    (fun p => by obtain ⟨q, hq⟩ := h2 p; exact ⟨p, q, hq⟩) h1
  have hg : ∀ p q, pullback.fst (u p) (u q) ≫ (orderActionOnPoints ι' b (y p)).1 = pullback.snd (u p) (u q) ≫ (orderActionOnPoints ι' b (y q)).1 :=
    fun p q => by
      have w : pullback.snd (u p) (u q) ≫ spm (algebraMap R (E q)) =
          pullback.fst (u p) (u q) ≫ spm (algebraMap R (E p)) := by
        rw [← hu, ← hu, pullback.condition_assoc]
      refine congrArg Subtype.val (c.ext hI X' (t := pullback.fst (u p) (u q) ≫ spm (algebraMap R (E p)))
        ⟨pullback.fst (u p) (u q) ≫ u p, by rw [Category.assoc, hu]⟩
        (Pt.res X' _ rfl (orderActionOnPoints ι' b (y p))) (Pt.res X' _ w (orderActionOnPoints ι' b (y q))) fun T _ _ v hv x' hx => ?_)
      apply Subtype.ext
      simp only [Pt.res_val, ← Category.assoc]
      rw [h4 p T _ _ x' (Category.assoc _ _ _) hx, h4 q T _ _ x' _ hx]
      rw [Category.assoc, ← pullback.condition]; rfl
  let m : X.A ⟶ X'.A := 𝒰.glueMorphisms (fun p => (orderActionOnPoints ι' b (y p)).1) hg
  have hm : ∀ p, u p ≫ m = (orderActionOnPoints ι' b (y p)).1 := fun p => 𝒰.ι_glueMorphisms _ hg p
  have hf : m ≫ X'.f = X.f := 𝒰.hom_ext _ _ fun p => by
    show u p ≫ _ = u p ≫ _
    rw [← Category.assoc, hm, hu]; exact (orderActionOnPoints ι' b (y p)).2
  have key : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (x' : X'.P T),
      c.IsLiftOfReducedImage x x' → x.1 ≫ m = (orderActionOnPoints ι' b x').1 := fun T _ _ x x' hx => by
    apply (𝒰.pullback₁ x.1).hom_ext
    intro p
    show pullback.fst x.1 (u p) ≫ _ = pullback.fst x.1 (u p) ≫ _
    rw [pullback.condition_assoc, hm]
    have w : pullback.snd x.1 (u p) ≫ spm (algebraMap R (E p)) = pullback.fst x.1 (u p) ≫ spm (algebraMap R T) := by
      rw [← hu, ← pullback.condition_assoc, x.2]
    refine congrArg Subtype.val (UnitaryAlgebraSetting.pt_eq_of_affine X' (Pt.res X' _ w (orderActionOnPoints ι' b (y p)))
      (Pt.res X' _ rfl (orderActionOnPoints ι' b x')) fun T' _ _ v hv => ?_)
    obtain ⟨f, hf⟩ := alg_of (R := R) (v ≫ pullback.fst x.1 (u p)) (by rw [Category.assoc, hv])
    apply Subtype.ext
    simp only [Pt.res_val, ← Category.assoc]
    rw [h4 p T' _ _ _ _ (hx.map f), act_map, ← hf]
    · exact (Category.assoc _ _ _).symm
    · rw [map_val, hf, Category.assoc, Category.assoc, pullback.condition]
  have key' : ∀ {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) (T : Type) [CommRing T] [Algebra R T] (v : Sp T ⟶ S)
      (hv : v ≫ t = spm (algebraMap R T)) (x' : X'.P T), c.IsLiftOfReducedImage (Pt.res X v hv x) x' →
      Pt.res X' v hv (Pt.res X' x.1 x.2 ⟨m, hf⟩) = orderActionOnPoints ι' b x' := fun x T _ _ v hv x' hx =>
    Subtype.ext ((Category.assoc _ _ _).symm.trans (key T _ _ hx))
  refine ⟨⟨⟨m, hf⟩, fun {S} t x z => ?_⟩, fun T _ _ x x' hx => Subtype.ext (key T x x' hx)⟩
  refine c.ext hI X' x _ _ fun T _ _ v hv x' hx => ?_
  refine c.ext hI X' (Pt.res X v hv z) _ _ fun T' _ _ v' hv' z' hz => ?_
  obtain ⟨f, rfl⟩ := alg_of (R := R) v' hv'
  have hx' : c.IsLiftOfReducedImage (Pt.res X _ hv' (Pt.res X v hv x)) _ := hx.map f
  rw [res_res] at hx' hz
  rw [res_res v hv _ hv', res_res v hv _ hv', map_add, key' x _ _ _ _ hx', key' z _ _ _ _ hz, ← map_add]
  exact key' _ _ _ _ _ (by rw [map_add]; exact hx'.add hz)
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

variable {R : Type} [CommRing R] {g : ℕ} {O : Type} [Ring O] {I : Ideal R} {X X' : AbS R g}
  {ι : O →+* End X} {ι' : O →+* End X'} (d : X.Lie) (d' : X'.Lie)
section
variable {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
def rs (u : T →ₐ[R] T') (J : Ideal T) (J' : Ideal T') (h : ∀ a ∈ J, u a ∈ J') : J →ₗ[R] J' where
  toFun a := ⟨u a, h a a.2⟩
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_smul' r _ := Subtype.ext (map_smul u r _)
theorem tau_nat (u : T →ₐ[R] T') {J : Ideal T} {J' : Ideal T'} (hJ : J * J = ⊥) (hJ' : J' * J' = ⊥)
    (f : J →ₗ[R] J') (hf : ∀ a : J, u a = f a) (ξ : J ⊗[R] d.V) :
    P.map X u (d.τ T J hJ ξ) = d.τ T' J' hJ' (f.rTensor _ ξ) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => exact d.nat _ _ u _ _ _ _ _ _ _ (hf a)
variable {d d'} in
theorem tau_D {φ : Hom X X'} {F : d.V →ₗ[R] d'.V} (h : Lie.IsDifferentialOf d d' φ F) {J : Ideal T} (hJ : J * J = ⊥)
    (ξ : J ⊗[R] d.V) : Hom.app φ _ (d.τ T J hJ ξ) = d'.τ T J hJ (F.lTensor _ ξ) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => exact h _ _ _ _ _
theorem map_sq (u : T →ₐ[R] T') {J : Ideal T} (hJ : J * J = ⊥) : J.map u * J.map u = ⊥ := by
  rw [← Ideal.map_mul, hJ, Ideal.map_bot]
end
theorem IT_mul_self_eq_bot (hI : I * I = ⊥) (T : Type) [CommRing T] [Algebra R T] : ExtendedIdeal₂ I T * ExtendedIdeal₂ I T = ⊥ := by
  rw [← Ideal.map_mul, hI, Ideal.map_bot]
theorem lTensor_eq_zero_of_mem_smul_top {M V V' : Type} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] [AddCommGroup V']
    [Module R V'] (𝔞 : Ideal R) (hM : ∀ r ∈ 𝔞, ∀ m : M, r • m = 0) (F : V →ₗ[R] V')
    (hF : ∀ v, F v ∈ 𝔞 • (⊤ : Submodule R V')) : F.lTensor M = 0 := by
  refine TensorProduct.ext' fun m v => ?_
  rw [LinearMap.lTensor_tmul, LinearMap.zero_apply]
  refine Submodule.smul_induction_on (p := fun w => m ⊗ₜ[R] w = 0) (hF v) (fun r hr w _ => ?_) fun a b ha hb => ?_
  · rw [← TensorProduct.smul_tmul, hM r hr, TensorProduct.zero_tmul]
  · rw [TensorProduct.tmul_add, ha, hb, add_zero]
theorem smul_IT_eq_zero_of_mul_eq_bot {𝔪 : Ideal R} (h : 𝔪 * I = ⊥) (T : Type) [CommRing T] [Algebra R T] :
    ∀ r ∈ 𝔪, ∀ m : ExtendedIdeal₂ I T, r • m = 0 := fun r hr m => by
  apply Subtype.ext
  have : algebraMap R T r * m ∈ (𝔪 * I).map (algebraMap R T) := by
    rw [Ideal.map_mul]; exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hr) m.2
  rw [h, Ideal.map_bot, Ideal.mem_bot] at this
  exact (Algebra.smul_def r (m : T)).trans this
theorem smul_kill {V : Type} [AddCommGroup V] [Module R V] {𝔪 : Ideal R} (h : 𝔪 * I = ⊥) {r : R} (hr : r ∈ 𝔪) {v : V}
    (hv : v ∈ I • (⊤ : Submodule R V)) : r • v = 0 := by
  have := Submodule.smul_mem_smul hr hv
  rwa [← mul_smul, h, Submodule.bot_smul, Submodule.mem_bot] at this
variable (I) in
theorem kl_ex : IdealKillsAlgebra I (Ex (R ⧸ I) (R ⧸ I)) := fun a ha => by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ I), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 ha,
    map_zero]
theorem sub_mem_smul_top_of_tangent_eq {v w : d.V} (h : tS d (R ⧸ I) (1 ⊗ₜ v) = tS d (R ⧸ I) (1 ⊗ₜ w)) : v - w ∈ I • (⊤ : Submodule R d.V) := by
  have := congrArg (TensorProduct.quotTensorEquivQuotSMul d.V I) (tangentPoint_injective d _ h)
  rwa [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.eq] at this
def Cor.LiftsDifferential (c : Cor I ι ι') (F : d.V →ₗ[R] d'.V) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (J : Ideal T) (hJ : J * J = ⊥) (ξ : J ⊗[R] d.V),
    c.Θ T h (d.τ T J hJ ξ) = d'.τ T J hJ (F.lTensor _ ξ)
theorem Cor.exD (c : Cor I ι ι') : ∃ F, c.LiftsDifferential d d' F := by
  let S := R ⧸ I
  have h1 : ∀ v : d.V, ∃ z, tS d' S z = c.Θ _ (kl_ex I) (tS d S (1 ⊗ₜ v)) := fun v => (exists_tS_eq_iff_map_fst_eq_zero d' S _).2 (by
    rw [← c.nat _ _ _ (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha), (exists_tS_eq_iff_map_fst_eq_zero d S _).1 ⟨_, rfl⟩, map_zero])
  choose E hE using h1
  have sm : ∀ {V : Type} [AddCommGroup V] [Module R V] (r : R) (z : S ⊗[R] V), r • z = algebraMap R S r • z :=
    fun r z => (algebraMap_smul S r z).symm
  let E' : d.V →ₗ[R] S ⊗[R] d'.V :=
    { toFun := E
      map_add' := fun x y => tangentPoint_injective d' S (by rw [map_add, hE, hE, hE, TensorProduct.tmul_add, map_add, map_add])
      map_smul' := fun r x => tangentPoint_injective d' S (by
        rw [RingHom.id_apply, sm, tangentPoint_smul₂, hE, hE, TensorProduct.tmul_smul, sm, tangentPoint_smul₂, c.nat _ _ (kl_ex I)]) }
  obtain ⟨F, hF⟩ := Module.projective_lifting_property (TensorProduct.mk R S d'.V 1) E'
    (TensorProduct.mk_surjective R _ S Ideal.Quotient.mk_surjective)
  refine ⟨F, fun T _ _ h J hJ ξ => ?_⟩
  letI : Algebra (R ⧸ I) T := (Ideal.Quotient.lift I (algebraMap R T) h).toAlgebra
  haveI : IsScalarTower R (R ⧸ I) T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.lTensor_tmul, ← map_ev_tangentPoint d S, ← map_ev_tangentPoint d' S, c.nat _ _ (kl_ex I), ← hE]
    exact congrArg (fun z => P.map X' _ (tS d' S z)) (LinearMap.congr_fun hF v).symm
variable {d d'} {c : Cor I ι ι'} {F : d.V →ₗ[R] d'.V}
theorem Cor.LiftsDifferential.lf (h : c.LiftsDifferential d d' F) {T : Type} [CommRing T] [Algebra R T] {J : Ideal T} (hJ : J * J = ⊥)
    (ξ : J ⊗[R] d.V) : c.IsLiftOfReducedImage (d.τ T J hJ ξ) (d'.τ T J hJ (F.lTensor _ ξ)) := by
  unfold Cor.IsLiftOfReducedImage
  let f := rs (mq I T) J (J.map (mq I T)) fun a ha => Ideal.mem_map_of_mem _ ha
  rw [tau_nat d _ hJ (map_sq _ hJ) f fun _ => rfl, tau_nat d' _ hJ (map_sq _ hJ) f fun _ => rfl, h,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
theorem Cor.LiftsDifferential.one (h : c.LiftsDifferential d d' F) (v : d.V) :
    c.Θ _ (kl_ex I) (tS d (R ⧸ I) (1 ⊗ₜ v)) = tS d' (R ⧸ I) (1 ⊗ₜ F v) := h _ _ _ _ _
theorem app_tangent_one_tmul {φ : Hom X X'} (h : Lie.IsDifferentialOf d d' φ F) (S : Type) [CommRing S] [Algebra R S] (v : d.V) :
    Hom.app φ _ (tS d S (1 ⊗ₜ v)) = tS d' S (1 ⊗ₜ F v) := h _ _ _ _ _
theorem Cor.LiftsDifferential.comm (h : c.LiftsDifferential d d' F) {b : O} {B : d.V →ₗ[R] d.V} {B' : d'.V →ₗ[R] d'.V}
    (hB : Lie.IsDifferentialOf d d (End.h (ι b)) B) (hB' : Lie.IsDifferentialOf d' d' (End.h (ι' b)) B') (v : d.V) :
    F (B v) - B' (F v) ∈ I • (⊤ : Submodule R d'.V) :=
  sub_mem_smul_top_of_tangent_eq d' (by rw [← h.one, ← app_tangent_one_tmul hB, ← app_tangent_one_tmul hB', ← h.one]; exact c.lin _ _ _ _)
theorem Cor.LiftsDifferential.inv (h : c.LiftsDifferential d d' F) {F' : d'.V →ₗ[R] d.V} (h' : c.symm.LiftsDifferential d' d F') (v : d.V) :
    F' (F v) - v ∈ I • (⊤ : Submodule R d.V) :=
  sub_mem_smul_top_of_tangent_eq d (by rw [← h'.one, ← h.one]; exact AddEquiv.symm_apply_apply _ _)

section
variable (I) (T : Type) [CommRing T] [Algebra R T]
def mI : I ⊗[R] T →ₗ[R] ExtendedIdeal₂ I T := TensorProduct.lift <| LinearMap.mk₂ R
  (fun i t => ⟨algebraMap R T i * t, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ i.2)⟩)
  (fun _ _ _ => Subtype.ext (by simp [add_mul])) (fun _ _ _ => Subtype.ext (by simp [Algebra.smul_def, mul_assoc]))
  (fun _ _ _ => Subtype.ext (by simp [mul_add])) (fun _ _ _ => Subtype.ext (by simp))
theorem mI_tmul_eq_algebraMap_mul (i : I) (t : T) : (mI I T (i ⊗ₜ t) : T) = algebraMap R T i * t := rfl
theorem mI_surjective : Function.Surjective (mI I T) := fun a => by
  have ha : (a : T) ∈ I • (⊤ : Submodule R T) := by rw [Ideal.smul_top_eq_map]; exact a.2
  have : ∃ z, (mI I T z : T) = a :=
    Submodule.smul_induction_on (p := fun w => ∃ z, (mI I T z : T) = w) ha
      (fun r hr t _ => ⟨⟨r, hr⟩ ⊗ₜ t, by rw [mI_tmul_eq_algebraMap_mul, Algebra.smul_def]⟩)
      (fun _ _ ⟨z, hz⟩ ⟨z', hz'⟩ => ⟨z + z', by rw [map_add, ← hz, ← hz']; rfl⟩)
  exact this.imp fun z hz => Subtype.ext hz
theorem mI_injective_of_flat [Module.Flat R T] : Function.Injective (mI I T) := by
  have h := (TensorProduct.lid R T).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := T) I.subtype I.subtype_injective)
  have e : ∀ z, (mI I T z : T) = TensorProduct.lid R T (I.subtype.rTensor T z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul i t => simp [mI_tmul_eq_algebraMap_mul, Algebra.smul_def]
  intro z z' hz
  exact h ((e z).symm.trans ((congrArg Subtype.val hz).trans (e z')))
variable {I} (d) (hI : I * I = ⊥)
def sg : I ⊗[R] (T ⊗[R] d.V) →+ X.P T := (d.τ T (ExtendedIdeal₂ I T) (IT_mul_self_eq_bot hI T)).comp
  ((mI I T).rTensor d.V ∘ₗ (TensorProduct.assoc R I T d.V).symm.toLinearMap).toAddMonoidHom
theorem sg_tmul_eq_tau_tmul (i : I) (t : T) (v : d.V) :
    sg d T hI (i ⊗ₜ (t ⊗ₜ v)) = d.τ T (ExtendedIdeal₂ I T) (IT_mul_self_eq_bot hI T) (mI I T (i ⊗ₜ t) ⊗ₜ v) := rfl
theorem lie_tensor_point_injective_of_flat [Module.Flat R T] : Function.Injective (sg d T hI) :=
  (d.inj _ _ _).comp ((Module.Flat.rTensor_preserves_injective_linearMap (M := d.V) _ (mI_injective_of_flat I T)).comp
    (TensorProduct.assoc R I T d.V).symm.injective)
theorem exists_sg_eq_of_map_mq_eq_zero (x : X.P T) (hx : P.map X (mq I T) x = 0) : ∃ ξ, sg d T hI ξ = x := by
  obtain ⟨η, rfl⟩ := (d.range T _ (IT_mul_self_eq_bot hI T) x).2 hx
  obtain ⟨ξ, rfl⟩ := ((LinearMap.rTensor_surjective d.V (mI_surjective I T)).comp
    (TensorProduct.assoc R I T d.V).symm.surjective) η
  exact ⟨ξ, rfl⟩
theorem triple_tensor_induction {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {p : A ⊗[R] (B ⊗[R] C) → Prop} (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ a b c, p (a ⊗ₜ (b ⊗ₜ c))) (ξ) : p ξ := by
  induction ξ using TensorProduct.induction_on with
  | zero => exact h0
  | add x y hx hy => exact ha _ _ hx hy
  | tmul a m =>
    induction m using TensorProduct.induction_on with
    | zero => rwa [TensorProduct.tmul_zero]
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact ha _ _ hx hy
    | tmul b c => exact ht _ _ _
variable {T}
theorem map_sg_eq_sg_lTensor {T' : Type} [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T') (ξ : I ⊗[R] (T ⊗[R] d.V)) :
    P.map X u (sg d T hI ξ) = sg d T' hI ((u.toLinearMap.rTensor d.V).lTensor I ξ) := by
  induction ξ using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht i t v => exact d.nat _ _ u _ _ _ _ _ _ _ (by simp [mI_tmul_eq_algebraMap_mul])
variable {d} in
theorem app_lie_tensor_point {φ : Hom X X'} (h : Lie.IsDifferentialOf d d' φ F) (ξ : I ⊗[R] (T ⊗[R] d.V)) :
    Hom.app φ _ (sg d T hI ξ) = sg d' T hI ((F.lTensor T).lTensor I ξ) := by
  induction ξ using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht i t v => exact h _ _ _ _ _
end
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
variable {R : Type} [CommRing R] {s : 𝓞 k →+* R} {I : Ideal R} {X X' : AbS R D.g}
  {ι : D.O →+* End X} {ι' : D.O →+* End X'}
structure KottwitzData (s : 𝓞 k →+* R) {X : AbS R D.g} (ι : D.O →+* End X) where
  d : X.Lie
  Dv : D.O →+* Module.End R d.V
  isD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)
  plus : ∀ (z : D.Z) (v : d.V), Dv D.a v = s (D.τ D.a) • v → Dv z v = s (D.τ z) • v
theorem nonempty_kottwitzData (h : KottwitzCondition₂ D s X ι) : Nonempty (KottwitzData s ι) := by
  obtain ⟨d, Dv, h1, h2, -⟩ := h
  exact ⟨⟨d, Dv, h1, h2⟩⟩
theorem a_mul : D.a * D.a' = (D.m₀ : D.Z) := Subtype.ext (by
  have := D.a_mul_star
  rw [eq_sub_of_add_eq' D.a_tr] at this
  simpa [Dat.a'] using this)
theorem KottwitzData.key (K : KottwitzData s ι) (z : D.Z) (v : K.d.V) : K.Dv (z * l.π' : D.Z) v =
    s (D.τ z) • K.Dv l.π' v + s (D.τ D.a - l.r) • (K.Dv z v - s (D.τ z) • v) := by
  let β : D.Z →+* Module.End R K.d.V := K.Dv.comp (Subring.subtype _)
  let σ : D.Z →+* R := s.comp D.τ
  have ha : D.a' = D.t₀ - D.a := rfl
  have h1 : σ D.a' = D.t₀ - σ D.a := by rw [ha, map_sub, map_intCast]
  have h2 : σ D.a * (D.t₀ - σ D.a) = D.m₀ := by rw [← h1, ← map_mul, a_mul, map_intCast]
  have h3 : β D.a ((D.t₀ : R) • v - β D.a v) = (D.m₀ : R) • v := by
    have := congrArg (fun z => β z v) (a_mul (D := D))
    simpa [ha, Int.cast_smul_eq_zsmul] using this
  have h4 : β D.a (β D.a v - σ D.a' • v) = σ D.a • (β D.a v - σ D.a' • v) := by
    rw [map_sub, map_smul] at h3
    rw [← h2] at h3
    rw [map_sub, map_smul, h1]
    linear_combination (norm := module) (-1 : R) • h3
  have h5 : β z (β D.a v - σ D.a' • v) = σ z • (β D.a v - σ D.a' • v) := K.plus z _ h4
  have h6 : β l.π' v = (σ D.a - l.r) • v - (β D.a v - σ D.a' • v) := by
    have : β l.π' v = (D.t₀ : R) • v - β D.a v - (l.r : R) • v := by
      simp [Loc.π', ha, Int.cast_smul_eq_zsmul]
    rw [this, h1]; module
  have h7 : s (D.τ D.a - l.r) = σ D.a - l.r := by rw [map_sub, map_intCast]; rfl
  show β (z * l.π') v = σ z • β l.π' v + _ • (β z v - σ z • v)
  rw [map_mul, Module.End.mul_apply, h6, map_sub, h5, map_smul, h7]; module
theorem b0_mem : D.τ l.b₀ ∈ w.asIdeal := by
  have := (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
  rwa [pow_one] at this
theorem exists_c : ∃ c z : D.Z, D.τ c ∉ w.asIdeal ∧ (l.p : D.Z) * c = l.b₀ * z := by
  have hb : D.τ l.b₀ ∉ w.asIdeal ^ 2 := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem]
    have := l.b₀_val
    replace this := ((HeightOneSpectrum.valuation_of_algebraMap (K := k) w _).symm.trans
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm).trans this
    rw [this, WithZero.exp_le_exp]; norm_num
  have := w.isPrime
  have e : w.asIdeal ^ 2 ⊔ Ideal.span {D.τ l.b₀} = w.asIdeal ^ 1 := by
    refine Ideal.eq_prime_pow_of_succ_lt_of_le w.ne_bot (lt_of_le_of_ne le_sup_left fun h => hb ?_) ?_
    · rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · refine sup_le (Ideal.pow_le_pow_right (by norm_num)) ?_
      rw [pow_one, Ideal.span_singleton_le_iff_mem]; exact b0_mem l
  have hp := l.p_mem
  rw [← pow_one w.asIdeal, ← e] at hp
  obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 hp
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨z, hz⟩ := l.τ_surj 1 x
  have : D.τ (l.p - z * l.b₀) ∈ w.asIdeal ^ 2 := by
    have e2 : D.τ (l.p - z * l.b₀) = y - (D.τ z - x) * D.τ l.b₀ := by
      rw [map_sub, map_natCast, ← hxy, map_mul]; ring
    rw [e2]
    refine sub_mem hy ?_
    rw [pow_one] at hz
    rw [sq]; exact Ideal.mul_mem_mul hz (b0_mem l)
  obtain ⟨z₁, z₂, h⟩ := (l.τ_pow 2 _).1 this
  refine ⟨1 - l.p * z₂, z + l.b₀ * z₁, fun hc => w.isPrime.ne_top ?_, by linear_combination h⟩
  rw [Ideal.eq_top_iff_one]
  have := add_mem hc (Ideal.mul_mem_right (D.τ z₂) _ l.p_mem)
  simpa using this
theorem eq_zero_of_coprime_torsion {Z M : Type} [CommRing Z] [AddCommGroup M] (α : Z →+* AddMonoid.End M) {y : M} {a a' : Z} {m' : ℤ}
    {p m n : ℕ} (hp : p.Prime) (h : a + a' = m') (h1 : ¬ (p : ℤ) ∣ m') (h2 : ¬ p ∣ m) (h3 : α a' y = 0)
    (h4 : α (a ^ n) (m • y) = 0) (h5 : p • y = 0) : y = 0 := by
  have e1 : α a y = m' • y := by
    have := congrArg (fun z => α z y) h
    simp only [map_add, map_intCast, AddMonoid.End.intCast_apply] at this
    rw [← this]; exact ((congrArg (α a y + ·) h3).trans (add_zero _)).symm
  have e2 : ∀ n : ℕ, α (a ^ n) y = m' ^ n • y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, pow_succ, mul_smul, ← e1, ← map_zsmul, ← ih]; rfl
  rw [map_nsmul, e2, ← natCast_zsmul, ← mul_smul] at h4
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (m * m' ^ n) := hq.irreducible.coprime_iff_not_dvd.2 fun hd =>
    (hq.dvd_or_dvd hd).elim (fun h => h2 (Int.natCast_dvd_natCast.1 h)) fun h => h1 (hq.dvd_of_dvd_pow h)
  rw [← one_smul ℤ y, ← huv, add_smul, mul_smul, mul_smul v, h4, natCast_zsmul, h5]; simp

variable [IsLocalRing R] (ho : l.LiesOverPlace₃ s)
include ho
theorem unit_of {x : 𝓞 k} (hx : x ∉ w.asIdeal) : IsUnit (s x) := by
  obtain ⟨y, z, hz, h⟩ := w.isMaximal.exists_inv hx
  have : s y * s x = 1 - s z := by rw [← map_mul, ← map_one s, ← h, map_add]; ring
  exact isUnit_of_mul_isUnit_right (this ▸ isUnit_one_sub_self_of_mem_nonunits _ (ho z hz))
theorem KottwitzData.b_mem (K : KottwitzData s ι) (v : K.d.V) : K.Dv l.b v ∈ maximalIdeal R • (⊤ : Submodule R K.d.V) := by
  rw [Loc.b, K.key]
  exact add_mem (Submodule.smul_mem_smul (ho _ (b0_mem l)) trivial) (Submodule.smul_mem_smul (ho _ l.r_mem) trivial)
omit ho in
theorem sq_of (hI : I ≠ ⊤) (hm : maximalIdeal R * I = ⊥) : I * I = ⊥ :=
  le_bot_iff.1 (hm ▸ Ideal.mul_mono_left (le_maximalIdeal hI))
variable (hI : I * I = ⊥) (hm : maximalIdeal R * I = ⊥) (K : KottwitzData s ι) (K' : KottwitzData s ι')
include hI hm K
section
variable {T : Type} [CommRing T] [Algebra R T] {x : X.P T} (hx : P.map X (mq I T) x = 0)
include hx
omit ho in
theorem KottwitzData.kill {b : D.O} (hb : ∀ v, K.Dv b v ∈ maximalIdeal R • (⊤ : Submodule R K.d.V)) : orderActionOnPoints ι b x = 0 := by
  obtain ⟨ξ, rfl⟩ := (K.d.range T _ (IT_mul_self_eq_bot hI T) x).2 hx
  rw [orderActionOnPoints, tau_D (K.isD b), lTensor_eq_zero_of_mem_smul_top _ (smul_IT_eq_zero_of_mul_eq_bot hm T) _ hb, LinearMap.zero_apply, map_zero]
theorem KottwitzData.actP_b_eq_zero : orderActionOnPoints ι l.b x = 0 := K.kill hI hm hx (K.b_mem l ho)
theorem KottwitzData.p_smul_point_eq_zero : l.p • x = 0 := by
  rw [← orderActionOnPoints_natCast ι]
  refine K.kill hI hm hx fun v => ?_
  rw [map_natCast, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul R, ← map_natCast s]
  exact Submodule.smul_mem_smul (ho _ l.p_mem) trivial
theorem KottwitzData.actP_piPrime_eq_zero_of_notMem {c : D.Z} (hc : D.τ c ∉ w.asIdeal) (h : orderActionOnPoints ι (c * l.π' : D.Z) x = 0) : orderActionOnPoints ι l.π' x = 0 := by
  obtain ⟨ξ, rfl⟩ := (K.d.range T _ (IT_mul_self_eq_bot hI T) x).2 hx
  rw [orderActionOnPoints, tau_D (K.isD _), map_eq_zero_iff _ (K.d.inj _ _ _)] at h ⊢
  have := lTensor_eq_zero_of_mem_smul_top _ (smul_IT_eq_zero_of_mul_eq_bot hm T) (K.Dv (c * l.π' : D.Z) - s (D.τ c) • K.Dv l.π') fun v => by
    rw [LinearMap.sub_apply, K.key, LinearMap.smul_apply, add_sub_cancel_left]
    exact Submodule.smul_mem_smul (ho _ l.r_mem) trivial
  have := LinearMap.congr_fun this ξ
  rw [LinearMap.lTensor_sub, LinearMap.lTensor_smul, LinearMap.sub_apply, h, zero_sub, LinearMap.zero_apply,
    neg_eq_zero, LinearMap.smul_apply] at this
  exact (unit_of l ho hc).smul_eq_zero.1 this
theorem KottwitzData.vis (la : LocAlg) (h : orderActionOnPoints ι l.π' x = 0) (hv : l.HasTrivialConjComponent ι x) : x = 0 := by
  obtain ⟨n, m', -, hs, -, -, hpm, -⟩ := (la k D w l).2.2.2.2.2.2.2.2
  obtain ⟨m, j, h1, h2⟩ := hv
  rw [← SubmonoidClass.coe_pow] at h2
  have e : ∀ (z : D.Z) (y : X.P T),
      ((actHom ι (spm (algebraMap R T))).comp (Subring.center D.O).subtype) z y = orderActionOnPoints ι z y := fun _ _ => rfl
  exact eq_zero_of_coprime_torsion (M := X.P T) ((actHom ι (spm (algebraMap R T))).comp (Subring.center D.O).subtype) (n := j)
    l.prime hs hpm h1 ((e _ _).trans h) ((e _ _).trans h2) (K.p_smul_point_eq_zero l ho hI hm hx)
end
omit hI in
theorem KottwitzData.comm_b {c : Cor I ι ι'} {F : K.d.V →ₗ[R] K'.d.V} (hF : c.LiftsDifferential K.d K'.d F) (v : K.d.V) :
    F (K.Dv l.b v) = K'.Dv l.b (F v) := by
  have h1 := smul_kill hm (ho _ (b0_mem l)) (hF.comm (K.isD l.π') (K'.isD l.π') v)
  have h2 := smul_kill hm (ho _ l.r_mem) (hF.comm (K.isD l.b₀) (K'.isD l.b₀) v)
  rw [smul_sub, sub_eq_zero] at h1 h2
  rw [Loc.b, K.key, K'.key, map_add, map_smul, map_smul, map_sub F, map_smul, h1, smul_sub, h2, smul_sub]
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting Cl

section
variable {R : Type} [CommRing R] {g g' : ℕ} {O : Type} [Ring O] {I : Ideal R} {X X' : AbS R g}
  {ι : O →+* End X} {ι' : O →+* End X'}
theorem Cor.hom_ext (c : Cor I ι ι') (hI : I * I = ⊥) {Y : AbS R g'} {φ ψ : Hom X Y}
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (x' : X'.P T), c.IsLiftOfReducedImage x x' →
      Hom.app φ _ x = Hom.app ψ _ x) : φ = ψ := by
  apply Subtype.ext
  rw [← Hom.app_idPoint, ← Hom.app_idPoint]
  refine c.ext hI Y ⟨𝟙 _, Category.id_comp _⟩ _ _ fun E _ _ u hu x' hx => ?_
  rw [← Hom.app_res, ← Hom.app_res]; exact h E _ x' hx
theorem kl_of {T : Type} [CommRing T] [Algebra R T] (y : Sp T ⟶ Sp (R ⧸ I))
    (h : y ≫ spm (Ideal.Quotient.mk I) = spm (algebraMap R T)) : IdealKillsAlgebra I T := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  rw [← Spec.map_comp] at h
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  intro a ha
  have h2 : φ.hom (Ideal.Quotient.mk I a) = algebraMap R T a := DFunLike.congr_fun this a
  rw [← h2, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
theorem red_eq {X₀ : AbS (R ⧸ I) g} {ι₀ : O →+* End X₀} {gA : X₀.A ⟶ X.A} {m : X₀.A ⟶ X'.A}
    (H : IsBC (Ideal.Quotient.mk I) X X₀ gA) (e : ∀ b, Hom.m (End.h (ι₀ b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (hm : m ≫ X'.f = gA ≫ X.f) (c : Cor I ι ι')
    (hc : ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (x : X.P T) (x' : X'.P T),
      c.Θ T h x = x' ↔ ∃ x₀, x₀ ≫ gA = x.1 ∧ x₀ ≫ m = x'.1) (ψ : Hom X X') (z : O) :
    (∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (x : X.P T), Hom.app ψ _ x = c.Θ T h (orderActionOnPoints ι z x)) ↔
      gA ≫ Hom.m ψ = Hom.m (End.h (ι₀ z)) ≫ m := by
  constructor
  · intro h
    refine congrArg Subtype.val (UnitaryAlgebraSetting.pt_eq_of_affine X' (t := gA ≫ X.f) ⟨_, by rw [Category.assoc, Hom.over]⟩
      ⟨_, by rw [Category.assoc, hm, reassoc_of% e, Hom.over]⟩ fun T _ _ u hu => ?_)
    have hk : IdealKillsAlgebra I T := kl_of (u ≫ X₀.f) (by rw [Category.assoc, ← H.pb.w, hu])
    refine Eq.trans (Subtype.ext (Category.assoc _ _ _).symm)
      ((h T hk ⟨u ≫ gA, by rw [Category.assoc, hu]⟩).trans ((hc T hk _ _).2 ⟨u ≫ Hom.m (End.h (ι₀ z)), ?_, ?_⟩))
    · rw [Category.assoc, e]; exact (Category.assoc _ _ _).symm
    · exact Category.assoc _ _ _
  · intro h T _ _ hk x
    obtain ⟨x₀, h1, -⟩ := (hc T hk x _).1 rfl
    refine ((hc T hk _ _).2 ⟨x₀ ≫ Hom.m (End.h (ι₀ z)), ?_, ?_⟩).symm
    · rw [Category.assoc, e, ← Category.assoc, h1]; rfl
    · rw [Category.assoc, ← h, ← Category.assoc, h1]; rfl
theorem isog_act [IsNoetherianRing R] (io : IsogOf) (ι : O →+* End X) {b b' : O} {n : ℕ} (hn : 0 < n)
    (h : b' * b = n) : IsIsog (End.h (ι b)) :=
  (io R g X X (ι b) (ι b') n hn (show ι b' * ι b = n • (1 : End X) by rw [← map_mul, h, map_natCast, nsmul_one])).1
theorem IsIsog.epi {φ : Hom X X'} (h : IsIsog φ) : Epi (Hom.m φ) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact Flat.epi_of_flat_of_surjective _
theorem bilinear_class_eq_of_locallyIso {M N : X.A.Modules} (hM : Inv M) (hN : Inv N) (h : LocallyIsomorphicOnBase X M N) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x y : X.Pt t) : bil (cl M hM) x y = bil (cl N hN) x y := by
  rw [← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc ((locIso_iff _ hM hN).1 h) x y
theorem lift_inj {c : Cor I ι ι'} (hI : I * I = ⊥) (d : X.Lie) (d' : X'.Lie) (χ : Hom X X') {z : O}
    {Z : d.V →ₗ[R] d.V} (hZ : Lie.IsDifferentialOf d d (End.h (ι z)) Z)
    (hχ : ∀ (T : Type) [CommRing T] [Algebra R T] (h : IdealKillsAlgebra I T) (x : X.P T), Hom.app χ _ x = c.Θ T h (orderActionOnPoints ι z x))
    {T : Type} [CommRing T] [Algebra R T] (y : X.P T) (hy : P.map X (mq I T) y = 0) (h : Hom.app χ _ y = 0) :
    orderActionOnPoints ι z y = 0 := by
  obtain ⟨F, hF⟩ := c.exD d d'
  obtain ⟨F', hF'⟩ := c.symm.exD d' d
  obtain ⟨G, hG, -⟩ := lieD_holds R g g X X' d d' χ
  obtain ⟨ξ, rfl⟩ := (d.range T _ (IT_mul_self_eq_bot hI T) y).2 hy
  rw [tau_D hG, map_eq_zero_iff _ (d'.inj _ _ _)] at h
  have e1 := LinearMap.congr_fun (lTensor_eq_zero_of_mem_smul_top I (smul_IT_eq_zero_of_mul_eq_bot hI T) (G - F ∘ₗ Z) fun v =>
    sub_mem_smul_top_of_tangent_eq d' (by rw [← app_tangent_one_tmul hG, hχ _ (kl_ex I), orderActionOnPoints, app_tangent_one_tmul hZ, hF.one]; rfl)) ξ
  have e2 := LinearMap.congr_fun (lTensor_eq_zero_of_mem_smul_top I (smul_IT_eq_zero_of_mul_eq_bot hI T) (F' ∘ₗ F - LinearMap.id) fun v => hF.inv hF' v)
    (Z.lTensor _ ξ)
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, h, zero_sub, LinearMap.zero_apply, neg_eq_zero,
    LinearMap.lTensor_comp, LinearMap.comp_apply] at e1
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_comp, LinearMap.comp_apply, e1, map_zero,
    zero_sub, LinearMap.zero_apply, neg_eq_zero, LinearMap.lTensor_id, LinearMap.id_apply] at e2
  rw [orderActionOnPoints, tau_D hZ, e2, map_zero]
end
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
variable {R : Type} [CommRing R] {s : 𝓞 k →+* R} {I : Ideal R} {X X' : AbS R D.g}
  {ι : D.O →+* End X} {ι' : D.O →+* End X'}
theorem act_comm (ι : D.O →+* End X) (z : D.Z) (b : D.O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints ι z (orderActionOnPoints ι b x) = orderActionOnPoints ι b (orderActionOnPoints ι z x) := by
  rw [← orderActionOnPoints_mul, ← orderActionOnPoints_mul, Subring.mem_center_iff.1 z.2 b]
theorem hasTrivialConjComponent_act (z : D.Z) {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.Pt t} (h : l.HasTrivialConjComponent ι x) : l.HasTrivialConjComponent ι (orderActionOnPoints ι z x) := by
  obtain ⟨m, n, h1, h2⟩ := h
  exact ⟨m, n, h1, by rw [orderActionOnPoints, ← map_nsmul, ← orderActionOnPoints, ← orderActionOnPoints, ← act_comm, h2, orderActionOnPoints_zero_right]⟩
theorem hasTrivialConjComponent_app₂ {φ : Hom X X'} (o : IsOrderLinearHom ι ι' φ) {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.Pt t} (h : l.HasTrivialConjComponent ι x) :
    l.HasTrivialConjComponent ι' (Hom.app φ t x) := by
  obtain ⟨m, n, h1, h2⟩ := h
  exact ⟨m, n, h1, by rw [← map_nsmul, ← isOrderLinearHom_app o, h2, map_zero]⟩
theorem exists_n (la : LocAlg) : ∃ (b' : D.Z) (n : ℕ), 0 < n ∧ (b' : D.O) * l.b = n := by
  obtain ⟨n, m', hn, -, hn0, -⟩ := (la k D w l).2.2.2.2.2.2.2.2
  have : IsDomain D.Z := D.τ_inj.isDomain _
  have h1 : l.π' ≠ 0 := fun h => hn0 (by
    have := congrArg D.τ hn
    rw [h, mul_zero, map_zero, map_intCast] at this
    exact_mod_cast this.symm)
  have h2 : l.b₀ ≠ 0 := fun h => by
    have := l.b₀_val
    rw [h, map_zero, map_zero, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have h3 : IsAlgebraic ℤ l.b := (isAlgebraic_algHom_iff D.τ.toIntAlgHom D.τ_inj).1
    (Algebra.IsIntegral.isIntegral _).isAlgebraic
  obtain ⟨r, hr, z, hz⟩ := h3.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h2 h1))
  refine ⟨r * z, r.natAbs * r.natAbs, by positivity, ?_⟩
  have : (r * z * l.b : D.Z) = (r.natAbs * r.natAbs : ℕ) := by
    rw [mul_assoc, mul_comm z, ← hz, ← Int.cast_natCast, Int.natAbs_mul_self]; simp
  exact_mod_cast congrArg Subtype.val this
def IsDrinfeldHom (c : Cor I ι ι') (φ : Hom X X') : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T) (x' : X'.P T), c.IsLiftOfReducedImage x x' → Hom.app φ _ x = orderActionOnPoints ι' l.b x'
variable {l} {c : Cor I ι ι'} {φ : Hom X X'}
theorem IsDrinfeldHom.kl (h : IsDrinfeldHom l c φ) (T : Type) [CommRing T] [Algebra R T] (hk : IdealKillsAlgebra I T) (x : X.P T) :
    Hom.app φ _ x = c.Θ T hk (orderActionOnPoints ι l.b x) := by rw [h T x _ (Cor.lifts_theta_of_idealKillsAlgebra hk x), c.lin]
theorem IsDrinfeldHom.lin (h : IsDrinfeldHom l c φ) (hI : I * I = ⊥) : IsOrderLinearHom ι ι' φ := fun b =>
  c.hom_ext hI fun T _ _ x x' hx => by
    rw [Hom.comp_app, Hom.comp_app, h T x x' hx, h T _ _ (hx.act b)]; exact act_comm ι' _ _ _
theorem IsDrinfeldHom.red (h : IsDrinfeldHom l c φ) {T : Type} [CommRing T] [Algebra R T] (x : X.P T) :
    P.map X' (mq I T) (Hom.app φ _ x) = 0 ↔ P.map X (mq I T) (orderActionOnPoints ι l.b x) = 0 := by
  rw [← app_map, h.kl _ (kl_quot I T), map_eq_zero_iff _ (AddEquiv.injective _), act_map]
theorem tor_res {S S' : SmallScheme₄} {t : S ⟶ Sp R} {t' : S' ⟶ Sp R} (u : S' ⟶ S) (hu : u ≫ t = t') {x : X.Pt t}
    (h : l.Tor ι 1 x) : l.Tor ι 1 (Pt.res X u hu x) :=
  ⟨by rw [orderActionOnPoints, Hom.app_res, ← orderActionOnPoints, h.1, map_zero], by rw [← map_nsmul, h.2, map_zero]⟩
variable [IsLocalRing R]
theorem IsDrinfeldHom.ker (h : IsDrinfeldHom l c φ) (ho : l.LiesOverPlace₃ s) (hI : I * I = ⊥) (hm : maximalIdeal R * I = ⊥) (K' : KottwitzData s ι')
    (zv : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), l.Tor ι 1 x → Hom.app φ _ x = 0)
    {T : Type} [CommRing T] [Algebra R T] (y : X.P T) (hy : orderActionOnPoints ι l.b y = 0) :
    orderActionOnPoints ι' l.π' (Hom.app φ _ y) = 0 := by
  obtain ⟨a, z, ha, haz⟩ := exists_c l
  refine K'.actP_piPrime_eq_zero_of_notMem l ho hI hm ((h.red y).2 (by rw [hy, map_zero])) ha ?_
  rw [← isOrderLinearHom_app (h.lin hI)]
  have e1 : l.b₀ * (a * l.π') = a * l.b := by rw [Loc.b]; ring
  have e2 : (l.p : D.Z) * (a * l.π') = z * l.b := by rw [Loc.b]; linear_combination l.π' * haz
  refine zv T _ ⟨?_, ?_⟩
  · rw [pow_one, ← orderActionOnPoints_mul, ← Subring.coe_mul, e1, Subring.coe_mul, orderActionOnPoints_mul, hy, orderActionOnPoints_zero_right]
  · rw [pow_one, ← orderActionOnPoints_natCast ι, ← orderActionOnPoints_mul, ← SubringClass.coe_natCast (Subring.center D.O), ← Subring.coe_mul, e2,
      Subring.coe_mul, orderActionOnPoints_mul, hy, orderActionOnPoints_zero_right]
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting Cl

end UnitaryShimuraModels.DrinfeldHomomorphismPoints
namespace UnitaryShimuraModels
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting Cl DrinfeldHomomorphismPoints
theorem zLift_of_factor_of_clRigid (fa : Factor) (io : IsogOf) (cr : ClRigid) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) : IsoLiftsOfInvariantVanishes := by
  intro k _ _ D w l t R _ _ _ s I u u' u₀ u₀' gA gA' θ₀ ht ho hI' hm ko ko' ⟨H, e, L⟩ ⟨H', e', L'⟩ ⟨iso, ol, Lθ⟩ zv₀
  have hI := sq_of hI' hm
  obtain ⟨K⟩ := nonempty_kottwitzData ko
  obtain ⟨K'⟩ := nonempty_kottwitzData ko'
  obtain ⟨c, hc⟩ := exists_cor H H' e e' θ₀ ol
  obtain ⟨φ, hφ⟩ : ∃ φ, IsDrinfeldHom l c φ := c.drinfeld hI l.b fun T _ _ x hx => K'.actP_b_eq_zero l ho hI hm hx
  obtain ⟨φ', hφ'⟩ : ∃ φ, IsDrinfeldHom l c.symm φ := c.symm.drinfeld hI l.b fun T _ _ x hx => K.actP_b_eq_zero l ho hI hm hx
  have zv : ∀ (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T), l.Tor u.i 1 x → Hom.app φ _ x = 0 :=
    fun T _ _ x hx => c.ext hI u'.X x _ _ fun E _ _ v hv x' hx' => by
      obtain ⟨x₀, h1, h2⟩ := (hc _ _ _ _).1 hx'
      rw [map_zero, ← Hom.app_res, hφ E _ x' hx']
      exact zv₀ E _ x' x₀ (tor_res v hv hx) h1 h2
  obtain ⟨b', n, hn, hb⟩ := exists_n l la
  have hb2 : (l.b : D.O) * b' = n := by rw [← hb, Subring.mem_center_iff.1 b'.2]
  have hm0 : (Hom.m θ₀ ≫ gA') ≫ u'.X.f = gA ≫ u.X.f := by
    rw [Category.assoc, H'.pb.w, H.pb.w, ← Category.assoc, Hom.over]
  have red := red_eq H e hm0 c hc
  have ol1 := hφ.lin hI
  have mm : ∀ a b : D.O, Hom.m (End.h (u₀.i (a * b))) = Hom.m (End.h (u₀.i b)) ≫ Hom.m (End.h (u₀.i a)) :=
    fun a b => by rw [map_mul]; rfl
  obtain ⟨χ, hχ, -⟩ := fa R _ _ _ u.X u.X u'.X (u.i l.b) (Hom.comp φ (End.h (u.i l.π'))) (isog_act io u.i hn hb)
    fun T _ _ x hx => by rw [Hom.comp_app, isOrderLinearHom_app ol1]; exact hφ.ker ho hI hm K' zv x hx
  have hχ2 := (red χ l.π').2 (by
    have := DrinfeldHomomorphismPoints.IsIsog.epi (isog_act io u₀.i hn hb)
    rw [← cancel_epi (Hom.m (End.h (u₀.i l.b))), reassoc_of% e, ← Hom.comp_m, hχ, ← Category.assoc, ← mm]
    refine (red _ _).1 fun T _ _ hk x => ?_
    rw [Hom.comp_app, hφ.kl T hk, orderActionOnPoints_mul, act_comm])
  let φ₂ : Hom u.X u'.X := Hom.comp φ (End.h (u.i b'))
  have a2 : ∀ {S : SmallScheme₄} (t : S ⟶ Sp R) x, Hom.app φ₂ t x = Hom.app φ t (orderActionOnPoints u.i b' x) := fun t x => Hom.comp_app _ _ _ _
  have oz : ∀ z : D.Z, IsOrderLinearHom u.i u.i (End.h (u.i z)) := fun z b =>
    show u.i z * u.i b = u.i b * u.i z by rw [← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2 b]
  have r2 : gA ≫ Hom.m φ₂ = Hom.m (End.h (u₀.i n)) ≫ Hom.m θ₀ ≫ gA' := (red _ _).1 fun T _ _ hk x => by
    rw [a2, hφ.kl T hk, ← orderActionOnPoints_mul, hb2]
  have s1 : SameCl u.X (tp (pb (Hom.m (End.h (u.i n))) u.L) 1) (tp u.L (n * n)) := by
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ u.inv u.inv]
    intro T t x y
    rw [one_smul, ← orderActionOnPoints, ← orderActionOnPoints, orderActionOnPoints_natCast, orderActionOnPoints_natCast, bil_nsmul_left, bil_nsmul_right, mul_smul]
  have s2 : SameCl u.X (pb (Hom.m φ₂) u'.L) (pb (Hom.m (End.h (u.i n))) u.L) := by
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI'
    refine (cr R _ _ _ u.X u₀.X gA _ _ H (invertible_pullback _ u'.inv) (invertible_pullback _ u.inv)).2.1 inferInstance inferInstance this
      Ideal.Quotient.mk_surjective ?_
    rw [sameCl_iff (invertible_pullback _ (invertible_pullback _ u'.inv)) (invertible_pullback _ (invertible_pullback _ u.inv))]
    intro T t x y
    rw [cl_pullback₂ _ (invertible_pullback _ u'.inv), cl_pullback₂ _ (invertible_pullback _ u.inv), cl_pullback₂ _ u'.inv, cl_pullback₂ _ u.inv, picPullback_comp, picPullback_comp, r2, ← e,
      ← picPullback_comp, ← picPullback_comp, ← picPullback_comp, bil_picPullback_eq_bil_app, bil_picPullback_eq_bil_app, bil_picPullback_eq_bil_app, ← cl_pullback₂ _ u'.inv (invertible_pullback _ u'.inv),
      ← cl_pullback₂ _ u.inv (invertible_pullback _ u.inv), bilinear_class_eq_of_locallyIso _ u₀'.inv L', bilinear_class_eq_of_locallyIso _ u₀.inv L, ← bil_picPullback_eq_bil_app,
      ← cl_pullback₂ _ u₀'.inv (invertible_pullback _ u₀'.inv), bilinear_class_eq_of_locallyIso _ u₀.inv Lθ]
  obtain ⟨θ, hθ, hθ2⟩ := f0 k D w l t R u u u' (u.i n) φ₂ (n * n) 1 ht (by positivity) one_pos
    (fun b => show u.i n * u.i b = u.i b * u.i n by rw [← map_mul, ← map_mul, Nat.cast_comm])
    (HeckeRelationCalculus.oLinear_comp (oz b') ol1)
    ⟨Hom.id _, n, hn, show 1 * u.i n = n • (1 : End u.X) by rw [one_mul, map_natCast, nsmul_one]⟩
    ⟨Hom.comp (End.h (u.i b')) φ', n * n, by positivity, c.hom_ext hI fun T _ _ x x' hx => by
      rw [Hom.comp_app, Hom.comp_app, a2, hφ T _ _ (hx.act _), hφ' T _ _ ((hx.act _).act _).symm, ← orderActionOnPoints, ← orderActionOnPoints_mul,
        hb, ← orderActionOnPoints_mul _ _ (b' : D.O), hb2, orderActionOnPoints_natCast, orderActionOnPoints_natCast, Hom.app_nsmul_id, mul_smul]⟩
    s1 (by
      rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ u.inv u.inv] at s1
      rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ u'.inv u.inv]
      rw [sameCl_iff (invertible_pullback _ u'.inv) (invertible_pullback _ u.inv)] at s2
      intro T t x y
      rw [← s1, ← bil_picPullback_eq_bil_app, ← bil_picPullback_eq_bil_app]; exact congrArg _ (s2 T t x y))
    (fun T _ _ x hx => by
      rw [a2, ← orderActionOnPoints, ← hb2, orderActionOnPoints_mul]
      have hy := hasTrivialConjComponent_act l b' hx
      generalize orderActionOnPoints u.i b' x = y at hy
      refine ⟨fun h => K'.vis l ho hI hm ((hφ.red y).2 (by rw [h, map_zero])) la (hφ.ker ho hI hm K' zv y h)
        (hasTrivialConjComponent_app₂ l ol1 hy), fun h => ?_⟩
      have h1 := (hφ.red y).1 (by rw [h, map_zero])
      refine K.vis l ho hI hm h1 la (lift_inj hI K.d K'.d χ (K.isD _) hχ2 _ h1 ?_) (hasTrivialConjComponent_act l _ hy)
      rw [orderActionOnPoints, ← Hom.comp_app, hχ, Hom.comp_app, isOrderLinearHom_app ol1, h, orderActionOnPoints_zero_right])
  refine ⟨θ, hθ, ?_⟩
  have := DrinfeldHomomorphismPoints.IsIsog.epi (isog_act io u₀.i hn (one_mul (n : D.O)))
  rw [← cancel_epi (Hom.m (End.h (u₀.i n))), reassoc_of% e, ← r2, ← hθ2]; rfl
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

section
variable {R : Type} [CommRing R] {g : ℕ} (X : AbS R g)
theorem lift_local {T₂ T : Type} [CommRing T₂] [Algebra R T₂] [CommRing T] [Algebra R T] [IsLocalRing T]
    (p : T₂ →ₐ[R] T) (hp : Function.Surjective p) (hk : RingHom.ker p * RingHom.ker p = ⊥) (x : X.P T) :
    ∃ y, P.map X p y = x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x.1 (closedPoint T))) isOpen_univ
  change X.A.Opens at U
  have hr : Set.range x.1 ⊆ Set.range U.ι := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ((specializes_closedPoint q).map x.1.continuous).mem_open U.2 hx
  have : IsAffine U := hU
  have := X.bundle.smooth
  let e := RingHom.quotientKerEquivOfSurjective (f := p.toRingHom) hp
  have he : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker p.toRingHom)) = p.toRingHom := RingHom.ext fun _ => rfl
  have hee : spm e.toRingHom ≫ spm e.symm.toRingHom = 𝟙 _ := by
    rw [← AbS.specMap_comp₂₈, ← specMap_id₁₀]; congr 1; exact RingHom.ext e.apply_symm_apply
  obtain ⟨y, hy1, hy2⟩ := Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine (U.ι ≫ X.f) (RingHom.ker p.toRingHom)
    ⟨2, by rw [sq]; exact hk⟩ (spm (algebraMap R T₂)) (spm e.symm.toRingHom ≫ IsOpenImmersion.lift U.ι x.1 hr) (by
      rw [Category.assoc, IsOpenImmersion.lift_fac_assoc, x.2, ← AbS.specMap_comp₂₈, ← AbS.specMap_comp₂₈]
      exact congrArg spm (RingHom.ext fun r => (RingEquiv.symm_apply_eq e).2 (p.commutes r).symm))
  refine ⟨⟨y ≫ U.ι, by rw [Category.assoc, hy1]⟩, Subtype.ext ?_⟩
  rw [map_val, ← he, AbS.specMap_comp₂₈, Category.assoc, reassoc_of% hy2, reassoc_of% hee, IsOpenImmersion.lift_fac]
instance : Module.Flat R (Ex R R) := Module.Flat.of_linearEquiv (N := Ex R R) (M := R × R)
  { toFun := fun x => (x.a, x.m)
    invFun := fun x => ⟨x.1, x.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => by ext <;> simp
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
variable {R : Type} [CommRing R] [IsLocalRing R] {s : 𝓞 k →+* R} {I : Ideal R} {X X' : AbS R D.g}
  {ι : D.O →+* End X} {ι' : D.O →+* End X'} {c : Cor I ι ι'} {φ : Hom X X'}
theorem strict_core (hφ : IsDrinfeldHom l c φ) (ho : l.LiesOverPlace₃ s) (hI : I * I = ⊥) (hm : maximalIdeal R * I = ⊥) (K : KottwitzData s ι)
    (K' : KottwitzData s ι') {T T' : Type} [CommRing T] [Algebra R T] [IsLocalRing T] [Module.Flat R T] [CommRing T']
    [Algebra R T'] (x : X.P T) (hx : orderActionOnPoints ι l.b x = 0) (e : T →ₐ[R] R) (he : P.map X e x = 0) (h : T →ₐ[R] T')
    (h₂ : Ex R R →ₐ[R] T') (hs : ∀ t, ∃ r, h₂ ⟨e t, r⟩ = h t) (ξ : I ⊗[R] (T ⊗[R] K'.d.V))
    (hξ : sg K'.d T hI ξ = Hom.app φ _ x) :
    ∃ (T₂ : Type) (_ : CommRing T₂) (_ : Algebra R T₂) (p₁ : T₂ →ₐ[R] T) (p₂ : T₂ →ₐ[R] Ex R R)
      (δ : I ⊗[R] (T₂ ⊗[R] K'.d.V)), h.comp p₁ = h₂.comp p₂ ∧ (p₁.toLinearMap.rTensor _).lTensor I δ = ξ ∧
      (p₂.toLinearMap.rTensor _).lTensor I δ = 0 := by
  let T₂ : Subalgebra R (T × Ex R R) :=
    AlgHom.equalizer (e.comp (AlgHom.fst R _ _)) ((Ex.fst R R R).comp (AlgHom.snd R _ _)) ⊓
      AlgHom.equalizer (h.comp (AlgHom.fst R _ _)) (h₂.comp (AlgHom.snd R _ _))
  let p₁ : T₂ →ₐ[R] T := (AlgHom.fst R _ _).comp T₂.val
  let p₂ : T₂ →ₐ[R] Ex R R := (AlgHom.snd R _ _).comp T₂.val
  have e1 : e.comp p₁ = (Ex.fst R R R).comp p₂ := AlgHom.ext fun q => q.2.1
  have e2 : h.comp p₁ = h₂.comp p₂ := AlgHom.ext fun q => q.2.2
  have hp : Function.Surjective p₁ := fun t => by
    obtain ⟨r, hr⟩ := hs t
    exact ⟨⟨(t, ⟨e t, r⟩), rfl, hr.symm⟩, rfl⟩
  have hJ : ∀ q ∈ RingHom.ker p₁, p₂ q ∈ Ex.J R R := fun q hq => by
    have := AlgHom.congr_fun e1 q
    rw [AlgHom.comp_apply, (RingHom.mem_ker).1 hq, map_zero] at this
    exact this.symm
  have hk : RingHom.ker p₁ * RingHom.ker p₁ = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have h1 : p₁ (a * b) = 0 := by rw [map_mul, (RingHom.mem_ker).1 ha, zero_mul]
    have h2 : p₂ (a * b) = 0 := by
      rw [map_mul, ← Ideal.mem_bot, ← Ex.J_sq]; exact Ideal.mul_mem_mul (hJ a ha) (hJ b hb)
    exact Subtype.ext (Prod.ext h1 h2)
  clear_value p₁ p₂
  clear_value T₂
  obtain ⟨y, rfl⟩ := lift_local X p₁ hp hk x
  obtain ⟨F, hF⟩ := c.exD K.d K'.d
  obtain ⟨η, hη⟩ := (K.d.range T₂ _ hk (orderActionOnPoints ι l.b y)).2
    ((map_mk_iff p₁ hp _ (fun _ => Iff.rfl) _).2 (by rw [← act_map, hx]))
  obtain ⟨ζ, hζ⟩ := (K.d.range _ _ Ex.J_sq (P.map X p₂ y)).2
    (by rw [map_J_iff, map_map, ← e1, ← map_map, he])
  have l1 := hF.lf hk η
  rw [hη] at l1
  obtain ⟨δ, hδ⟩ := exists_sg_eq_of_map_mq_eq_zero K'.d T₂ hI (Hom.app φ _ y - K'.d.τ T₂ _ hk (F.lTensor _ η)) (by
    rw [map_sub, ← l1, ← app_map, hφ.kl _ (kl_quot I _), act_map, sub_self])
  refine ⟨T₂, inferInstance, inferInstance, p₁, p₂, δ, e2, lie_tensor_point_injective_of_flat K'.d T hI ?_, lie_tensor_point_injective_of_flat K'.d _ hI ?_⟩
  · rw [← map_sg_eq_sg_lTensor, hδ, hξ, map_sub, app_map, tau_nat K'.d p₁ hk (J' := ⊥) (by simp) 0 fun a => a.2]
    simp
  · let f := rs p₂ _ _ hJ
    have e3 : f.rTensor _ η = (K.Dv l.b).lTensor _ ζ := K.d.inj _ _ Ex.J_sq (by
      rw [← tau_nat K.d p₂ hk Ex.J_sq f fun _ => rfl, hη, ← tau_D (K.isD _), hζ]
      exact (app_map (End.h (ι l.b)) p₂ y).symm)
    have e4 : F ∘ₗ K.Dv l.b = K'.Dv l.b ∘ₗ F := LinearMap.ext fun v => K.comm_b l ho hm K' hF v
    have e5 := (hφ _ _ _ (hF.lf Ex.J_sq ζ)).trans (tau_D (K'.isD _) _ _)
    rw [hζ, app_map φ p₂ y] at e5
    rw [← map_sg_eq_sg_lTensor K'.d hI p₂, hδ, map_zero (sg _ _ _), map_sub (P.map X' p₂), e5,
      tau_nat K'.d p₂ hk Ex.J_sq f fun _ => rfl, sub_eq_zero]
    congr 1
    rw [
      ← LinearMap.comp_apply (f.rTensor _), LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, e3, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, e4]

section ev
omit [IsLocalRing R]
variable {κ : Type} [Field κ] [Algebra R κ] {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module κ W]
  (E : κ ⊗[R] V →ₗ[κ] W) {T T' S S' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
  [CommRing S] [Algebra R S] [Algebra κ S] [IsScalarTower R κ S]
  [CommRing S'] [Algebra R S'] [Algebra κ S'] [IsScalarTower R κ S']
def tensorBaseChangeEvaluation (h : T →ₐ[R] S) : κ ⊗[R] (T ⊗[R] V) →ₗ[κ] S ⊗[κ] W :=
  TensorProduct.map (h.toLinearMap.liftBaseChange κ) E ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange R κ T V).toLinearMap
theorem tensorEval_tmul (h : T →ₐ[R] S) (a : κ) (t : T) (v : V) :
    tensorBaseChangeEvaluation E h (a ⊗ₜ (t ⊗ₜ v)) = (a • h t) ⊗ₜ E (1 ⊗ₜ v) := rfl
theorem tensorEval_comp (h : T' →ₐ[R] S) (f : T →ₐ[R] T') (η) :
    tensorBaseChangeEvaluation E (h.comp f) η = tensorBaseChangeEvaluation E h ((f.toLinearMap.rTensor V).lTensor κ η) := by
  induction η using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht a t v => rfl
theorem tensorEval_naturality (h : T →ₐ[R] S) (u : S →ₐ[κ] S') (η) :
    tensorBaseChangeEvaluation E ((u.restrictScalars R).comp h) η = u.toLinearMap.rTensor W (tensorBaseChangeEvaluation E h η) := by
  induction η using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht a t v => simp [tensorEval_tmul]
theorem tensorEval_lTensor (h : T →ₐ[R] S) (B : V →ₗ[R] V) (B' : W →ₗ[κ] W) (hB : ∀ v, E (1 ⊗ₜ B v) = B' (E (1 ⊗ₜ v))) (η) :
    tensorBaseChangeEvaluation E h ((B.lTensor T).lTensor κ η) = B'.lTensor S (tensorBaseChangeEvaluation E h η) := by
  induction η using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | ht a t v => simp [tensorEval_tmul, hB]
theorem tensorEval_includeRight_injective (hE : Function.Injective E) :
    Function.Injective (tensorBaseChangeEvaluation E (Algebra.TensorProduct.includeRight : T →ₐ[R] κ ⊗[R] T)) := by
  have : (Algebra.TensorProduct.includeRight : T →ₐ[R] κ ⊗[R] T).toLinearMap.liftBaseChange κ = LinearMap.id := by
    ext t; simp
  rw [tensorBaseChangeEvaluation, this]
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := κ ⊗[R] T) E hE).comp (LinearEquiv.injective _)
theorem rTensor_lTensor_comm_apply {A A' M M' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (f : A →ₗ[R] A') (f' : M →ₗ[R] M') (ξ : A ⊗[R] M) :
    f.rTensor M' (f'.lTensor A ξ) = f'.lTensor A' (f.rTensor M ξ) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
end ev
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
variable {R : Type} [CommRing R] [IsLocalRing R] {s : 𝓞 k →+* R} {I : Ideal R} {X X' : AbS R D.g}
  {ι : D.O →+* End X} {ι' : D.O →+* End X'} {c : Cor I ι ι'} {φ : Hom X X'}
  {κ : Type} [Field κ] [Algebra R κ] {Y : AbS κ D.g} {j : D.O →+* End Y} {gv : Y.A ⟶ X.A}
  (H : IsBC (algebraMap R κ) X Y gv) (eb : ∀ b, Hom.m (End.h (j b)) ≫ gv = gv ≫ Hom.m (End.h (ι b)))
section
omit [IsLocalRing R]
variable {S : Type} [CommRing S] [Algebra R S] [Algebra κ S] [IsScalarTower R κ S]
include eb
theorem baseChange_point_act (b : D.O) (y : Y.P S) : bc H S (orderActionOnPoints j b y) = orderActionOnPoints ι b (bc H S y) :=
  Subtype.ext ((Category.assoc _ _ _).trans (((congrArg (y.1 ≫ ·) (eb b))).trans (Category.assoc _ _ _).symm))
theorem torsion_baseChange_point {y : Y.P S} (h : l.Tor j 1 y) : l.Tor ι 1 (bc H S y) :=
  ⟨by rw [← baseChange_point_act H eb, h.1, map_zero], by rw [← map_nsmul, h.2, map_zero]⟩
theorem tor_bc' {y : Y.P S} (h : l.Tor ι 1 (bc H S y)) : l.Tor j 1 y :=
  ⟨(baseChangePoint_bijective H S).1 (by rw [baseChange_point_act H eb, h.1, map_zero]), (baseChangePoint_bijective H S).1 (by rw [map_nsmul, h.2, map_zero])⟩
omit eb
theorem tor_map {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T') {x : X.P T}
    (h : l.Tor ι 1 x) : l.Tor ι 1 (P.map X u x) := tor_res _ _ h
theorem tor_b {T : Type} [CommRing T] [Algebra R T] {x : X.P T} (h : l.Tor ι 1 x) : orderActionOnPoints ι l.b x = 0 := by
  rw [Loc.b, mul_comm, Subring.coe_mul, orderActionOnPoints_mul, ← pow_one (l.b₀ : D.O), h.1, orderActionOnPoints_zero_right]
theorem tor_add {T : Type} [CommRing T] [Algebra R T] {x y : X.P T} (h : l.Tor ι 1 x) (h' : l.Tor ι 1 y) :
    l.Tor ι 1 (x + y) := ⟨by rw [orderActionOnPoints, map_add, ← orderActionOnPoints, ← orderActionOnPoints, h.1, h'.1, add_zero], by
      rw [smul_add, h.2, h'.2, add_zero]⟩
theorem tor_act {T : Type} [CommRing T] [Algebra R T] {x : X.P T} (h : l.Tor ι 1 x) (b : D.O) :
    l.Tor ι 1 (orderActionOnPoints ι b x) := ⟨by
      rw [pow_one, act_comm, ← pow_one (l.b₀ : D.O), h.1, orderActionOnPoints_zero_right], by
      rw [orderActionOnPoints, ← map_nsmul, h.2, map_zero]⟩
variable (R κ) in
abbrev compositeAlgebra (S : Type) [CommRing S] [Algebra κ S] : Algebra R S :=
  ((algebraMap κ S).comp (algebraMap R κ)).toAlgebra
variable (R κ) in
theorem compositeAlgebra_isScalarTower (S : Type) [CommRing S] [Algebra κ S] :
    @IsScalarTower R κ S _ _ (compositeAlgebra R κ S).toSMul := letI := compositeAlgebra R κ S; IsScalarTower.of_algebraMap_eq fun _ => rfl
include H eb in
theorem exists_E (hI : IdealKillsAlgebra I κ) (K : KottwitzData s ι) (K' : KottwitzData s ι') (c : Cor I ι ι') (d : Y.Lie) (Dv : D.O →+* Module.End κ d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (j b)) (Dv b)) : ∃ E : κ ⊗[R] K'.d.V →ₗ[κ] d.V, Function.Injective E ∧
      ∀ b v, E (1 ⊗ₜ K'.Dv b v) = Dv b (E (1 ⊗ₜ v)) := by
  obtain ⟨F, hF⟩ := c.exD K.d K'.d
  obtain ⟨F', hF'⟩ := c.symm.exD K'.d K.d
  obtain ⟨e, he⟩ := lieBC_holds R κ _ X Y gv H K.d d
  have kl : ∀ r ∈ I, ∀ m : κ, r • m = 0 := fun r hr m => by rw [Algebra.smul_def, hI r hr, zero_mul]
  have h1 : ∀ v, bc H _ (tS d κ (1 ⊗ₜ e (1 ⊗ₜ v))) = tS K.d κ (1 ⊗ₜ v) := fun v =>
    Subtype.ext (he (Ex κ κ) _ Ex.J_sq _ v)
  have h2 : ∀ b v, e (1 ⊗ₜ K.Dv b v) = Dv b (e (1 ⊗ₜ v)) := fun b v =>
    (TensorProduct.lid κ _).symm.injective (tangentPoint_injective d κ ((baseChangePoint_bijective H _).1 (by
      rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, h1, ← app_tangent_one_tmul (hD b), ← app_tangent_one_tmul (K.isD b), ← h1]
      exact (baseChange_point_act H eb b _).symm)))
  refine ⟨e.toLinearMap ∘ₗ F'.baseChange κ, e.injective.comp fun x y hxy => ?_, fun b v => ?_⟩
  · have := lTensor_eq_zero_of_mem_smul_top I kl (F ∘ₗ F' - LinearMap.id) fun v => hF'.inv (c := c.symm) hF v
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_comp, LinearMap.lTensor_id] at this
    have h3 : ∀ x, F.lTensor κ (F'.lTensor κ x) = x := fun x => sub_eq_zero.1 (LinearMap.congr_fun this x)
    rw [← h3 x, ← h3 y]; exact congrArg _ hxy
  · have := LinearMap.congr_fun (lTensor_eq_zero_of_mem_smul_top I kl (F' ∘ₗ K'.Dv b - K.Dv b ∘ₗ F') fun v =>
      hF'.comm (K'.isD b) (K.isD b) v) (1 ⊗ₜ v)
    rw [LinearMap.lTensor_tmul, LinearMap.sub_apply, TensorProduct.tmul_sub, LinearMap.zero_apply, sub_eq_zero] at this
    exact (congrArg e this).trans (h2 b _)
end

structure UniversalTorsionPoint (l : Loc D w) (ι : D.O →+* End X) : Type 1 where
  T : Type
  [cr : CommRing T]
  [alg : Algebra R T]
  [fl : Module.Flat R T]
  x : X.P T
  ex : ∀ (S : Type) [CommRing S] [Algebra R S] (y : X.P S), l.Tor ι 1 y ↔ ∃ h : T →ₐ[R] S, P.map X h x = y
  un : ∀ (S : Type) [CommRing S] [Algebra R S] (h h' : T →ₐ[R] S), P.map X h x = P.map X h' x → h = h'
attribute [instance] UniversalTorsionPoint.cr UniversalTorsionPoint.alg UniversalTorsionPoint.fl
theorem nonempty_complexUniformisation_of_noetherian (oc : OrdCalc) [IsNoetherianRing R] (l : Loc D w) (ι : D.O →+* End X) : Nonempty (UniversalTorsionPoint l ι) := by
  obtain ⟨T, _, _, x, _, _, _, h⟩ := (oc k D w l).2.1 1 R X ι
  exact ⟨⟨T, x, fun S _ _ y => (h S y).1, fun S _ _ => (h S 0).2⟩⟩
omit [IsLocalRing R] in
theorem UniversalTorsionPoint.tor (U : UniversalTorsionPoint l ι) : l.Tor ι 1 U.x := (U.ex _ _).2 ⟨AlgHom.id _ _, map_id _⟩

include H eb in
theorem exists_z (hρ : Function.Surjective (algebraMap R κ)) (hI' : I ≠ ⊤) (hφ : IsDrinfeldHom l c φ) (ho : l.LiesOverPlace₃ s)
    (hI : I * I = ⊥) (hm : maximalIdeal R * I = ⊥) (K : KottwitzData s ι) (K' : KottwitzData s ι') (U : UniversalTorsionPoint l ι) (d : Y.Lie)
    (Dv : D.O →+* Module.End κ d.V) (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (j b)) (Dv b)) :
    ∃ (E : κ ⊗[R] K'.d.V →ₗ[κ] d.V) (z : (I →ₗ[R] κ) → TorsionToLieAdditiveMap l j d Dv), Function.Injective E ∧
      ∀ (lam : I →ₗ[R] κ) (T S : Type) [CommRing T] [Algebra R T] [Module.Flat R T] [CommRing S] [Algebra R S]
        [Algebra κ S] [IsScalarTower R κ S] (h : T →ₐ[R] S) (x : X.P T) (y : Y.P S) (ξ : I ⊗[R] (T ⊗[R] K'.d.V)),
        l.Tor ι 1 x → bc H S y = P.map X h x → sg K'.d T hI ξ = Hom.app φ _ x →
        (z lam).z S y = tensorBaseChangeEvaluation E h (lam.rTensor _ ξ) := by
  classical
  have hker : RingHom.ker (algebraMap R κ) = maximalIdeal R :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hρ)
  have hk : IdealKillsAlgebra I κ := fun a ha => (RingHom.mem_ker).1 (hker ▸ le_maximalIdeal hI' ha)
  obtain ⟨E, hE, hEl⟩ := exists_E H eb hk K K' c d Dv hD
  have hx : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), l.Tor ι 1 x →
      ∃ ξ, sg K'.d T hI ξ = Hom.app φ _ x := fun T _ _ x h =>
    exists_sg_eq_of_map_mq_eq_zero K'.d T hI _ ((hφ.red x).2 (by rw [tor_b h, map_zero]))
  obtain ⟨ξ₀, h₀⟩ := hx _ _ U.tor
  have A : ∀ (lam : I →ₗ[R] κ) (S : Type) [CommRing S] [Algebra κ S] (y : Y.P S), ∃ z : S ⊗[κ] d.V,
      ∀ [Algebra R S] [IsScalarTower R κ S] (T : Type) [CommRing T] [Algebra R T] [Module.Flat R T]
        (h : T →ₐ[R] S) (x : X.P T) (ξ : I ⊗[R] (T ⊗[R] K'.d.V)),
        l.Tor ι 1 x → bc H S y = P.map X h x → sg K'.d T hI ξ = Hom.app φ _ x →
        z = tensorBaseChangeEvaluation E h (lam.rTensor _ ξ) := fun lam S _ _ y => by
    refine ⟨letI := compositeAlgebra R κ S; haveI := compositeAlgebra_isScalarTower R κ S;
      if h : ∃ h : U.T →ₐ[R] S, P.map X h U.x = bc H S y then tensorBaseChangeEvaluation E h.choose (lam.rTensor _ ξ₀) else 0, ?_⟩
    intro i1 i2 T _ _ _ h x ξ h1 h2 h3
    obtain rfl : i1 = compositeAlgebra R κ S := Algebra.algebra_ext _ _ fun r => IsScalarTower.algebraMap_apply R κ S r
    letI := compositeAlgebra R κ S
    obtain ⟨f, rfl⟩ := (U.ex T x).1 h1
    have h4 : ∃ h : U.T →ₐ[R] S, P.map X h U.x = bc H S y := ⟨h.comp f, by rw [h2, map_map]⟩
    rw [dif_pos h4, U.un S _ (h.comp f) (h4.choose_spec.trans (by rw [h2, map_map])), tensorEval_comp, ← rTensor_lTensor_comm_apply,
      lie_tensor_point_injective_of_flat K'.d T hI (a₁ := ξ) (a₂ := (f.toLinearMap.rTensor _).lTensor I ξ₀) (by rw [h3, app_map, ← h₀, map_sg_eq_sg_lTensor])]
  choose z hz using A
  refine ⟨E, fun lam => ⟨z lam, ?_, ?_, ?_, ?_⟩, hE, fun lam T S _ _ _ _ _ _ _ h x y ξ => hz lam S y T h x ξ⟩
  · intro S _ _ y y' t t'
    letI := compositeAlgebra R κ S; haveI := compositeAlgebra_isScalarTower R κ S
    obtain ⟨h, hh⟩ := (U.ex S _).1 (torsion_baseChange_point H eb t)
    obtain ⟨h', hh'⟩ := (U.ex S _).1 (torsion_baseChange_point H eb t')
    let f := Algebra.TensorProduct.lift h h' fun _ _ => Commute.all _ _
    have t1 := tor_map (Algebra.TensorProduct.includeLeft : U.T →ₐ[R] U.T ⊗[R] U.T) U.tor
    have t2 := tor_map (Algebra.TensorProduct.includeRight : U.T →ₐ[R] U.T ⊗[R] U.T) U.tor
    obtain ⟨ξ, hξ⟩ := hx _ _ t1
    obtain ⟨ξ', hξ'⟩ := hx _ _ t2
    have e1 : bc H S y = P.map X f (P.map X Algebra.TensorProduct.includeLeft U.x) := by
      rw [map_map, Algebra.TensorProduct.lift_comp_includeLeft, hh]
    have e2 : bc H S y' = P.map X f (P.map X Algebra.TensorProduct.includeRight U.x) := by
      rw [map_map, Algebra.TensorProduct.lift_comp_includeRight', hh']
    rw [hz lam S y _ f _ ξ t1 e1 hξ, hz lam S y' _ f _ ξ' t2 e2 hξ', hz lam S (y + y') _ f _ (ξ + ξ') (tor_add t1 t2)
      (by rw [map_add, map_add, e1, e2]) (by rw [map_add, map_add, hξ, hξ']), map_add, map_add]
  · intro S S' _ _ _ _ u y t
    letI := compositeAlgebra R κ S; haveI := compositeAlgebra_isScalarTower R κ S; letI := compositeAlgebra R κ S'; haveI := compositeAlgebra_isScalarTower R κ S'
    obtain ⟨h, hh⟩ := (U.ex S _).1 (torsion_baseChange_point H eb t)
    rw [hz lam S y _ h _ ξ₀ U.tor hh.symm h₀, ← tensorEval_naturality]
    exact hz lam S' _ _ _ _ ξ₀ U.tor (by rw [← map_map, hh]; exact baseChangePoint_map H _ _ _ rfl _) h₀
  · intro S _ _ b y t
    letI := compositeAlgebra R κ S; haveI := compositeAlgebra_isScalarTower R κ S
    obtain ⟨h, hh⟩ := (U.ex S _).1 (torsion_baseChange_point H eb t)
    rw [hz lam S y _ h _ ξ₀ U.tor hh.symm h₀, ← tensorEval_lTensor E h _ _ (hEl b), ← rTensor_lTensor_comm_apply]
    exact hz lam S _ _ _ _ _ (tor_act U.tor b) (by rw [baseChange_point_act H eb, ← hh, act_map])
      (by rw [← app_lie_tensor_point (hI := hI) (h := K'.isD b), h₀, isOrderLinearHom_app (hφ.lin hI)])
  · intro y t hy
    obtain ⟨h, hh⟩ := (U.ex (DualNumber κ) _).1 (torsion_baseChange_point H eb t)
    obtain ⟨e, he⟩ := (U.ex R 0).1 ⟨orderActionOnPoints_zero_right _ _, smul_zero _⟩
    let q := (TrivSqZeroExt.fstHom R κ κ).comp h
    have hq : (Algebra.ofId R κ).comp e = q := U.un _ _ _ (by
      rw [← map_map, ← map_map, he, hh, map_zero, ← baseChangePoint_map H _ _ (TrivSqZeroExt.fstHom κ κ κ) rfl, hy, map_zero])
    have hq' : ∀ a, algebraMap R κ (e a) = (h a).fst := fun a => AlgHom.congr_fun hq a
    have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
    let T := Localization.AtPrime (RingHom.ker q)
    have u1 : ∀ a : (RingHom.ker q).primeCompl, IsUnit (h a) := fun a =>
      TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit a.2)
    have u2 : ∀ a : (RingHom.ker q).primeCompl, IsUnit (e a) := fun a => by
      rw [← notMem_maximalIdeal, ← hker, RingHom.mem_ker, hq']; exact a.2
    let hT : T →ₐ[R] DualNumber κ := IsLocalization.liftAlgHom u1
    let eT : T →ₐ[R] R := IsLocalization.liftAlgHom u2
    let f := IsScalarTower.toAlgHom R U.T T
    have f1 : hT.comp f = h := AlgHom.ext fun a => IsLocalization.lift_eq u1 a
    have f2 : eT.comp f = e := AlgHom.ext fun a => IsLocalization.lift_eq u2 a
    have : Module.Flat R T := Module.Flat.trans R U.T T
    have f3 : (Algebra.ofId R κ).comp eT = (TrivSqZeroExt.fstHom R κ κ).comp hT :=
      AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (RingHom.ker q).primeCompl (RingHom.ext fun a => by
        have a1 := AlgHom.congr_fun f1 a
        have a2 := AlgHom.congr_fun f2 a
        exact (congrArg (algebraMap R κ) a2).trans ((hq' a).trans (congrArg TrivSqZeroExt.fst a1).symm)))
    let h₂ : Ex R R →ₐ[R] DualNumber κ := Ex.lift R (LinearMap.toSpanSingleton R _ DualNumber.eps) fun m m' => by simp
    have t1 := tor_map f U.tor
    obtain ⟨ξ, hξ⟩ := hx _ _ t1
    obtain ⟨T₂, _, _, p₁, p₂, δ, a1, a2, a3⟩ := strict_core hφ ho hI hm K K' _ (tor_b t1) eT
      (by rw [map_map, f2, he]) hT h₂ (fun a => by
        obtain ⟨r, hr⟩ := hρ (hT a).snd
        have a1 : algebraMap R κ (eT a) = (hT a).fst := AlgHom.congr_fun f3 a
        refine ⟨r, TrivSqZeroExt.ext ?_ ?_⟩
        · rw [← a1]; simp [h₂, TrivSqZeroExt.algebraMap_eq_inl']
        · rw [← hr]; simp [h₂, TrivSqZeroExt.algebraMap_eq_inl', Algebra.smul_def]) ξ hξ
    rw [hz lam _ y T hT _ ξ t1 (by rw [map_map, f1, hh]) hξ, ← a2, rTensor_lTensor_comm_apply, ← tensorEval_comp, a1, tensorEval_comp, ← rTensor_lTensor_comm_apply, a3,
      map_zero, map_zero]
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting

theorem lam_zero {R κ M : Type} [CommRing R] [IsNoetherianRing R] [Field κ] [Algebra R κ] [AddCommGroup M] [Module R M]
    (hρ : Function.Surjective (algebraMap R κ)) {I : Ideal R} (hm : RingHom.ker (algebraMap R κ) * I = ⊥)
    (ξ : I ⊗[R] M) (h : ∀ lam : I →ₗ[R] κ, lam.rTensor M ξ = 0) : ξ = 0 := by
  let 𝔪 := RingHom.ker (Algebra.ofId R κ)
  have : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hρ
  letI := Ideal.Quotient.field 𝔪
  have hT : Module.IsTorsionBySet R I 𝔪 := fun x a => Subtype.ext (by
    have : a.1 * x.1 ∈ RingHom.ker (algebraMap R κ) * I := Ideal.mul_mem_mul a.2 x.2
    rwa [hm] at this)
  letI := hT.module
  haveI : IsScalarTower R (R ⧸ 𝔪) I := hT.isScalarTower
  haveI : Module.Finite (R ⧸ 𝔪) I := Module.Finite.of_restrictScalars_finite R _ _
  let b := Module.finBasis (R ⧸ 𝔪) I
  let ε : (R ⧸ 𝔪) ≃ₐ[R] κ := Ideal.quotientKerAlgEquivOfSurjective hρ
  let lam : _ → I →ₗ[R] κ := fun i => ε.toLinearMap ∘ₗ (b.coord i).restrictScalars R
  let μ : _ → κ →ₗ[R] I := fun i => (LinearMap.toSpanSingleton _ I (b i)).restrictScalars R ∘ₗ ε.symm.toLinearMap
  have e : ∀ a, ∑ i, μ i (lam i a) = a := fun a => by simp [μ, lam]
  have e2 : ∀ ξ : I ⊗[R] M, ∑ i, (μ i).rTensor M ((lam i).rTensor M ξ) = ξ := fun ξ => by
    induction ξ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | tmul a m => simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, e]
  rw [← e2 ξ]; simp [h]
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
namespace UnitaryShimuraModels
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting DrinfeldHomomorphismPoints
theorem zOrd_of_ordCalc_of_zDim (ob : ModuliObjectBaseChange) (oc : OrdCalc) (zd : TorsionToLieMapDimensionBound) : OrdinaryInvariantVanishing := by
  intro k _ _ D w l t R κ _ _ _ _ _ ρ s I u u' u₀ u₀' v gA gA' gv θ₀ hρ ho hI' hm ko ko' ⟨H, e, _⟩ ⟨H', e', _⟩
    ⟨Hv, ev, _⟩ ⟨iso, ol, _⟩ hcard hyp
  letI : Algebra R κ := ρ.toAlgebra
  have hker : RingHom.ker ρ = maximalIdeal R := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hρ)
  have hI := sq_of hI' hm
  obtain ⟨K⟩ := nonempty_kottwitzData ko
  obtain ⟨K'⟩ := nonempty_kottwitzData ko'
  have kv := ((ob k D R κ ρ).2.2 _ _ _ _ _ Hv ev).1 s (unit_of l ho l.dis_notMem) ko
  obtain ⟨Kv⟩ := nonempty_kottwitzData kv
  have hov : l.LiesOverPlace₃ (ρ.comp s) := fun x hx => by
    rw [RingHom.comp_apply, (RingHom.mem_ker).1 (hker ▸ ho x hx)]; exact zero_mem _
  obtain ⟨c, hc⟩ := exists_cor H H' e e' θ₀ ol
  obtain ⟨φ, hφ⟩ : ∃ φ, IsDrinfeldHom l c φ := c.drinfeld hI l.b fun T _ _ x hx => K'.actP_b_eq_zero l ho hI hm hx
  obtain ⟨U⟩ := nonempty_complexUniformisation_of_noetherian oc l u.i
  obtain ⟨E, z, hE, hz⟩ := exists_z (R := R) Hv ev hρ hI' hφ ho hI hm K K' U Kv.d Kv.Dv Kv.isD
  obtain ⟨ξ, hξ⟩ := exists_sg_eq_of_map_mq_eq_zero K'.d _ hI _ ((hφ.red U.x).2 (by rw [tor_b U.tor, map_zero]))
  have h0 : ξ = 0 := lam_zero hρ (hker ▸ hm) ξ fun lam => by
    obtain ⟨y, hy⟩ := (baseChangePoint_bijective (R := R) Hv (κ ⊗[R] U.T)).2 (P.map u.X Algebra.TensorProduct.includeRight U.x)
    apply tensorEval_includeRight_injective E hE
    rw [← hz lam _ _ _ _ y ξ U.tor hy hξ, map_zero]
    refine (zd k D w l κ _ _ _ Kv.d Kv.Dv hov kv Kv.isD).2.2 hcard (z lam) (fun xb hxb => ?_) _ y
      (tor_bc' (R := R) Hv ev (hy ▸ tor_map _ U.tor))
    obtain ⟨T, _, _, _, h, x, x', x₀, h1, h2, h3, h4, h5, h6⟩ := hyp xb hxb
    rw [hz lam T κ ⟨h, fun r => DFunLike.congr_fun h1 r⟩ x xb 0 h3 (Subtype.ext h2.symm)
      (by rw [map_zero, hφ T x x' ((hc _ _ _ _).2 ⟨x₀, h4, h5⟩), h6]), map_zero, map_zero]
  intro T _ _ x x' x₀ hx h1 h2
  obtain ⟨f, rfl⟩ := (U.ex T x).1 hx
  rw [← hφ T _ x' ((hc _ _ _ _).2 ⟨x₀, h1, h2⟩), app_map, ← hξ, h0, map_zero, map_zero]
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.DrinfeldHomomorphismPoints
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting Cl

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {t : ℕ} {R R₁ R₂ : Type} [CommRing R] [CommRing R₁]
  [CommRing R₂] {u : PObj D t R} {u₁ : PObj D t R₁} {u₂ : PObj D t R₂} {φ : R →+* R₁} {g₁ : u₁.X.A ⟶ u.X.A}
theorem locallyIso_pullback_iff_class_sub_mem {g : u₁.X.A ⟶ u.X.A} : LocallyIsomorphicOnBase u₁.X (pb g u.L) u₁.L ↔
    pbc g (cl u.L u.inv) - cl u₁.L u₁.inv ∈ Cl.Loc u₁.X.f := locIso_iff _ (invertible_pullback _ u.inv) u₁.inv
theorem moduli_baseChange_comp {ψ : R₁ →+* R₂} {g₂ : u₂.X.A ⟶ u₁.X.A} (h₁ : u.IsPolarisedObjectBaseChange φ u₁ g₁) (h₂ : u₁.IsPolarisedObjectBaseChange ψ u₂ g₂) :
    u.IsPolarisedObjectBaseChange (ψ.comp φ) u₂ (g₂ ≫ g₁) := by
  refine ⟨h₁.1.comp h₂.1, fun b => by rw [reassoc_of% h₂.2.1, h₁.2.1, Category.assoc], locallyIso_pullback_iff_class_sub_mem.2 ?_⟩
  have := add_mem (picPullback_mem_loc_of_mem_loc _ g₂ _ h₂.1.pb.w (locallyIso_pullback_iff_class_sub_mem.1 h₁.2.2)) (locallyIso_pullback_iff_class_sub_mem.1 h₂.2.2)
  rwa [map_sub, picPullback_comp, sub_add_sub_cancel] at this
theorem exists_moduli_baseChange_factor (ψ : R₁ →+* R₂) {χ : R →+* R₂} {g : u₂.X.A ⟶ u.X.A} (h₁ : u.IsPolarisedObjectBaseChange φ u₁ g₁) (h : u.IsPolarisedObjectBaseChange χ u₂ g)
    (e : χ = ψ.comp φ) : ∃ g₂, u₁.IsPolarisedObjectBaseChange ψ u₂ g₂ ∧ g₂ ≫ g₁ = g := by
  subst e
  obtain ⟨g₂, rfl, w⟩ := h₁.1.pb.exists_lift g (u₂.X.f ≫ spm ψ) (by rw [h.1.pb.w, AbS.specMap_comp₂₈, Category.assoc])
  refine ⟨g₂, ⟨h₁.1.cancel h.1 w, fun b => h₁.1.pb.hom_ext ?_ ?_, locallyIso_pullback_iff_class_sub_mem.2 ?_⟩, rfl⟩
  · rw [Category.assoc, h.2.1, Category.assoc, Category.assoc, h₁.2.1]
  · rw [Category.assoc, Category.assoc, Hom.over, w, ← Category.assoc, Hom.over]
  · have := sub_mem (locallyIso_pullback_iff_class_sub_mem.1 h.2.2) (picPullback_mem_loc_of_mem_loc _ g₂ _ w (locallyIso_pullback_iff_class_sub_mem.1 h₁.2.2))
    rwa [map_sub, picPullback_comp, sub_sub_sub_cancel_left] at this
theorem iso_id (u : PObj D t R) : PObj.IsIsoBy u u (Hom.id _) :=
  ⟨inferInstanceAs (IsIso (𝟙 _)), HeckeRelationCalculus.oLinear_id _, locallyIso_pullback_iff_class_sub_mem.2 (by rw [Hom.m_id, picPullback_id, sub_self]; exact zero_mem _)⟩
theorem bc_actP_comm [Algebra R R₁] (h : u.IsPolarisedObjectBaseChange (algebraMap R R₁) u₁ g₁) {S : Type} [CommRing S] [Algebra R S] [Algebra R₁ S]
    [IsScalarTower R R₁ S] (b : D.O) (y : u₁.X.P S) : bc h.1 S (orderActionOnPoints u₁.i b y) = orderActionOnPoints u.i b (bc h.1 S y) :=
  Subtype.ext ((Category.assoc _ _ _).trans (((congrArg (y.1 ≫ ·) (h.2.1 b))).trans (Category.assoc _ _ _).symm))
theorem lie_tensor_point_eq_zero_of_rTensor {g : ℕ} {X : AbS R g} (d : X.Lie) {I : Ideal R} (hI : I * I = ⊥) {M T : Type} [AddCommGroup M]
    [Module R M] [CommRing T] [Algebra R T] (lam : I →ₗ[R] M) (hs : Function.Surjective lam)
    (h : ∀ i, lam i = 0 → algebraMap R T i = 0) (η : I ⊗[R] (T ⊗[R] d.V)) (h0 : lam.rTensor _ η = 0) :
    sg d T hI η = 0 := by
  obtain ⟨ζ, rfl⟩ := (rTensor_exact (T ⊗[R] d.V) (LinearMap.exact_subtype_ker_map lam) hs η).1 h0
  clear h0
  induction ζ using triple_tensor_induction with
  | h0 => simp
  | ha x y hx hy => simp only [map_add, hx, hy, add_zero]
  | ht i a v =>
    have : mI I T ((LinearMap.ker lam).subtype i ⊗ₜ a) = 0 := Subtype.ext (by
      rw [mI_tmul_eq_algebraMap_mul]; exact (congrArg (· * a) (h i.1 i.2)).trans (zero_mul a))
    rw [LinearMap.rTensor_tmul, sg_tmul_eq_tau_tmul, this, TensorProduct.zero_tmul, map_zero]
end
section
open TrivSqZeroExt
variable (κ W : Type) [Field κ] [AddCommGroup W] [Module κ W] [Module κᵐᵒᵖ W] [IsCentralScalar κ W]
abbrev SquareZeroAugmentationIdeal : Ideal (TrivSqZeroExt κ W) := RingHom.ker (fstHom κ κ W).toRingHom
theorem loc_e : IsLocalRing (TrivSqZeroExt κ W) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
  simp only [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, fst_sub, fst_one]
  by_cases h : a.fst = 0
  · right; simp [h]
  · left; exact h
theorem fst_surj : Function.Surjective (fstHom κ κ W).toRingHom := fun a => ⟨inl a, rfl⟩
theorem max_e [IsLocalRing (TrivSqZeroExt κ W)] : maximalIdeal _ = SquareZeroAugmentationIdeal κ W :=
  (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (fst_surj κ W))).symm
theorem sq_e : SquareZeroAugmentationIdeal κ W * SquareZeroAugmentationIdeal κ W = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  have ha' : a.fst = 0 := ha
  have hb' : b.fst = 0 := hb
  rw [Ideal.mem_bot]; ext <;> simp [ha', hb']
theorem isArtinianRing_trivSqZeroExt [Module.Finite κ W] : IsArtinianRing (TrivSqZeroExt κ W) :=
  have : Module.Finite κ (TrivSqZeroExt κ W) := inferInstanceAs (Module.Finite κ (κ × W))
  IsArtinianRing.of_finite κ _
theorem ne_e : SquareZeroAugmentationIdeal κ W ≠ ⊤ := RingHom.ker_ne_top _
variable {κ W}
theorem mk_e {a b : TrivSqZeroExt κ W} (h : a.fst = b.fst) :
    Ideal.Quotient.mk (SquareZeroAugmentationIdeal κ W) a = Ideal.Quotient.mk (SquareZeroAugmentationIdeal κ W) b :=
  Ideal.Quotient.eq.2 (show (a - b).fst = 0 by rw [fst_sub, h, sub_self])
end
end UnitaryShimuraModels.DrinfeldHomomorphismPoints
namespace UnitaryShimuraModels
open AbS UnitaryShimuraModels.Lie IsogenyPointLifting DrinfeldHomomorphismPoints TrivSqZeroExt
theorem zTan_of_zDim_of_zLift (ob : ModuliObjectBaseChange) (oc : OrdCalc) (zd : TorsionToLieMapDimensionBound) (zl : IsoLiftsOfInvariantVanishes) : FirstOrderDeformationBound := by
  intro k _ _ D w l t κ _ _ s W _ _ _ _ _ u ht ho ko hN
  let R := TrivSqZeroExt κ W
  let I := SquareZeroAugmentationIdeal κ W
  have := loc_e κ W
  have := isArtinianRing_trivSqZeroExt κ W
  have := loc_e κ κ
  have := isArtinianRing_trivSqZeroExt κ κ
  letI : Algebra R κ := (fstHom κ κ W).toRingHom.toAlgebra
  have hI : I * I = ⊥ := sq_e κ W
  have hm : maximalIdeal R * I = ⊥ := (max_e κ W).symm ▸ hI
  have h0 : ∀ x ∈ w.asIdeal, s x = 0 := fun x hx => by
    have := ho x hx
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at this
  have hoR : l.LiesOverPlace₃ ((algebraMap κ R).comp s) := fun x hx => by
    rw [RingHom.comp_apply, h0 x hx, map_zero]; exact zero_mem _
  have ho' : l.LiesOverPlace₃ ((algebraMap κ (DualNumber κ)).comp s) := fun x hx => by
    rw [RingHom.comp_apply, h0 x hx, map_zero]; exact zero_mem _
  have kb : ∀ {T : Type} [CommRing T] [Algebra κ T] (f : R →ₐ[κ] T) {v : PObj D t T} {g}, u.IsPolarisedObjectBaseChange f.toRingHom v g →
      KottwitzCondition₂ D ((algebraMap κ T).comp s) v.X v.i := fun f v g h => by
    have := ((ob k D R _ f.toRingHom).2.2 _ _ _ _ _ h.1 h.2.1).1 _ (unit_of l hoR l.dis_notMem) ko
    rwa [← RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, f.comp_algebraMap] at this
  let m0 : R →ₐ[κ] R := TrivSqZeroExt.map (0 : W →ₗ[κ] W)
  obtain ⟨u', g', hu'⟩ := (ob k D R R m0.toRingHom).2.1 t u
  obtain ⟨u₀, gA, hu₀⟩ := (ob k D R _ (Ideal.Quotient.mk I)).2.1 t u
  obtain ⟨v, gv, hv⟩ := (ob k D R κ (fstHom κ κ W).toRingHom).2.1 t u
  obtain ⟨gA', hu₀', eA⟩ := exists_moduli_baseChange_factor (Ideal.Quotient.mk I) hu' hu₀ (RingHom.ext fun a => mk_e (fst_map (0 : W →ₗ[κ] W) a).symm)
  obtain ⟨K⟩ := nonempty_kottwitzData ko
  obtain ⟨K'⟩ := nonempty_kottwitzData (kb m0 hu')
  have kv : KottwitzCondition₂ D s v.X v.i := kb (fstHom κ κ W) hv
  obtain ⟨Kv⟩ := nonempty_kottwitzData kv
  have := (iso_id u₀).1
  obtain ⟨c, hc⟩ := exists_cor hu₀.1 hu₀'.1 hu₀.2.1 hu₀'.2.1 (Hom.id _) (iso_id u₀).2.1
  obtain ⟨φ, hφ⟩ : ∃ φ, IsDrinfeldHom l c φ := c.drinfeld hI l.b fun T _ _ x hx => K'.actP_b_eq_zero l hoR hI hm hx
  obtain ⟨U⟩ := nonempty_complexUniformisation_of_noetherian oc l u.i
  obtain ⟨E, z, hE, hz⟩ := exists_z (R := R) hv.1 hv.2.1 (fst_surj κ W) (ne_e κ W) hφ hoR hI hm K K' U Kv.d Kv.Dv Kv.isD
  obtain ⟨ξ, hξ⟩ := exists_sg_eq_of_map_mq_eq_zero K'.d _ hI _ ((hφ.red U.x).2 (by rw [tor_b U.tor, map_zero]))
  let toI : (W →ₗ[κ] κ) → I →ₗ[R] κ := fun lam =>
    { toFun := fun i => lam i.1.snd
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        have ha : a.1.fst = 0 := a.2
        show lam (r * a.1).snd = r.fst * lam a.1.snd
        rw [snd_mul, ha, MulOpposite.op_zero, zero_smul, add_zero, map_smul]; rfl }
  have hN' : D.N ≤ Module.finrank κ W := by omega
  let b := Module.finBasis κ W
  let lj : Fin D.N → W →ₗ[κ] κ := fun i => b.coord (Fin.castLE hN' i)
  obtain ⟨a, ha, hs⟩ := (zd k D w l κ s _ _ Kv.d Kv.Dv ho kv Kv.isD).1 fun i => z (toI (lj i))
  let lam := ∑ i, a i • lj i
  have hl : lam ≠ 0 := fun h => ha (funext fun i => by
    have := LinearMap.congr_fun h (b (Fin.castLE hN' i))
    simpa [lam, lj, Finsupp.single_apply] using this)
  have hls : Function.Surjective lam := LinearMap.surjective_of_ne_zero hl
  have hξ0 : (toI lam).rTensor _ ξ = 0 := by
    obtain ⟨y, hy⟩ := (baseChangePoint_bijective (R := R) hv.1 (κ ⊗[R] U.T)).2 (P.map u.X Algebra.TensorProduct.includeRight U.x)
    have h1 := hs _ y (tor_bc' (R := R) hv.1 hv.2.1 (hy ▸ tor_map _ U.tor))
    have h2 : ∀ ξ : I ⊗[R] (U.T ⊗[R] K'.d.V), (toI lam).rTensor _ ξ = ∑ i, a i • (toI (lj i)).rTensor _ ξ :=
      fun ξ => by
        induction ξ using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
        | tmul i m =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
          congr 1
          simp [toI, lam]
    apply tensorEval_includeRight_injective E hE
    rw [h2, map_sum, map_zero, ← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hz _ _ _ _ _ y ξ U.tor hy hξ]
  refine ⟨lam, hl, fun u₁ u₂ g₁ g₂ h₁ h₂ => ?_⟩
  obtain ⟨w₀, gw, hw⟩ := (ob k D (DualNumber κ) (DualNumber κ ⧸ SquareZeroAugmentationIdeal κ κ) (Ideal.Quotient.mk (SquareZeroAugmentationIdeal κ κ))).2.1 t u₁
  obtain ⟨gw', hw', ew⟩ := exists_moduli_baseChange_factor (Ideal.Quotient.mk (SquareZeroAugmentationIdeal κ κ)) h₂ (moduli_baseChange_comp h₁ hw)
    (RingHom.ext fun a => mk_e ((fst_map lam a).trans (fst_map (0 : W →ₗ[κ] κ) a).symm))
  obtain ⟨kk, hk, ek⟩ := exists_moduli_baseChange_factor (TrivSqZeroExt.map lam).toRingHom hu' h₂ (RingHom.ext fun a =>
    show TrivSqZeroExt.map 0 a = TrivSqZeroExt.map lam (TrivSqZeroExt.map (0 : W →ₗ[κ] W) a) from
      TrivSqZeroExt.ext (by simp only [fst_map]) (by simp only [snd_map, LinearMap.zero_apply, map_zero]))
  obtain ⟨θ, hθ, eθ⟩ := zl k D w l t _ _ (SquareZeroAugmentationIdeal κ κ) u₁ u₂ w₀ w₀ gw gw' (Hom.id _) ht ho' (ne_e κ κ)
    ((max_e κ κ).symm ▸ sq_e κ κ) (kb _ h₁) (kb _ h₂) hw hw' (iso_id _) (by
      intro T _ _ x x' x₀ hx e1 e2
      letI : Algebra R (DualNumber κ) := (TrivSqZeroExt.map lam).toRingHom.toAlgebra
      letI : Algebra R T := ((algebraMap (DualNumber κ) T).comp (algebraMap R _)).toAlgebra
      haveI : @IsScalarTower R (DualNumber κ) T Algebra.toSMul Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hle : (SquareZeroAugmentationIdeal κ κ).map (algebraMap _ T) ≤ ExtendedIdeal₂ I T := Ideal.map_le_iff_le_comap.2 fun a ha => by
        obtain ⟨m, hm⟩ := hls a.snd
        have ha' : a.fst = 0 := ha
        have : a = TrivSqZeroExt.map lam (inr m) := by ext <;> simp [ha', hm]
        rw [this]
        exact Ideal.mem_map_of_mem (algebraMap R T) (x := inr m) (show (inr m : R).fst = 0 from rfl)
      have lf : c.IsLiftOfReducedImage (bc (R := R) h₁.1 T x) (bc (R := R) hk.1 T x') := by
        obtain ⟨y₀, a1, a2⟩ := (hc _ (kl_quot I T) (P.map u.X (mq I T) (bc (R := R) h₁.1 T x)) _).1 rfl
        refine UnitaryAlgebraSetting.pt_ext hu'.1 ?_
        have e3 : spm (mq I T).toRingHom = spm (Ideal.Quotient.factor hle) ≫ spm (Ideal.Quotient.mk _) := by
          rw [← AbS.specMap_comp₂₈]; rfl
        rw [← a2, Hom.m_id, Category.id_comp, Category.assoc, eA, a1, map_val, map_val, baseChangePoint_val₂, baseChangePoint_val₂, e3]
        rw [Hom.m_id, Category.id_comp] at e2
        simp only [Category.assoc]
        rw [ek, ← reassoc_of% e1, ← reassoc_of% e2, ew]
      obtain ⟨f, hf⟩ := (U.ex T (bc (R := R) h₁.1 T x)).1
        ⟨by rw [← bc_actP_comm h₁, hx.1, map_zero], by rw [← map_nsmul, hx.2, map_zero]⟩
      apply (baseChangePoint_bijective (R := R) hk.1 T).1
      rw [bc_actP_comm hk, ← hφ T _ _ lf, ← hf, app_map, ← hξ, map_sg_eq_sg_lTensor, map_zero]
      refine lie_tensor_point_eq_zero_of_rTensor _ hI (toI lam) (fun r => ?_) (fun i hi => ?_) _ (by rw [rTensor_lTensor_comm_apply, hξ0, map_zero])
      · obtain ⟨m, rfl⟩ := hls r
        exact ⟨⟨inr m, rfl⟩, rfl⟩
      · have h3 : i.1.fst = 0 := i.2
        have h4 : lam i.1.snd = 0 := hi
        have : TrivSqZeroExt.map lam i.1 = 0 := by ext <;> simp [h3, h4]
        exact (congrArg (algebraMap (DualNumber κ) T) this).trans (map_zero _))
  refine ⟨θ, hθ, fun S x y hxy => ?_⟩
  obtain ⟨x₀, rfl, -⟩ := hw.1.pb.exists_lift x (y ≫ spm (RingHom.kerLift (fstHom κ κ κ).toRingHom)) (by
    rw [hxy, Category.assoc, ← AbS.specMap_comp₂₈]; rfl)
  rw [Category.assoc, reassoc_of% eθ, Hom.m_id, Category.id_comp, ew, Category.assoc]
end UnitaryShimuraModels
end
end
