import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Galois.Baire
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.FixedField
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.Defs
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.FixedElements

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}
section
open Limits GeometricBaseChange MonObj

theorem d_aff {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMap w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [specMap, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem d_inj {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMap a = specMap b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem d_epi {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMap i) := by
  have : Flat (specMap i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMap i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem d_desc {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMap (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMap i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := d_aff y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using mem_of_fixed 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, StructureMorphism.specMap_comp] at this
      exact RingHom.congr_fun (d_inj this) r
  refine ⟨specMap ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, StructureMorphism.specMap_comp]
  exact congrArg (specMap · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem d_gen {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of Qb)) [LocallyOfFiniteType t]
    (e : Qb →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMap i ≫ W.fromSpecStalk _) ≫ t = specMap e ∧ IsDominant (specMap i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMap (σ : ℂ →+* ℂ) ≫ specMap i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_algebraic_numbers
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of Qb), ⊤) :=
      (Scheme.ΓSpecIso (.of Qb)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of Qb), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_embed e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have i1 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((i1 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact StructureMorphism.specMap_comp (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := exists_aut (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, StructureMorphism.specMap_comp, ← hb]
    exact congrArg (specMap · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem d_glue {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (z1 : ∀ i, ζ i ≫ C.f i = ξ) (z2 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have gl := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (z1 P).trans (z1 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, z1]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, z2, z2]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% gl P, w], gl⟩

def cst {T : Scheme.{0}} (t : T ⟶ Spec (.of Qb)) (P : ThetaGeometricPoints.Geo A) :
    Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K Qb)) ≫ P.hom

theorem d_add {T : Scheme.{0}} {t : T ⟶ Spec (.of Qb)} {R : Type} [CommRing R] {c : Qb →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap c) {a} (ha : c.comp (algebraMap K Qb) = a)
    (x : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X) {Q : AdditiveValuedPoints A a} (h : s ≫ x.left = Q.mor)
    (P : ThetaGeometricPoints.Geo A) : s ≫ (x * cst t P).left = (Q + AdditiveValuedPoints.map A c ha P).mor := by
  have := MonObj.comp_mul (ovr t ha s hs) x (cst t P)
  rw [show ovr t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show ovr t ha s hs ≫ cst t P = (AdditiveValuedPoints.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.mor).symm.trans (congrArg (· ≫ P.mor) hs))] at this
  exact congrArg CommaMorphism.left this

theorem d_id (P : ThetaGeometricPoints.Geo A) : AdditiveValuedPoints.map A (RingHom.id Qb) (id_comp_algebraMap K) P = P :=
  AdditiveValuedPoints.ext ((congrArg (· ≫ P.mor) (specMap_id Qb)).trans (Category.id_comp _))

def trl (P : ThetaGeometricPoints.Geo A) : bar A ⟶ bar A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * cst (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translationByPoint_comp_snd (P : ThetaGeometricPoints.Geo A) : trl P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem sec_trl {R : Type} [CommRing R] {c : Qb →+* R} {a}
    (ha : c.comp (algebraMap K Qb) = a) (Q : AdditiveValuedPoints A a) (P : ThetaGeometricPoints.Geo A) :
    sec c ha Q ≫ trl P = sec c ha (Q + AdditiveValuedPoints.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, trl, pullback.lift_fst, sec_fst]
      exact d_add (sec_snd _ _ _) ha _ (sec_fst _ _ _) P)
  (by rw [Category.assoc, translationByPoint_comp_snd, sec_snd, sec_snd])

theorem translationByPoint_comp_eq_id {P Q : ThetaGeometricPoints.Geo A} (h : P + Q = 0) : trl P ≫ trl Q = 𝟙 _ := pullback.hom_ext
  (alg_ext (by simp only [Category.assoc, pullback.condition, translationByPoint_comp_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, sec_trl_assoc, sec_trl_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translationByPoint_comp_snd, translationByPoint_comp_snd, Category.id_comp])

instance (P : ThetaGeometricPoints.Geo A) : IsIso (trl P) :=
  ⟨trl (-P), translationByPoint_comp_eq_id (add_neg_cancel P), translationByPoint_comp_eq_id (neg_add_cancel P)⟩

theorem d_sec {R : Type} [CommRing R] {c : Qb →+* R} {a} (ha : c.comp (algebraMap K Qb) = a)
    {s : Spec (.of R) ⟶ bar A} (hs : s ≫ pullback.snd _ _ = specMap c) : ∃ Q, s = sec c ha Q :=
  ⟨mkPt (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, StructureMorphism.specMap_comp, ha]),
    pullback.hom_ext (by rw [sec_fst]; rfl) (by rw [sec_snd, hs])⟩

theorem alg_of (f : Cx A e →+ Cx B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (cj A (fun z _ => k z) Q) = cj B (fun z _ => k z) (f Q)) :
    ∃ φ : ThetaGeometricPoints.Geo A →+ ThetaGeometricPoints.Geo B, IsAlg φ ∧ ∀ P, AdditiveValuedPoints.map B e rfl (φ P) = f (AdditiveValuedPoints.map A e rfl P) := by
  have := d_epi e
  choose φ hφ using fun P : ThetaGeometricPoints.Geo A => show ∃ R, AdditiveValuedPoints.map B e rfl R = f (AdditiveValuedPoints.map A e rfl P) by
    obtain ⟨y, hy⟩ := d_desc e (f (AdditiveValuedPoints.map A e rfl P)).mor fun σ k => congrArg AdditiveValuedPoints.mor
      ((h σ k _).symm.trans (congrArg f (OpenStabilizer₃.pt_map_map_eq (RingHom.ext k) _ _ rfl P)))
    exact ⟨mkPt y (by rw [← cancel_epi (specMap e), reassoc_of% hy, StructureMorphism.mor_comp, StructureMorphism.specMap_comp]),
      AdditiveValuedPoints.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => ptMap_injective B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, i1, i2, i3⟩ := d_gen (pullback.snd _ _ : bar A ⟶ _) e
  obtain ⟨Q, hQ⟩ := d_sec rfl i1
  have mv : ∀ (σ : RingAut ℂ) R, specMap (σ : ℂ →+* ℂ) ≫ sec e rfl Q = sec e rfl R →
      specMap (σ : ℂ →+* ℂ) ≫ (f Q).mor = (f R).mor := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, sec_snd, sec_fst, StructureMorphism.specMap_comp] at k k'
    exact congrArg AdditiveValuedPoints.mor ((h σ (RingHom.congr_fun (d_inj k)) Q).symm.trans (congrArg f (AdditiveValuedPoints.ext k')))
  obtain ⟨y, hy⟩ := d_desc i (f Q).mor fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, StructureMorphism.specMap_comp, RingHom.ext (f := RingHom.comp _ i) k])
  have := d_epi i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : bar A ⟶ _) ≫ specMap (algebraMap F Qb)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (specMap i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, StructureMorphism.mor_comp, ← StructureMorphism.specMap_comp, ← i1, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, n2⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = sec e rfl Q ∧ ξ ≫ ρ = (f Q).mor :=
    ⟨specMap i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at i2 i3
  let t := U.ι ≫ (pullback.snd _ _ : bar A ⟶ _)
  let r : Over.mk (t ≫ specMap (algebraMap F Qb)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (bar A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : bar A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMap (RingHom.id Qb) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specMap_id Qb).symm⟩
  obtain ⟨P₀, h₀⟩ := d_sec (id_comp_algebraMap K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ trl (P - P₀) = sec _ (id_comp_algebraMap K) P := fun P => by
    rw [reassoc_of% h₀, sec_trl, d_id, add_sub_cancel]
  let R₀ : ThetaGeometricPoints.Geo B := ofHom (ovr t (id_comp_algebraMap F) s hs ≫ r)
  let C : (bar A).OpenCover := Scheme.Cover.mkOfCovers (ThetaGeometricPoints.Geo A) (fun _ => U)
    (fun P => U.ι ≫ trl (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, z1, z2⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ trl (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := d_sec (id_comp_algebraMap K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : bar A ⟶ _) z z2).trans (specMap_id Qb).symm)
      refine z1 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint Qb), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ z1 z2 using fun P : ThetaGeometricPoints.Geo A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ trl (P - P₀) = sec e rfl Q ∧ ζ ≫ (r * cst t (φ P - R₀)).left =
        (f Q + f (AdditiveValuedPoints.map A e rfl P₀) - AdditiveValuedPoints.map B e rfl R₀).mor by
    obtain ⟨σ, hσ⟩ := i3 (sec e rfl Q ≫ trl (P₀ - P)) inferInstance
    refine ⟨specMap (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translationByPoint_comp_eq_id (by abel), Category.comp_id], ?_⟩
    rw [sec_trl] at hσ
    refine (d_add (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, sec_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ n2).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := d_glue C (fun P => (r * cst t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMap (algebraMap F Qb)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ trl _) ≫ _
      rw [Category.assoc, Category.assoc, translationByPoint_comp_snd_assoc])) ζ z1 z2
  refine ⟨G, g1, fun P q q1 q2 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ trl (P - P₀) := (pullback.hom_ext (by rw [q1, sec_fst])
    (by rw [q2, sec_snd, specMap_id])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (d_add hs (id_comp_algebraMap F) r (Q := R₀) rfl _).symm
  rw [d_id, add_sub_cancel]
  rfl

end

end ThetaUniformization.UniformizationLemmas

end
