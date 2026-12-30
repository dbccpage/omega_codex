import Mathlib.AlgebraicGeometry.SpreadingOut
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.HolomorphicLift
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticLattices

section

section
open Abc.ComplexTorus Abc.Galois Abc.ThetaFunction
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K M : AlgNumberField} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ}

abbrev ComplexPoints (A : Variety K) (e : AlgNumbers →+* ℂ) :=
  ValuedPoint A (e.comp (algebraMap K AlgNumbers))

abbrev conjugation (A : Variety K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    ComplexPoints A e →+ ComplexPoints A e :=
  ValuedPoint.mapRing A (σ : ℂ →+* ℂ) (ringAut_comp_embedding_eq h)

structure IsUniformization (A : Variety K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : RealVector (Fin g) →+ ComplexPoints A e) : Prop where
  dim : varietyDimension A = g
  sg : IsPeriodMatrix Ω
  ker : j.ker ≤ realLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ realLattice g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    IsExponential t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ periodPoint Ω a)

structure IsQuotientModel (A : Variety K) (X : ThetaModel M e ε (Fin g))
    (π : RatVector (Fin g) →+ GeometricPoint A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ integralLattice _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ integralLattice _, π (m • l) = 0
  onto : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  gal : ∀ (γ : AbsGalois M) (σ : AbsGalois K), σ.1 = γ.1 → ∀ a a' : RatVector (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  an : ∃ j, IsUniformization A X.Ω j ∧ ∀ a, ValuedPoint.mapRing A e rfl (π a) = j (toRealVector a)

end Abc.AbelianVariety.Torus

end

end

section
open Abc.Arithmetic Abc.Galois
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev toVariety (A : AbelianScheme K) : Variety K := ⟨A.X, A.grp, A.proper, A.integral⟩

end Abc.AbelianVariety.Torus

end

end

section
open Abc.Galois Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}

theorem exists_nsmul_quotientModel_eq_zero (h : IsQuotientModel A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := exists_nsmul_mem_integralLattice a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end Abc.AbelianVariety.Torus

end

end

end

section

section
open Abc.Galois Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}
section
open Limits MonObj

private theorem exists_eq_specMap_comp_of_mem_range {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMorphism w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [specMorphism, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem eq_of_specMap_eq {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : specMorphism a = specMorphism b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem epi_specMap_complex {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMorphism i) := by
  have : Flat (specMorphism i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMorphism i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem exists_specMap_comp_eq_of_invariant {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMorphism (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMorphism i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := exists_eq_specMap_comp_of_mem_range y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using exists_pow_mem_of_fixed 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, specMap_comp_specMap] at this
      exact RingHom.congr_fun (eq_of_specMap_eq this) r
  refine ⟨specMorphism ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, specMap_comp_specMap]
  exact congrArg (specMorphism · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem exists_generic_complexPoint {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of AlgNumbers))
    [LocallyOfFiniteType t]
    (e : AlgNumbers →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMorphism i ≫ W.fromSpecStalk _) ≫ t = specMorphism e ∧
        IsDominant (specMorphism i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMorphism (σ : ℂ →+* ℂ) ≫ specMorphism i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_algNumbers
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of AlgNumbers), ⊤) :=
      (Scheme.ΓSpecIso (.of AlgNumbers)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of AlgNumbers), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_isAlgClosed_embedding_complex e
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
    exact specMap_comp_specMap (r.comp i₀) a.hom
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
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_comp_eq (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, specMap_comp_specMap, ← hb]
    exact congrArg (specMorphism · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem exists_glue_of_dominant {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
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

def constantMap {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers)) (P : GeometricPoint A) :
    Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ specOverBase (algebraMap K AlgNumbers)) ≫ P.toOverHom

private theorem comp_mul_constantMap {T : Scheme.{0}} {t : T ⟶ Spec (.of AlgNumbers)} {R : Type}
    [CommRing R] {c : AlgNumbers →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMorphism c) {a}
      (ha : c.comp (algebraMap K AlgNumbers) = a)
    (x : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X) {Q : ValuedPoint A a}
      (h : s ≫ x.left = Q.toSchemeHom)
    (P : GeometricPoint A) :
      s ≫ (x * constantMap t P).left = (Q + ValuedPoint.mapRing A c ha P).toSchemeHom := by
  have := MonObj.comp_mul (homOverBase t ha s hs) x (constantMap t P)
  rw [show homOverBase t ha s hs ≫ x = Q.toOverHom from Over.OverMorphism.ext h,
    show homOverBase t ha s hs ≫ constantMap t P = (ValuedPoint.mapRing A c ha P).toOverHom
      from Over.OverMorphism.ext
      ((Category.assoc s t P.toSchemeHom).symm.trans (congrArg (· ≫ P.toSchemeHom) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem map_id_geometricPoint (P : GeometricPoint A) :
    ValuedPoint.mapRing A (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P = P :=
  ValuedPoint.ext ((congrArg (· ≫ P.toSchemeHom) (specMap_ringHom_id AlgNumbers)).trans
    (Category.id_comp _))

def translation (P : GeometricPoint A) : geometricFibre A ⟶ geometricFibre A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * constantMap
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translation_snd (P : GeometricPoint A) :
    translation P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem liftPoint_translation {R : Type} [CommRing R] {c : AlgNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgNumbers) = a) (Q : ValuedPoint A a) (P : GeometricPoint A) :
    liftPoint c ha Q ≫ translation P = liftPoint c ha (Q + ValuedPoint.mapRing A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, translation, pullback.lift_fst, liftPoint_fst]
      exact comp_mul_constantMap (liftPoint_snd _ _ _) ha _ (liftPoint_fst _ _ _) P)
  (by rw [Category.assoc, translation_snd, liftPoint_snd, liftPoint_snd])

private theorem translation_comp_eq_id {P Q : GeometricPoint A} (h : P + Q = 0) :
    translation P ≫ translation Q = 𝟙 _ := pullback.hom_ext
  (geometricFibre_hom_ext (by
    simp only [Category.assoc, pullback.condition, translation_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, liftPoint_translation_assoc, liftPoint_translation_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translation_snd, translation_snd, Category.id_comp])

instance (P : GeometricPoint A) : IsIso (translation P) :=
  ⟨translation (-P), translation_comp_eq_id (add_neg_cancel P),
    translation_comp_eq_id (neg_add_cancel P)⟩

private theorem exists_eq_liftPoint {R : Type} [CommRing R] {c : AlgNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgNumbers) = a)
    {s : Spec (.of R) ⟶ geometricFibre A} (hs : s ≫ pullback.snd _ _ = specMorphism c) :
      ∃ Q, s = liftPoint c ha Q :=
  ⟨pointOfSchemeHom (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, specMap_comp_specMap, ha]),
    pullback.hom_ext (by rw [liftPoint_fst]; rfl) (by rw [liftPoint_snd, hs])⟩

theorem exists_isAlgebraicMap_of_equivariant (f : ComplexPoints A e →+ ComplexPoints B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (conjugation A (fun z _ => k z) Q) = conjugation B (fun z _ => k z) (f Q)) :
    ∃ φ : GeometricPoint A →+ GeometricPoint B, IsGeometricHom φ ∧ ∀ P,
      ValuedPoint.mapRing B e rfl (φ P) = f (ValuedPoint.mapRing A e rfl P) := by
  have := epi_specMap_complex e
  choose φ hφ using fun P : GeometricPoint A => show ∃ R,
    ValuedPoint.mapRing B e rfl R = f (ValuedPoint.mapRing A e rfl P) by
    obtain ⟨y, hy⟩ :=
      exists_specMap_comp_eq_of_invariant e (f (ValuedPoint.mapRing A e rfl P)).toSchemeHom fun σ
      k => congrArg ValuedPoint.toSchemeHom
      ((h σ k _).symm.trans (congrArg f (pointMap_pointMap (RingHom.ext k) _ _ rfl P)))
    exact ⟨pointOfSchemeHom y (by
      rw [← cancel_epi (specMorphism e), reassoc_of% hy, toSchemeHom_comp_structure,
        specMap_comp_specMap]),
      ValuedPoint.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => point_map_injective_of_field B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, i1, i2, i3⟩ := exists_generic_complexPoint (pullback.snd _ _ : geometricFibre A ⟶ _) e
  obtain ⟨Q, hQ⟩ := exists_eq_liftPoint rfl i1
  have mv : ∀ (σ : RingAut ℂ) R,
    specMorphism (σ : ℂ →+* ℂ) ≫ liftPoint e rfl Q = liftPoint e rfl R →
      specMorphism (σ : ℂ →+* ℂ) ≫ (f Q).toSchemeHom = (f R).toSchemeHom := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, liftPoint_snd, liftPoint_fst, specMap_comp_specMap] at k k'
    exact congrArg ValuedPoint.toSchemeHom
      ((h σ (RingHom.congr_fun (eq_of_specMap_eq k)) Q).symm.trans
      (congrArg f (ValuedPoint.ext k')))
  obtain ⟨y, hy⟩ := exists_specMap_comp_eq_of_invariant i (f Q).toSchemeHom fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, specMap_comp_specMap, RingHom.ext (f := RingHom.comp _ i) k])
  have := epi_specMap_complex i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : geometricFibre A ⟶ _) ≫ specMorphism (algebraMap F AlgNumbers)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (specMorphism i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, toSchemeHom_comp_structure, ← specMap_comp_specMap, ← i1, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, n2⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = liftPoint e rfl Q ∧
    ξ ≫ ρ = (f Q).toSchemeHom :=
    ⟨specMorphism i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at i2 i3
  let t := U.ι ≫ (pullback.snd _ _ : geometricFibre A ⟶ _)
  let r : Over.mk (t ≫ specMorphism (algebraMap F AlgNumbers)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (geometricFibre A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : geometricFibre A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMorphism (RingHom.id AlgNumbers) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specMap_ringHom_id AlgNumbers).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    exists_eq_liftPoint (id_comp_algebraMap_algNumbers K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ translation (P - P₀) = liftPoint _ (id_comp_algebraMap_algNumbers K) P :=
    fun P => by
    rw [reassoc_of% h₀, liftPoint_translation, map_id_geometricPoint, add_sub_cancel]
  let R₀ : GeometricPoint B := pointOfHom (homOverBase t (id_comp_algebraMap_algNumbers F) s hs ≫ r)
  let C : (geometricFibre A).OpenCover := Scheme.Cover.mkOfCovers (GeometricPoint A) (fun _ => U)
    (fun P => U.ι ≫ translation (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, z1, z2⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ translation (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := exists_eq_liftPoint (id_comp_algebraMap_algNumbers K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : geometricFibre A ⟶ _) z z2).trans
          (specMap_ringHom_id AlgNumbers).symm)
      refine z1 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint AlgNumbers), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ z1 z2 using fun P : GeometricPoint A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ translation (P - P₀) = liftPoint e rfl Q ∧ ζ ≫ (r * constantMap t (φ P - R₀)).left =
        (f Q + f (ValuedPoint.mapRing A e rfl P₀) - ValuedPoint.mapRing B e rfl R₀).toSchemeHom by
    obtain ⟨σ, hσ⟩ := i3 (liftPoint e rfl Q ≫ translation (P₀ - P)) inferInstance
    refine ⟨specMorphism (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translation_comp_eq_id (by
        abel), Category.comp_id], ?_⟩
    rw [liftPoint_translation] at hσ
    refine (comp_mul_constantMap (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, liftPoint_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ n2).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    exists_glue_of_dominant C (fun P => (r * constantMap t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMorphism (algebraMap F AlgNumbers)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ translation _) ≫ _
      rw [Category.assoc, Category.assoc, translation_snd_assoc])) ζ z1 z2
  refine ⟨G, g1, fun P q q1 q2 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ translation (P - P₀) := (pullback.hom_ext (by rw [q1, liftPoint_fst])
    (by rw [q2, liftPoint_snd, specMap_ringHom_id])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (comp_mul_constantMap hs (id_comp_algebraMap_algNumbers F) r
    (Q := R₀) rfl _).symm
  rw [map_id_geometricPoint, add_sub_cancel]
  rfl

end

end Abc.AbelianVariety.Torus

end

end

section
open Abc.ComplexTorus Abc.Galois Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}

theorem eq_zero_of_isAlgebraicMap_of_torsion {φ : GeometricPoint A →+ GeometricPoint B}
    (k : IsGeometricHom φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := nonempty_expChart K A
  obtain ⟨b⟩ := nonempty_expChart F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K AlgNumbers))
  obtain ⟨v, hv⟩ := b.exp (e.comp (algebraMap F AlgNumbers))
  obtain ⟨J, hJ⟩ := exists_matrix_extendHom_exponential k a b
  replace hJ := hJ e _ _ rfl rfl u v hu hv
  have d := (exp_ker_isLattice _ _ _ _ _ _ hv).1
  have l := linearMap_eq_zero_of_torsion (exp_ker_isLattice _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        exists_geometricPoint_of_torsion
        (torsionCount_of_multiplicationIsogeny multiplication_surjective_card_ker) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hJ, ← hP, extendHom_map, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, point_map_injective_of_field A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => point_map_injective_of_field B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (ValuedPoint.mapRing A e rfl P)
  rw [← extendHom_map k rfl rfl, ← hx, hJ, ← mulVecLin_apply, l]
  simp

end Abc.AbelianVariety.Torus

end

end

end
