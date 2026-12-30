import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.AlgebraicNumbers

section

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj

structure Variety (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] Variety.grp Variety.proper Variety.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : Variety F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev Variety.Points (A : Variety F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def Carries {A : Variety F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.Points i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.Abc.Galois.restrict {k M : AlgNumberField} (h : k ≤ M) :
    AbsGalois M →* AbsGalois k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end Abc.AbelianVariety

end

namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometricallyIntegral_of_isSchemeTheoreticallyDominant {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end Abc.AbelianVariety

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.Abc.Galois.ActsAsPower (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def Variety.TorsionUnramified (A : Variety F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ pointwiseFixer (Set.range i), Galois.ActsAsPower e 1 ψ → ∀ P : A.Points i, P ^ N = 1 →
    Carries ψ P P

end

def AlmostUnramified : Prop :=
  ∀ (M : AlgNumberField) [NumberField M] (A : Variety M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : AlgNumbers →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.TorsionUnramified (algebraMap M AlgNumbers) e N

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : Variety F} {i : F →+* Ω}

noncomputable def specAut (ψ : pointwiseFixer (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def pointAction (A : Variety F) (ψ : pointwiseFixer (Set.range i)) :
    A.Points i →* A.Points i where
  toFun P := specAut ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem moves_iff_action_eq (ψ : pointwiseFixer (Set.range i)) {P Q : A.Points i} :
    Carries ψ.1 P Q ↔ pointAction A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end Abc.AbelianVariety

end

end

section

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMorphism (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev specOverBase (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMorphism i)

noncomputable def specHom {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    specOverBase i' ⟶ specOverBase i :=
  Over.homMk (specMorphism ψ) (by
    simp only [Over.mk_hom, specMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def ValuedPoint (A : Variety F) (i : F →+* R) : Type := Additive (specOverBase i ⟶ A.X)

open MonObj in
noncomputable instance (A : Variety F) (i : F →+* R) : AddCommGroup (ValuedPoint A i) :=
  inferInstanceAs (AddCommGroup (Additive (specOverBase i ⟶ A.X)))

def ValuedPoint.toOverHom {A : Variety F} {i : F →+* R} (P : ValuedPoint A i) :
    specOverBase i ⟶ A.X := Additive.toMul P

noncomputable def ValuedPoint.toSchemeHom {A : Variety F} {i : F →+* R} (P : ValuedPoint A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.toOverHom.left

theorem ValuedPoint.ext {A : Variety F} {i : F →+* R} {P Q : ValuedPoint A i}
    (h : P.toSchemeHom = Q.toSchemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.toOverHom) (g := Q.toOverHom) h

noncomputable def ValuedPoint.mapRing (A : Variety F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : ValuedPoint A i →+ ValuedPoint A i' where
  toFun P := Additive.ofMul (specHom ψ h ≫ P.toOverHom)
  map_zero' := MonObj.comp_one (specHom ψ h)
  map_add' P Q := MonObj.comp_mul (specHom ψ h) P.toOverHom Q.toOverHom

noncomputable def varietyDimension (A : Variety F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : AlgNumberField}

abbrev GeometricPoint (A : Variety K) : Type := ValuedPoint A (algebraMap K AlgNumbers)

theorem galois_comp_algebraMap (g : AbsGalois K) :
    (g.1 : AlgNumbers →+* AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : Variety K) : DistribMulAction (AbsGalois K) (GeometricPoint A) where
  smul g P := ValuedPoint.mapRing A (g.1 : AlgNumbers →+* AlgNumbers) (galois_comp_algebraMap g) P
  one_smul P := by
    apply ValuedPoint.ext
    show specMorphism (RingHom.id AlgNumbers) ≫ P.toSchemeHom = _
    simp [specMorphism]
  mul_smul g h P := by
    apply ValuedPoint.ext
    show specMorphism ((g.1 : AlgNumbers →+* AlgNumbers).comp (h.1 : AlgNumbers →+* AlgNumbers)) ≫
      P.toSchemeHom =
      specMorphism (g.1 : AlgNumbers →+* AlgNumbers) ≫ specMorphism
        (h.1 : AlgNumbers →+* AlgNumbers) ≫ P.toSchemeHom
    simp [specMorphism]
  smul_zero g := map_zero (ValuedPoint.mapRing A _ (galois_comp_algebraMap g))
  smul_add g := map_add (ValuedPoint.mapRing A _ (galois_comp_algebraMap g))

abbrev Place (K : AlgNumberField) := HeightOneSpectrum (𝓞 K)

structure PlaceAbove (w : Place K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgNumbers →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgNumbers)‖ < 1

attribute [instance] PlaceAbove.prime

def PlaceDivides (w : Place K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def residueCard (w : Place K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def IsInertia (w : Place K) (g : AbsGalois K) : Prop :=
  ∃ E : PlaceAbove w, IsFrobeniusPower E.e 1 g.1

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : AlgNumberField}
section Neron

open Classical in
noncomputable def sectionValue {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsExponential {X : Variety F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ ValuedPoint X σ) : Prop where
  surj : Function.Surjective u
  hol : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue (u z).toSchemeHom V s)
      {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => sectionValue (u z).toSchemeHom U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end Neron

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMap_comp_specMap {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMorphism g ≫ specMorphism f = specMorphism (g.comp f) := by
  simp only [specMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem toSchemeHom_comp_structure {A : Variety K} {i : K →+* R} (P : ValuedPoint A i) :
    P.toSchemeHom ≫ A.X.hom = specMorphism i :=
  Over.w P.toOverHom

end

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : AlgNumberField}

structure TangentChart (X : Variety K) where
  U : X.X.left.Opens
  t : Fin (varietyDimension X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (varietyDimension X) → ℂ) →+ ValuedPoint X σ, IsExponential t u

def TangentChartExists : Prop := ∀ (K : AlgNumberField) (X : Variety K), Nonempty (TangentChart X)

def ExponentialLattice : Prop :=
  ∀ (K : AlgNumberField) (X : Variety K) (U : X.X.left.Opens) (t : Fin (varietyDimension X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (varietyDimension X) → ℂ) →+ ValuedPoint X σ), IsExponential t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (varietyDimension X) → ℂ)) = ⊤

def TorsionCount : Prop :=
  ∀ (K : AlgNumberField) (X : Variety K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := ValuedPoint X i) n).ker = n ^ (2 * varietyDimension X)

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField IsDedekindDomain

def MultiplicationIsogeny : Prop :=
  ∀ (K : AlgNumberField) (A : Variety K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := GeometricPoint A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := GeometricPoint A) n).ker = n ^ (2 * varietyDimension A)

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgNumberField}

theorem exists_finset_fixing_point {A : Variety K} (P : GeometricPoint A) :
    ∃ S : Finset AlgNumbers, ∀ g : AbsGalois K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgNumbers)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.toSchemeHom x))
  have hr : Set.range P.toSchemeHom ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.toSchemeHom hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.toSchemeHom := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgNumbers) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact toSchemeHom_comp_structure P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => ValuedPoint.ext ?_⟩
  show specMorphism (g.1 : AlgNumbers →+* AlgNumbers) ≫ P.toSchemeHom = _
  rw [← e, ← Category.assoc, specMorphism, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of AlgNumbers => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end Abc.AbelianVariety

end

namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem eval_specMap_comp {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (specMorphism σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, sectionValue (specMorphism σ ≫ x) U s = σ (sectionValue x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : specMorphism σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (specMorphism σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [sectionValue, sectionValue, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (specMorphism σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end Abc.AbelianVariety

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField
variable {K : AlgNumberField}

theorem finite_torsion_geometricPoint (h : MultiplicationIsogeny) (X : Variety K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := GeometricPoint X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem exists_finset_fixing_points {X : Variety K} {s : Set (GeometricPoint X)} (hs : s.Finite) :
    ∃ S : Finset AlgNumbers, ∀ g : AbsGalois K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : GeometricPoint X => exists_finset_fixing_point P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField
variable {K : AlgNumberField}

abbrev PlaceAbove.InInertiaGroup {w : Place K} (E : PlaceAbove w) (g : AbsGalois K) : Prop :=
  IsFrobeniusPower E.e 1 g.1

end Abc.AbelianVariety

end

end
