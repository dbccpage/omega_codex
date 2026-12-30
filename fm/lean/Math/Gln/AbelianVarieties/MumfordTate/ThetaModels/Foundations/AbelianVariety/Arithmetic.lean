import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace Abc.AbelianVariety.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev specOfHom (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem specOfHom_comp (f : R →+* S) (g : S →+* T) :
    specOfHom (g.comp f) = specOfHom g ≫ specOfHom f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specOfHom_injective {f g : R →+* S} (h : specOfHom f = specOfHom g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_eq_specOfHom (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = specOfHom f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem eq_of_specOfHom_comp_openImmersion {w w' : R →+* S}
    (h : specOfHom w ≫ ι = specOfHom w' ≫ ι) : w = w' :=
  specOfHom_injective ((cancel_mono ι).1 h)

theorem exists_specOfHom_of_range_subset (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = specOfHom w ≫ ι := by
  obtain ⟨w, hw⟩ := exists_eq_specOfHom (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem exists_specOfHom_of_closedPoint_mem [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = specOfHom w ≫ ι := by
  refine exists_specOfHom_of_range_subset ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem exists_fraction_of_basicOpen (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, specOfHom z ≫ h = specOfHom w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    exists_specOfHom_of_range_subset ι (specOfHom (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [specOfHom_comp, Category.assoc, ← hρ, ← Category.assoc, ← specOfHom_comp,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem exists_basicOpen_subset_map_eq_one {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem exists_basicOpen_subset {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure AffineChart {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [imm : IsOpenImmersion ι]
  comp : ι ≫ s = specOfHom (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] AffineChart.ring AffineChart.alg AffineChart.imm

theorem exists_finite_chart_cover {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → AffineChart s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : AffineChart s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := exists_eq_specOfHom (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (specOfHom a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem exists_lift_valuationSubring {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = specOfHom (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = specOfHom O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, specOfHom a, ⟨h.trans (specOfHom_comp _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end Abc.AbelianVariety.Affine

namespace Abc.Arithmetic

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def fixerSubgroup (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev Qbar := AlgebraicClosure ℚ

abbrev QbarSubfield := IntermediateField ℚ Qbar

noncomputable abbrev AbsoluteGalois (k : QbarSubfield) := fixerSubgroup (k : Set Qbar)

def IsResiduePower {p : ℕ} [Fact p.Prime] (e : Qbar →+* PadicAlgCl p) (q : ℕ) (g : RingAut Qbar) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AbelianScheme (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianScheme.grp AbelianScheme.proper AbelianScheme.integral

section Rings
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spectrumMap (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spectrumOver (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spectrumMap i)

noncomputable def spectrumHom {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spectrumOver i' ⟶ spectrumOver i :=
  Over.homMk (spectrumMap ψ) (by
    simp only [Over.mk_hom, spectrumMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Rings

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AbelianScheme F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def RationalPoint (A : AbelianScheme F) (i : F →+* R) : Type := Additive (spectrumOver i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbelianScheme F) (i : F →+* R) : AddCommGroup (RationalPoint A i) :=
  inferInstanceAs (AddCommGroup (Additive (spectrumOver i ⟶ A.X)))

def RationalPoint.toOverHom {A : AbelianScheme F} {i : F →+* R} (P : RationalPoint A i) :
    spectrumOver i ⟶ A.X := Additive.toMul P

noncomputable def RationalPoint.toSchemeHom {A : AbelianScheme F} {i : F →+* R}
    (P : RationalPoint A i) : Spec (.of R) ⟶ A.X.left :=
  P.toOverHom.left

theorem RationalPoint.ext {A : AbelianScheme F} {i : F →+* R} {P Q : RationalPoint A i}
    (h : P.toSchemeHom = Q.toSchemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.toOverHom) (g := Q.toOverHom) h

noncomputable def RationalPoint.mapRing (A : AbelianScheme F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : RationalPoint A i →+ RationalPoint A i' where
  toFun P := Additive.ofMul (spectrumHom ψ h ≫ P.toOverHom)
  map_zero' := MonObj.comp_one (spectrumHom ψ h)
  map_add' P Q := MonObj.comp_mul (spectrumHom ψ h) P.toOverHom Q.toOverHom

noncomputable def krullDimension (A : AbelianScheme F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : QbarSubfield}

abbrev AlgebraicPoint (A : AbelianScheme K) : Type := RationalPoint A (algebraMap K Qbar)

theorem absGalois_comp_algebraMap (g : AbsoluteGalois K) :
    (g.1 : Qbar →+* Qbar).comp (algebraMap K Qbar) = algebraMap K Qbar :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbelianScheme K) :
    DistribMulAction (AbsoluteGalois K) (AlgebraicPoint A) where
  smul g P := RationalPoint.mapRing A (g.1 : Qbar →+* Qbar) (absGalois_comp_algebraMap g) P
  one_smul P := by
    apply RationalPoint.ext
    show spectrumMap (RingHom.id Qbar) ≫ P.toSchemeHom = _
    simp [spectrumMap]
  mul_smul g h P := by
    apply RationalPoint.ext
    show spectrumMap ((g.1 : Qbar →+* Qbar).comp (h.1 : Qbar →+* Qbar)) ≫ P.toSchemeHom =
      spectrumMap (g.1 : Qbar →+* Qbar) ≫ spectrumMap (h.1 : Qbar →+* Qbar) ≫ P.toSchemeHom
    simp [spectrumMap]
  smul_zero g := map_zero (RationalPoint.mapRing A _ (absGalois_comp_algebraMap g))
  smul_add g := map_add (RationalPoint.mapRing A _ (absGalois_comp_algebraMap g))

abbrev PrimePlace (K : QbarSubfield) := HeightOneSpectrum (𝓞 K)

structure PlaceOver (w : PrimePlace K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : Qbar →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Qbar)‖ < 1

attribute [instance] PlaceOver.prime

def PrimeDivides (w : PrimePlace K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def InInertia (w : PrimePlace K) (g : AbsoluteGalois K) : Prop :=
  ∃ E : PlaceOver w, IsResiduePower E.e 1 g.1

def FixesPrimeToTorsion (A : AbelianScheme K) (w : PrimePlace K) (g : AbsoluteGalois K) : Prop :=
  ∀ (n : ℕ) (P : AlgebraicPoint A), ¬ PrimeDivides w n → n • P = 0 → g • P = P

def TorsionUnramified (A : AbelianScheme K) (w : PrimePlace K) : Prop :=
  ∀ g, InInertia w g → FixesPrimeToTorsion A w g

open Classical in
noncomputable def valueAt {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsExponentialMap {F : QbarSubfield} {X : AbelianScheme F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ RationalPoint X σ) : Prop where
  surj : Function.Surjective u
  hol : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => valueAt (u z).toSchemeHom V s) {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => valueAt (u z).toSchemeHom U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end Abc.Arithmetic
