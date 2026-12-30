import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors TensorProduct

universe u

namespace FlatteningTheory

def FinType {S : Scheme.{u}} (I : S.IdealSheafData) : Prop :=
  ∀ V : S.affineOpens, (I.ideal V).FG

def IsCartier {S : Scheme.{u}} (I : S.IdealSheafData) : Prop :=
  ∀ x : S, ∃ V : S.affineOpens, x ∈ V.1 ∧ ∃ a ∈ (Γ(S, V.1))⁰, I.ideal V = Ideal.span {a}

structure IsBlowup {S S' : Scheme.{u}} (I : S.IdealSheafData) (b : S' ⟶ S) : Prop where
  cartier : IsCartier (I.comap b)
  univ : ∀ (T : Scheme.{u}) (g : T ⟶ S), IsCartier (I.comap g) → ∃! h : T ⟶ S', h ≫ b = g

def IsAdmissible {S S' : Scheme.{u}} (U : S.Opens) (b : S' ⟶ S) : Prop :=
  ∃ I : S.IdealSheafData, FinType I ∧ (I.support : Set S) = (U : Set S)ᶜ ∧ IsBlowup I b

noncomputable def overPart {S S' X : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (U : S.Opens) :
    (pullback f b).Opens :=
  (pullback.snd f b ≫ b) ⁻¹ᵁ U

noncomputable def strictTransform {S S' X : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (U : S.Opens) :
    (overPart f b U).ι.image ⟶ S' :=
  (overPart f b U).ι.imageι ≫ pullback.snd f b

noncomputable def blowupAlg {A : Type u} [CommRing A] (J : Ideal A) (a : A) :
    Subalgebra A (Localization.Away a) :=
  Algebra.adjoin A {x | ∃ j ∈ J, algebraMap A _ a * x = algebraMap A _ j}

noncomputable def chartMap {S : Scheme.{u}} (I : S.IdealSheafData) (V : S.affineOpens)
    (a : Γ(S, V.1)) : Spec (.of (blowupAlg (I.ideal V) a)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) (blowupAlg (I.ideal V) a))) ≫ V.2.fromSpec

def HasCharts {S S' : Scheme.{u}} (I : S.IdealSheafData) (b : S' ⟶ S) : Prop :=
  ∀ V : S.affineOpens,
    ∃ c : ∀ a : I.ideal V, Spec (.of (blowupAlg (I.ideal V) a.1)) ⟶ S',
      (∀ a, IsOpenImmersion (c a) ∧ c a ≫ b = chartMap I V a.1) ∧
      ∀ T : Set Γ(S, V.1), Ideal.span T = I.ideal V → ∀ y : S', b y ∈ V.1 →
        ∃ a : I.ideal V, a.1 ∈ T ∧ y ∈ Set.range (c a)

def HeadBlowup : Prop :=
  ∀ (S : Scheme.{u}) (I : S.IdealSheafData),
    (∃ (S' : Scheme.{u}) (b : S' ⟶ S), IsBlowup I b) ∧
    ∀ (S' : Scheme.{u}) (b : S' ⟶ S), IsBlowup I b →
      HasCharts I b ∧ (∀ U : S.Opens, Disjoint (U : Set S) I.support → IsIso (b ∣_ U)) ∧
      (FinType I → IsProper b)

def HeadFlatten : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens) (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f], IsCompact (U : Set S) →
    Flat (f ∣_ U) → LocallyOfFinitePresentation (f ∣_ U) →
    ∃ (S' : Scheme.{u}) (b : S' ⟶ S), IsAdmissible U b ∧
      Flat (strictTransform f b U) ∧ LocallyOfFinitePresentation (strictTransform f b U) ∧
      QuasiCompact (strictTransform f b U) ∧ QuasiSeparated (strictTransform f b U)

def HeadOpen : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens) (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f], IsCompact (U : Set S) →
    IsOpenImmersion (f ∣_ U) →
    ∃ (S' : Scheme.{u}) (b : S' ⟶ S), IsAdmissible U b ∧ IsOpenImmersion (strictTransform f b U)

def AdmissibleBlowupDomination : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens) (f : X ⟶ S)
    [IsProper f], IsCompact (U : Set S) → IsIso (f ∣_ U) →
    ∃ (S' : Scheme.{u}) (b : S' ⟶ S), IsAdmissible U b ∧ ∃ g : S' ⟶ X, g ≫ f = b

def Inv {C : Type u} [CommRing C] (J : Ideal C) : Prop :=
  ∃ (J' : Ideal C) (c : C), c ∈ C⁰ ∧ J * J' = Ideal.span {c}

def powTors {D : Type u} [CommRing D] (T : Set D) (N : Type u) [AddCommGroup N] [Module D N] :
    Submodule D N :=
  ⨅ f ∈ T, ⨆ n : ℕ, Submodule.torsionBy D N (f ^ n)

def HeadModule : Prop :=
  ∀ (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M] [Module.Finite B M]
    (I : Ideal A), I.FG →
    (∀ f ∈ I, Module.Flat A (LocalizedModule (Submonoid.powers f) M) ∧
      Module.FinitePresentation (Localization.Away (algebraMap A B f))
        (LocalizedModule (Submonoid.powers (algebraMap A B f)) M)) →
    ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ (∃ n, I ^ n ≤ J) ∧
      ∀ (C D : Type u) [CommRing C] [CommRing D] [Algebra A C] [Algebra A D] [Algebra B D]
        [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] [SMulCommClass B C D]
        [Algebra.IsPushout A B C D], Inv (J.map (algebraMap A C)) →
        Module.Flat C ((D ⊗[B] M) ⧸ powTors (algebraMap A D '' I) (D ⊗[B] M)) ∧
        Module.FinitePresentation D ((D ⊗[B] M) ⧸ powTors (algebraMap A D '' I) (D ⊗[B] M))

def Top : Prop :=
  HeadBlowup.{u} ∧ HeadFlatten.{u} ∧ HeadOpen.{u} ∧ AdmissibleBlowupDomination.{u} ∧ HeadModule.{u}

end FlatteningTheory
