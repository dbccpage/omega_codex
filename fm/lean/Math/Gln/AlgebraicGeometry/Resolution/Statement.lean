import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartier (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsEffectiveCartier (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure BlowupSeq (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  tower : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : tower.obj (op 0) ≅ X
  center : ∀ i : ℕ, (tower.obj (op i)).IdealSheafData
  isBlowup : ∀ i : ℕ, i < length →
    IsBlowup (tower.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace BlowupSeq

variable {X : Scheme.{u}}

abbrev obj (s : BlowupSeq X) (i : ℕ) : Scheme.{u} := s.tower.obj (op i)

def down (s : BlowupSeq X) {i i' : ℕ} (h : i ≤ i') : s.obj i' ⟶ s.obj i :=
  s.tower.map (homOfLE h).op

def blowupMap (s : BlowupSeq X) (i : ℕ) : s.obj (i + 1) ⟶ s.obj i :=
  s.down (Nat.le_succ i)

def structMap (s : BlowupSeq X) (i : ℕ) : s.obj i ⟶ X :=
  s.down (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : BlowupSeq X) : Scheme.{u} := s.obj s.length

def topMap (s : BlowupSeq X) : s.top ⟶ X := s.structMap s.length

theorem structMap_down (s : BlowupSeq X) {i i' : ℕ} (h : i ≤ i') :
    s.down h ≫ s.structMap i = s.structMap i' :=
  Eq.trans (Category.assoc (s.down h) (s.down (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.down h ≫ s.down (Nat.zero_le i) = s.down (Nat.zero_le i') from
        (s.tower.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullbackMap (s : BlowupSeq X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.structMap i') ⟶ pullback φ (s.structMap i) :=
  pullback.map φ (s.structMap i') φ (s.structMap i) (𝟙 X') (s.down h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.structMap i')).trans (s.structMap_down h).symm)

def CentersOver (s : BlowupSeq X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.structMap i).base x ∈ S

end BlowupSeq

def singularLocus {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def reducedPreimage {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def IsRegularSystemOfParameters (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def ResolutionDef8 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsPullbackSeq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSeq X') (s : BlowupSeq X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.obj i) (pullback φ (s.structMap (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.structMap (r i)) = s'.structMap i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.blowupMap i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullbackMap φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.structMap (r i))))

abbrev specMapExt (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev baseChange {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (specMapExt k K)

abbrev baseChangeProj {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : baseChange p K ⟶ X :=
  pullback.fst p (specMapExt k K)

abbrev baseChangeStructMap {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    baseChange p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (specMapExt k K)

abbrev ResolutionRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    BlowupSeq X

def IsResolutionRule (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).topMap ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).topMap ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).topMap f.smoothLocus) ∧
    Dense ((R k X f).topMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).CentersOver ((singularLocus f : TopologicalSpace.Closeds X) : Set X) ∧
    ResolutionDef8 (reducedPreimage (R k X f).topMap (singularLocus f))

def IsSmoothOfRelDimFunctorial (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → IsPullbackSeq φ (R k X' f') (R k X f)

def IsFieldFunctorial (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChange f K)],
    IsPullbackSeq (baseChangeProj f K)
      (R K (baseChange f K) (baseChangeStructMap f K)) (R k X f)

def StrongResolutionOfSingularitiesCharZeroRelDim : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R

def WeakResolutionOfSingularitiesCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end Hironaka

end

end
