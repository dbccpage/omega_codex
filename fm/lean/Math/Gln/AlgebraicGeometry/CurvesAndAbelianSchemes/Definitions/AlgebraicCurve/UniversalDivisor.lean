import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Properties

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicCurve

variable {k : Type u} [Field k]

structure RelEffDivisor (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) where
  I : (pullback c t).IdealSheafData
  isFinite : IsFinite (I.subschemeι ≫ pullback.snd c t)
  flat : Flat (I.subschemeι ≫ pullback.snd c t)
  finrank_eq : ∀ s : T, (I.subschemeι ≫ pullback.snd c t).finrank s = r

@[ext] lemma RelEffDivisor.ext {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)} {r : ℕ}
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {D₁ D₂ : RelEffDivisor C c r T t}
    (h : D₁.I = D₂.I) : D₁ = D₂ := by
  cases D₁; cases D₂; cases h; rfl

noncomputable def mapOnProd {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    {T SymmetricPowerScheme : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t) :
    pullback c t ⟶ pullback c csym :=
  pullback.map c t c csym (𝟙 C) φ (𝟙 (Spec (CommRingCat.of k))) (by simp)
    (by rw [Category.comp_id, hφ])

@[reassoc (attr := simp)]
lemma mapOnProd_fst {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    {T SymmetricPowerScheme : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t) :
    mapOnProd c φ hφ ≫ pullback.fst c csym = pullback.fst c t := by
  simp only [mapOnProd, pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)]
lemma mapOnProd_snd {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    {T SymmetricPowerScheme : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t) :
    mapOnProd c φ hφ ≫ pullback.snd c csym = pullback.snd c t ≫ φ := by
  simp only [mapOnProd, pullback.map, pullback.lift_snd]

lemma isPullback_mapOnProd {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    {T SymmetricPowerScheme : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t) :
    IsPullback (mapOnProd c φ hφ) (pullback.snd c t) (pullback.snd c csym) φ := by
  subst hφ
  refine IsPullback.of_right (h₁₂ := pullback.fst c csym) (v₁₃ := c) (h₂₂ := csym) ?_
    (mapOnProd_snd c φ rfl) (IsPullback.of_hasPullback c csym)
  simpa using IsPullback.of_hasPullback c (φ ≫ csym)

def PullsBack {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)} {r : ℕ}
    {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    (UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) (D' : RelEffDivisor C c r T t) : Prop :=
  UniversalDivisor.I.comap (mapOnProd c φ hφ) = D'.I

section transport

variable {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}

noncomputable def comapSubschemeMap (I : (pullback c csym).IdealSheafData) (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) : (I.comap (mapOnProd c φ hφ)).subscheme ⟶ I.subscheme :=
  (I.comapIso (mapOnProd c φ hφ)).hom ≫ pullback.snd _ _

lemma isPullback_comapSubschemeMap (I : (pullback c csym).IdealSheafData) (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) :
    IsPullback (comapSubschemeMap I φ hφ) (I.comap (mapOnProd c φ hφ)).subschemeι
      I.subschemeι (mapOnProd c φ hφ) := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ (I.comapIso (mapOnProd c φ hφ)) ?_ ?_).flip
  · simp [comapSubschemeMap]
  · simp
  · simp [comapSubschemeMap]

lemma isPullback_comap_snd (I : (pullback c csym).IdealSheafData) (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) :
    IsPullback (comapSubschemeMap I φ hφ)
      ((I.comap (mapOnProd c φ hφ)).subschemeι ≫ pullback.snd c t)
      (I.subschemeι ≫ pullback.snd c csym) φ :=
  (isPullback_comapSubschemeMap I φ hφ).paste_vert (isPullback_mapOnProd c φ hφ)

end transport

noncomputable def RelEffDivisor.pullbackAlong {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of k)} {r : ℕ}
    {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    (UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) : RelEffDivisor C c r T t where
  I := UniversalDivisor.I.comap (mapOnProd c φ hφ)
  isFinite :=
    have := UniversalDivisor.isFinite
    MorphismProperty.of_isPullback (isPullback_comap_snd UniversalDivisor.I φ hφ) ‹_›
  flat :=
    have := UniversalDivisor.flat
    MorphismProperty.of_isPullback (isPullback_comap_snd UniversalDivisor.I φ hφ) ‹_›
  finrank_eq s := by
    have := UniversalDivisor.isFinite
    have := UniversalDivisor.flat
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_comap_snd UniversalDivisor.I φ hφ) s]
    exact UniversalDivisor.finrank_eq (φ s)

theorem pullsBack_pullbackAlong {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {r : ℕ} {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    (UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme)
    (hφ : φ ≫ csym = t) :
    PullsBack UniversalDivisor φ hφ (UniversalDivisor.pullbackAlong φ hφ) := rfl

lemma PullsBack.eq_pullbackAlong {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {r : ℕ} {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    {UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym}
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {φ : T ⟶ SymmetricPowerScheme}
    {hφ : φ ≫ csym = t} {D' : RelEffDivisor C c r T t} (h : PullsBack UniversalDivisor φ hφ D') :
    D' = UniversalDivisor.pullbackAlong φ hφ :=
  RelEffDivisor.ext h.symm

lemma PullsBack.isPullback {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)} {r : ℕ}
    {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    {UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym}
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {φ : T ⟶ SymmetricPowerScheme}
    {hφ : φ ≫ csym = t} {D' : RelEffDivisor C c r T t} (h : PullsBack UniversalDivisor φ hφ D') :
    ∃ ψ : D'.I.subscheme ⟶ UniversalDivisor.I.subscheme,
      IsPullback ψ (D'.I.subschemeι ≫ pullback.snd c t)
        (UniversalDivisor.I.subschemeι ≫ pullback.snd c csym) φ := by
  obtain rfl := h.eq_pullbackAlong
  exact ⟨_, isPullback_comap_snd UniversalDivisor.I φ hφ⟩

lemma RelEffDivisor.pullbackAlong_comp {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of k)} {r : ℕ}
    {SymmetricPowerScheme : Scheme.{u}} {csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)}
    (UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t)
    {T' : Scheme.{u}} {t' : T' ⟶ Spec (CommRingCat.of k)} (φ' : T' ⟶ T)
    (hφ' : φ' ≫ t = t') :
    (UniversalDivisor.pullbackAlong φ hφ).pullbackAlong φ' hφ' =
      UniversalDivisor.pullbackAlong (φ' ≫ φ) (by rw [Category.assoc, hφ, hφ']) := by
  refine RelEffDivisor.ext ?_
  change (UniversalDivisor.I.comap _).comap _ = UniversalDivisor.I.comap _
  rw [← Scheme.IdealSheafData.comap_comp]
  congr 1
  ext <;> simp

structure UnivDivisorPack (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    (SymmetricPowerScheme : Scheme.{u}) (csym : SymmetricPowerScheme ⟶ Spec (CommRingCat.of k)) where
  UniversalDivisor : RelEffDivisor C c r SymmetricPowerScheme csym
  exists_pullsBack : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) [IsIntegral T]
    [LocallyOfFiniteType t] [QuasiCompact t] (D' : RelEffDivisor C c r T t),
    ∃ (φ : T ⟶ SymmetricPowerScheme) (hφ : φ ≫ csym = t), PullsBack UniversalDivisor φ hφ D'
  eq_of_pullsBack : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of k)) [IsReduced T]
    [LocallyOfFiniteType t] [QuasiCompact t] (D' : RelEffDivisor C c r T t)
    (φ₁ φ₂ : T ⟶ SymmetricPowerScheme) (hφ₁ : φ₁ ≫ csym = t) (hφ₂ : φ₂ ≫ csym = t),
    PullsBack UniversalDivisor φ₁ hφ₁ D' → PullsBack UniversalDivisor φ₂ hφ₂ D' → φ₁ = φ₂

end AlgebraicCurve
