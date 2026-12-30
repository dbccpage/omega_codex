import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.CertificateBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

def kerSubschemeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem kerSubschemeIso_hom_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem kerSubschemeIso_inv_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← kerSubschemeIso_hom_comp f, Iso.inv_hom_id_assoc]

namespace MarkedTriple

def pullbackAlong (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structMap := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem pullbackAlong_base (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).base = T.base := rfl

@[simp] theorem pullbackAlong_scheme (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).scheme = Y := rfl

@[simp] theorem pullbackAlong_mult (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).mult = T.mult := rfl

theorem pullbackAlong_structMap (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).structMap = q := rfl

theorem pullbackAlong_ideal (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).ideal = T.ideal.comap h := rfl

theorem pullbackAlong_boundary (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def baseChange (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    MarkedTriple.{u} where
  base := L
  scheme := pullback T.structMap (specMapField T.base L f)
  structMap := pullback.snd T.structMap (specMapField T.base L f)
  ideal := T.ideal.comap (pullback.fst T.structMap (specMapField T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.structMap (specMapField T.base L f)))

@[simp] theorem baseChange_base (T : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChange L f).base = L := rfl

@[simp] theorem baseChange_mult (T : MarkedTriple.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChange L f).mult = T.mult := rfl

theorem baseChange_scheme (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).scheme = pullback T.structMap (specMapField T.base L f) := rfl

theorem baseChange_structMap (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).structMap = pullback.snd T.structMap (specMapField T.base L f) := rfl

theorem baseChange_ideal (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).ideal =
      T.ideal.comap (pullback.fst T.structMap (specMapField T.base L f)) := rfl

theorem baseChange_boundary (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.structMap (specMapField T.base L f))) := rfl

def subst (T : MarkedTriple.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structMap := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem subst_base (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem subst_scheme (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem subst_mult (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem subst_structMap (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).structMap = q := rfl

theorem subst_ideal (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem subst_boundary (T : MarkedTriple.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def withBoundary (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  structMap := T.structMap
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem withBoundary_base (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).base = T.base := rfl

@[simp] theorem withBoundary_scheme (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).scheme = T.scheme := rfl

@[simp] theorem withBoundary_structMap (T : MarkedTriple.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).structMap = T.structMap := rfl

@[simp] theorem withBoundary_ideal (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).ideal = T.ideal := rfl

@[simp] theorem withBoundary_mult (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).mult = T.mult := rfl

@[simp] theorem withBoundary_boundary (T : MarkedTriple.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).boundary = E := rfl

@[simp] theorem withBoundary_dim (T : MarkedTriple.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).dim = T.dim := rfl

@[simp] theorem withBoundary_self (T : MarkedTriple.{u}) :
    T.withBoundary T.boundary = T := rfl

def nontrivialPart {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def BoundaryEquiv {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  nontrivialPart E = nontrivialPart E'

theorem boundaryEquiv_iff {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    BoundaryEquiv E E' ↔ nontrivialPart E = nontrivialPart E' := Iff.rfl

theorem BoundaryEquiv.refl {X : Scheme.{u}} (E : List X.IdealSheafData) :
    BoundaryEquiv E E := rfl

theorem BoundaryEquiv.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : BoundaryEquiv E E') : BoundaryEquiv E' E := Eq.symm h

theorem BoundaryEquiv.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : BoundaryEquiv E E') (h' : BoundaryEquiv E' E'') : BoundaryEquiv E E'' := Eq.trans h h'

theorem nontrivialPart_append {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    nontrivialPart (A ++ B) = nontrivialPart A ++ nontrivialPart B := by
  simp [nontrivialPart, List.filter_append]

theorem BoundaryEquiv.append {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : BoundaryEquiv L₁ L₁') (h₂ : BoundaryEquiv L₂ L₂') :
    BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : nontrivialPart L₁ = nontrivialPart L₁' := h₁
  have e₂ : nontrivialPart L₂ = nontrivialPart L₂' := h₂
  show nontrivialPart (L₁ ++ L₂) = nontrivialPart (L₁' ++ L₂')
  rw [nontrivialPart_append, nontrivialPart_append, e₁, e₂]

private theorem nontrivialPart_map_nontrivialPart {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    nontrivialPart ((nontrivialPart L).map f) = nontrivialPart (L.map f) := by
  have hcons_top : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, nontrivialPart (a :: M) = nontrivialPart M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [nontrivialPart, hb]
  have hcons_ne : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, nontrivialPart (a :: M) = a :: nontrivialPart M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [nontrivialPart, hb]
  induction L with
  | nil => simp [nontrivialPart]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have hfa : f a = ⊤ := by rw [ha]; exact hf
      rw [hcons_top ha L, List.map_cons, hcons_top hfa (L.map f), ih]
    · by_cases hfa : f a = ⊤
      · rw [hcons_ne ha L, List.map_cons, List.map_cons,
          hcons_top hfa ((nontrivialPart L).map f), hcons_top hfa (L.map f), ih]
      · rw [hcons_ne ha L, List.map_cons, List.map_cons,
          hcons_ne hfa ((nontrivialPart L).map f), hcons_ne hfa (L.map f), ih]

theorem BoundaryEquiv.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : BoundaryEquiv L L') :
    BoundaryEquiv (L.map f) (L'.map f) := by
  have e : nontrivialPart L = nontrivialPart L' := h
  show nontrivialPart (L.map f) = nontrivialPart (L'.map f)
  rw [← nontrivialPart_map_nontrivialPart f hf L, ← nontrivialPart_map_nontrivialPart f hf L', e]

def ValidBoundaryReplacement : Prop :=
  ∀ (T : MarkedTriple.{u}) (E' : List T.scheme.IdealSheafData), T.Valid →
    BoundaryEquiv T.boundary E' → (T.withBoundary E').Valid

def OrderBounded (T : MarkedTriple.{u}) : Prop :=
  ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)

theorem orderBounded_iff (T : MarkedTriple.{u}) :
    T.OrderBounded ↔ ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def DBalanced (T : MarkedTriple.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hft
  haveI : IsNoetherianRing T.base := inferInstance
  IsDBalanced T.base T.structMap T.ideal T.mult

end MarkedTriple

namespace MarkedBlowupSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundaryLocus (s : MarkedBlowupSeq p I m E) (t : ℕ) : Set ↥(s.toBlowupSeq.obj t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSeq.obj t)))

theorem mem_boundaryLocus_iff (s : MarkedBlowupSeq p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSeq.obj t)) :
    x ∈ s.boundaryLocus t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toBlowupSeq.obj t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSeq.obj t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSeq.obj t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem mem_boundaryLocus_iff_get (s : MarkedBlowupSeq p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSeq.obj t)) :
    x ∈ s.boundaryLocus t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSeq.obj t)) := by
  rw [mem_boundaryLocus_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def otherBoundaryLocus (s : MarkedBlowupSeq p I m E) (j t : ℕ) :
    Set ↥(s.toBlowupSeq.obj t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toBlowupSeq.obj t))

theorem mem_otherBoundaryLocus_iff (s : MarkedBlowupSeq p I m E) (j t : ℕ)
    (x : ↥(s.toBlowupSeq.obj t)) :
    x ∈ s.otherBoundaryLocus j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSeq.obj t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSeq.obj t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSeq.obj t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem otherBoundaryLocus_subset_boundaryLocus (s : MarkedBlowupSeq p I m E) (j t : ℕ) :
    s.otherBoundaryLocus j t ⊆ s.boundaryLocus t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (mem_otherBoundaryLocus_iff s j t x).mp hx
  exact (mem_boundaryLocus_iff_get s t x).mpr ⟨i, hxi⟩

end MarkedBlowupSeq

structure IsMaxOrderRedSpec (P : ℕ → Prop) (A B : Principalization.{u}) : Prop where
  cert : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ i, i < (A T).toBlowupSeq.length →
      PrincCert ((A T).toBlowupSeq.obj i) ((A T).stageMap i) ((A T).ideal i) T.mult
        ((A T).boundaryLocus i) ((A T).toBlowupSeq.center i)
  orderRed_equiv : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    T.boundary = [] → T.OrderBounded →
    (A T).toBlowupSeq.Equiv (B T).toBlowupSeq
  base_change : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  base_change_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  center_nonempty : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ i, i < (A T).toBlowupSeq.length →
      (((A T).toBlowupSeq.center i).support : Set ↥((A T).toBlowupSeq.obj i)).Nonempty
  resolves : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → (A T).Resolves
  smooth_pullback : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').Valid →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      IsPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  smooth_pullback_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').Valid →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      IsStrictPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  trivial_of_coSupport_empty : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    coSupport T.ideal T.mult = ∅ → (A T).toBlowupSeq.length = 0

theorem isMaxOrderRedSpec_of_empty (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : Principalization.{u}) : IsMaxOrderRedSpec P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsMaxOrderRedSpec.mono {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedSpec P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsMaxOrderRedSpec Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.orderRed_equiv T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' hBE hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' hBE hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' hBE hV' hQ'
    exact hs.base_change_strict T hV (hQP _ hQ) L f E' hBE hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.resolves T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' hBE hV' hQ'
    exact hs.smooth_pullback T hV (hQP _ hQ) Y q h hq E' hBE hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' hBE hV' hQ'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) Y q h hq E' hBE hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ)

theorem IsMaxOrderRedSpec.pullback_of_smooth {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim) :
    IsPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq :=
  hs.smooth_pullback T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP'

theorem IsMaxOrderRedSpec.strictPullback_of_smooth {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim) :
    IsStrictPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.smooth_pullback_strict T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP'

theorem IsMaxOrderRedSpec.pullback_of_baseChange {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim) :
    IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change T hV hP L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP'

theorem IsMaxOrderRedSpec.strictPullback_of_baseChange {P : ℕ → Prop}
    {A B : Principalization.{u}} (hs : IsMaxOrderRedSpec P A B) (T : MarkedTriple.{u})
    (hV : T.Valid) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change_strict T hV hP L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP'

structure IsMaxOrderRedCertSpec (P : ℕ → Prop) (A B : Principalization.{u}) : Prop
    extends IsMaxOrderRedSpec P A B where
  final_coSupport_empty : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    coSupport ((A T).ideal (A T).toBlowupSeq.length) T.mult = ∅
  principalizationField1 : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
    ∀ t, t < (A T).toBlowupSeq.length →
      ∃ J : ((A T).toBlowupSeq.obj t).IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥((A T).toBlowupSeq.obj t), x ∉ (A T).boundaryLocus t →
          ∃ V : ((A T).toBlowupSeq.obj t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        PrincCert ((A T).toBlowupSeq.obj t) ((A T).stageMap t) J T.mult
          ((A T).boundaryLocus t) ((A T).toBlowupSeq.center t)

theorem isMaxOrderRedCertSpec_of_empty (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : Principalization.{u}) : IsMaxOrderRedCertSpec P A B :=
  ⟨isMaxOrderRedSpec_of_empty P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem IsMaxOrderRedCertSpec.mono {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedCertSpec P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsMaxOrderRedCertSpec Q A B :=
  ⟨hs.toIsMaxOrderRedSpec.mono Q hQP,
    fun T hV hQ => hs.final_coSupport_empty T hV (hQP _ hQ),
    fun T hV hQ => hs.principalizationField1 T hV (hQP _ hQ)⟩

structure IsOrderRedSpec (P : ℕ → Prop) (A B : Principalization.{u}) : Prop where
  cert : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ i, i < (A T).toBlowupSeq.length →
      OrderCert ((A T).toBlowupSeq.obj i) ((A T).stageMap i) ((A T).ideal i) T.mult
        ((A T).boundaryLocus i) ((A T).toBlowupSeq.center i)
  base_change : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      ((T.baseChange L f).withBoundary E').OrderBounded →
      IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  base_change_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      ((T.baseChange L f).withBoundary E').OrderBounded →
      IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  pushforward : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
      IsSmoothDivisor T.structMap (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).Valid →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = imageIdeal e J →
      IsPushforwardSeq e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toBlowupSeq
        (A T).toBlowupSeq
  order_le : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ i, i ≤ (A T).toBlowupSeq.length →
      ∀ x : ↥((A T).toBlowupSeq.obj i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ i, i < (A T).toBlowupSeq.length →
      (((A T).toBlowupSeq.center i).support : Set ↥((A T).toBlowupSeq.obj i)).Nonempty
  resolves : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded → (A T).Resolves
  smooth_pullback : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').Valid →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBounded →
      IsPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  smooth_pullback_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').Valid →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBounded →
      IsStrictPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  trivial_of_coSupport_empty : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim → T.OrderBounded →
    coSupport T.ideal T.mult = ∅ → (A T).toBlowupSeq.length = 0

theorem isOrderRedSpec_of_empty (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : Principalization.{u}) : IsOrderRedSpec P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsOrderRedSpec.mono {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsOrderRedSpec P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsOrderRedSpec Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' hBE hV' hQ' hO'
    exact hs.base_change T hV (hQP _ hQ) hO L f E' hBE hV' (hQP _ hQ') hO'
  · intro T hV hQ hO L _ _ f E' hBE hV' hQ' hO'
    exact hs.base_change_strict T hV (hQP _ hQ) hO L f E' hBE hV' (hQP _ hQ') hO'
  · intro T hV hQ hO hb hm Y q e _ hq hsd J hV' hdim hid
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq hsd J hV' hdim hid
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.resolves T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' hBE hV' hQ' hO'
    exact hs.smooth_pullback T hV (hQP _ hQ) hO Y q h hq E' hBE hV' (hQP _ hQ') hO'
  · intro T hV hQ hO Y q h _ _ hq E' hBE hV' hQ' hO'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) hO Y q h hq E' hBE hV' (hQP _ hQ') hO'
  · intro T hV hQ hO
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ) hO

theorem IsOrderRedSpec.pullback_of_smooth {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : T.OrderBounded) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).OrderBounded) :
    IsPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.smooth_pullback T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP' hO'

theorem IsOrderRedSpec.strictPullback_of_smooth {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : T.OrderBounded) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).OrderBounded) :
    IsStrictPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.smooth_pullback_strict T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP' hO'

theorem IsOrderRedSpec.pullback_of_baseChange {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : T.OrderBounded) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim)
    (hO' : (T.baseChange L f).OrderBounded) :
    IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change T hV hP hO L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP' hO'

theorem IsOrderRedSpec.strictPullback_of_baseChange {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : T.OrderBounded) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim)
    (hO' : (T.baseChange L f).OrderBounded) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change_strict T hV hP hO L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) hV' hP' hO'

structure IsDivisorRedSpec (P : ℕ → Prop) (j : ℕ) (A B : Principalization.{u}) : Prop where
  base_change : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      E'.take (j + 1) = (T.baseChange L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChange L f).withBoundary E').Valid,
      P ((T.baseChange L f).withBoundary E').dim →
      ((T.baseChange L f).withBoundary E').OrderBounded →
      ((T.baseChange L f).withBoundary E').DBalanced hV'.locallyOfFiniteType →
      j < ((T.baseChange L f).withBoundary E').boundary.length →
      IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  base_change_strict : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      E'.take (j + 1) = (T.baseChange L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChange L f).withBoundary E').Valid,
      P ((T.baseChange L f).withBoundary E').dim →
      ((T.baseChange L f).withBoundary E').OrderBounded →
      ((T.baseChange L f).withBoundary E').DBalanced hV'.locallyOfFiniteType →
      j < ((T.baseChange L f).withBoundary E').boundary.length →
      IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (A ((T.baseChange L f).withBoundary E')).toBlowupSeq (A T).toBlowupSeq
  order_le : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i ≤ (A T).toBlowupSeq.length →
      ∀ x : ↥((A T).toBlowupSeq.obj i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i < (A T).toBlowupSeq.length →
      (((A T).toBlowupSeq.center i).support : Set ↥((A T).toBlowupSeq.obj i)).Nonempty
  pushforward : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).Valid →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      IsPushforwardSeq (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toBlowupSeq
        (A T).toBlowupSeq
  shape : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toBlowupSeq.obj t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toBlowupSeq.length, IsSmoothDivisor ((A T).stageMap t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toBlowupSeq.isoZero.hom ∧
      (∀ t < (A T).toBlowupSeq.length,
        (((A T).toBlowupSeq.center t).support : Set ↥((A T).toBlowupSeq.obj t)) ⊆
          (((D t).support : Set ↥((A T).toBlowupSeq.obj t)))) ∧
      (b = true →
        0 < (A T).toBlowupSeq.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toBlowupSeq.center 0).support : Set ↥((A T).toBlowupSeq.obj 0)))) ∧
        D 1 = (D 0).comap ((A T).toBlowupSeq.blowupMap 0)) ∧
      (∀ t < (A T).toBlowupSeq.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = strictTransform ((A T).toBlowupSeq.blowupMap t)
          ((A T).toBlowupSeq.center t) (D t)) ∧
      (coSupport (A T).finalIdeal T.mult ∩
        (((D (A T).toBlowupSeq.length).support :
          Set ↥((A T).toBlowupSeq.obj (A T).toBlowupSeq.length)))) = ∅ ∧
      (∀ t < (A T).toBlowupSeq.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          NonzeroOnComponents J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).otherBoundaryLocus j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          PrincCert (D t).subscheme ((D t).subschemeι ≫ (A T).stageMap t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).otherBoundaryLocus j t)
            (((A T).toBlowupSeq.center t).comap (D t).subschemeι))
  smooth_pullback : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBounded →
      ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      IsPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  smooth_pullback_strict : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim → T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBounded →
      ((T.pullbackAlong Y q h).withBoundary E').DBalanced hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      IsStrictPullbackSeq h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq
        (A T).toBlowupSeq
  trivial_of_coSupport_empty : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), P T.dim →
    T.OrderBounded → T.DBalanced hV.locallyOfFiniteType → j < T.boundary.length →
    coSupport T.ideal T.mult = ∅ → (A T).toBlowupSeq.length = 0

theorem isDivisorRedSpec_of_empty (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : Principalization.{u}) : IsDivisorRedSpec P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IsDivisorRedSpec.mono {P : ℕ → Prop} {j : ℕ} {A B : Principalization.{u}}
    (hs : IsDivisorRedSpec P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsDivisorRedSpec Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' hBE hTake hV' hQ' hO' hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' hBE hTake hV' (hQP _ hQ') hO' hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' hBE hTake hV' hQ' hO' hD' hj'
    exact hs.base_change_strict T hV (hQP _ hQ) hO hD hj L f E' hBE hTake hV' (hQP _ hQ') hO'
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim hid
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim hid
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' hBE hTake hV' hQ' hO' hD' hj'
    exact hs.smooth_pullback T hV (hQP _ hQ) hO hD hj Y q h hq E' hBE hTake hV' (hQP _ hQ')
      hO' hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' hBE hTake hV' hQ' hO' hD' hj'
    exact hs.smooth_pullback_strict T hV (hQP _ hQ) hO hD hj Y q h hq E' hBE hTake hV'
      (hQP _ hQ') hO' hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.trivial_of_coSupport_empty T hV (hQP _ hQ) hO hD hj hcs

theorem IsDivisorRedSpec.pullback_of_smooth {P : ℕ → Prop} {j : ℕ}
    {A B : Principalization.{u}} (hs : IsDivisorRedSpec P j A B) (T : MarkedTriple.{u})
    (hV : T.Valid) (hP : P T.dim) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).OrderBounded)
    (hD' : (T.pullbackAlong Y q h).DBalanced hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    IsPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.smooth_pullback T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) rfl hV' hP' hO' hD' hj'

theorem IsDivisorRedSpec.strictPullback_of_smooth {P : ℕ → Prop} {j : ℕ}
    {A B : Principalization.{u}} (hs : IsDivisorRedSpec P j A B) (T : MarkedTriple.{u})
    (hV : T.Valid) (hP : P T.dim) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structMap = q)
    (hV' : (T.pullbackAlong Y q h).Valid) (hP' : P (T.pullbackAlong Y q h).dim)
    (hO' : (T.pullbackAlong Y q h).OrderBounded)
    (hD' : (T.pullbackAlong Y q h).DBalanced hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    IsStrictPullbackSeq h (A (T.pullbackAlong Y q h)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.smooth_pullback_strict T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (MarkedTriple.BoundaryEquiv.refl _) rfl hV' hP' hO' hD' hj'

theorem IsDivisorRedSpec.pullback_of_baseChange {P : ℕ → Prop} {j : ℕ}
    {A B : Principalization.{u}} (hs : IsDivisorRedSpec P j A B) (T : MarkedTriple.{u})
    (hV : T.Valid) (hP : P T.dim) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim)
    (hO' : (T.baseChange L f).OrderBounded)
    (hD' : (T.baseChange L f).DBalanced hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChange L f).boundary.length) :
    IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change T hV hP hO hD hj L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) rfl hV' hP' hO' hD' hj'

theorem IsDivisorRedSpec.strictPullback_of_baseChange {P : ℕ → Prop} {j : ℕ}
    {A B : Principalization.{u}} (hs : IsDivisorRedSpec P j A B) (T : MarkedTriple.{u})
    (hV : T.Valid) (hP : P T.dim) (hO : T.OrderBounded)
    (hD : T.DBalanced hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange L f).Valid) (hP' : P (T.baseChange L f).dim)
    (hO' : (T.baseChange L f).OrderBounded)
    (hD' : (T.baseChange L f).DBalanced hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChange L f).boundary.length) :
    IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (A (T.baseChange L f)).toBlowupSeq (A T).toBlowupSeq := by
  exact hs.base_change_strict T hV hP hO hD hj L f (T.baseChange L f).boundary
    (MarkedTriple.BoundaryEquiv.refl _) rfl hV' hP' hO' hD' hj'

structure IsDivisorShiftSpec (P : ℕ → Prop) (A : ℕ → Principalization.{u}) : Prop where
  shift : ∀ (T : MarkedTriple.{u}), P T.dim → T.OrderBounded →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap, T.DBalanced hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv E₁ E₁' → MarkedTriple.BoundaryEquiv E₂ E₂' →
      (T.withBoundary (E₁ ++ D :: E₂)).Valid →
      (T.withBoundary (E₁' ++ D :: E₂')).Valid →
      ((A E₁.length) (T.withBoundary (E₁ ++ D :: E₂))).toBlowupSeq.Equiv
        ((A E₁'.length) (T.withBoundary (E₁' ++ D :: E₂'))).toBlowupSeq

theorem isDivisorShiftSpec_of_empty (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → Principalization.{u}) : IsDivisorShiftSpec P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem IsDivisorShiftSpec.mono {P : ℕ → Prop} {A : ℕ → Principalization.{u}}
    (hs : IsDivisorShiftSpec P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IsDivisorShiftSpec Q A := by
  refine ⟨?_⟩
  intro T hQd hO hft hD E₁ E₂ E₁' E₂' D hBE1 hBE2 hV hV'
  exact hs.shift T (hQP _ hQd) hO hft hD E₁ E₂ E₁' E₂' D hBE1 hBE2 hV hV'

def HasPrincCert (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), PrincCert W q I m Mem Z

theorem hasPrincCert_iff (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    HasPrincCert k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), PrincCert W q I m Mem Z := Iff.rfl

theorem hasPrincCert_of_princCert {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : PrincCert W q I m Mem Z) : HasPrincCert k W I m Mem Z :=
  ⟨q, h⟩

theorem hasPrincCert_of_support_subset_memory {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    HasPrincCert k W I m Mem Z :=
  ⟨q, PrincCert.memory h⟩

theorem hasPrincCert_of_two_le {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : HasPrincCert k W I m Mem Z :=
  ⟨q, PrincCert.large hm⟩

theorem hasPrincCert_mono_memory {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem Mem' : Set ↥W} {Z : W.IdealSheafData}
    (h : HasPrincCert k W I m Mem Z) (hsub : Mem ⊆ Mem') : HasPrincCert k W I m Mem' Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, princCert_mono_memory hsub hq⟩

theorem IsMaxOrderRedSpec.hasPrincCert {P : ℕ → Prop} {A B : Principalization.{u}}
    (hs : IsMaxOrderRedSpec P A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toBlowupSeq.length) :
    HasPrincCert T.base ((A T).toBlowupSeq.obj t) ((A T).ideal t) T.mult
      ((A T).boundaryLocus t) ((A T).toBlowupSeq.center t) :=
  ⟨(A T).stageMap t, hs.cert T hV hP t ht⟩

end Hironaka
