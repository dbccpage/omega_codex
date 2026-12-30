import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StrictPullbackSeq

theorem smooth_comp {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : BlowupSeq X'} {s : BlowupSeq X} (D : StrictPullbackSeq g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.structMap i) (s.structMap i) g :=
    isPullback_structMap_of_isPullback_blowupMap g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end StrictPullbackSeq

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_congr_index (u : MarkedBlowupData p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem ideal_congr_index (u : MarkedBlowupData p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem boundary_congr_index (u : MarkedBlowupData p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end MarkedBlowupData

theorem IsStrictPullbackSeq.of_eq {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : BlowupSeq X'}
    {C₁ C₂ : BlowupSeq X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : IsStrictPullbackSeq φ B₁ C₁) : IsStrictPullbackSeq φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem StrictPullbackSeq.nonempty_of_eq {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSeq X'} {s s' : BlowupSeq X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (StrictPullbackSeq g t s)) : Nonempty (StrictPullbackSeq g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace CallStep

@[reducible] noncomputable def pbTriple (S : MarkedTriple.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : MarkedTriple.{u} :=
  S.pullbackAlong Y (g ≫ S.structMap) g

variable (S : MarkedTriple.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
  (t : MarkedBlowupData (pbTriple S g).structMap (pbTriple S g).ideal (pbTriple S g).mult
      (pbTriple S g).boundary)
  (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)

include D in
theorem pbLength_eq : t.length = s.length :=
  D.length_eq

noncomputable def pbTopMap : t.obj t.length ⟶ s.obj s.length :=
  D.topMap

theorem pbTopMap_eq : pbTopMap S g s t D = D.topMap := rfl

@[reducible] noncomputable def pbExtra (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (pbTopMap S g s t D))

private theorem eqToHom_comp_structMap {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.obj n) h) ≫ s.structMap b = s.structMap a := by
  subst h
  simp

private theorem topMap_comp_structMap {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X} (D : StrictPullbackSeq g t s) :
    D.topMap ≫ s.structMap s.length = t.structMap t.length ≫ g := by
  have key := isPullback_structMap_of_isPullback_blowupMap g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [StrictPullbackSeq.topMap_eq, Category.assoc, eqToHom_comp_structMap s D.length_eq]
  exact key.w

theorem pbTopMap_comp_structMap :
    pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap) =
      t.proj t.length ≫ (g ≫ S.structMap) := by
  have h2 : pbTopMap S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [MarkedBlowupData.proj_eq_structMap s s.length,
      MarkedBlowupData.proj_eq_structMap t t.length]
    exact topMap_comp_structMap D
  have h3 : (pbTopMap S g s t D ≫ s.proj s.length) ≫ S.structMap
      = (t.proj t.length ≫ g) ≫ S.structMap :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.structMap) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem pbTopMap_comp_pbStructMap :
    pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap) =
      t.proj t.length ≫ (pbTriple S g).structMap := by
  have h : g ≫ S.structMap = (pbTriple S g).structMap :=
    (MarkedTriple.pullbackAlong_structMap S Y (g ≫ S.structMap) g).symm
  refine (pbTopMap_comp_structMap S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem comap_eq_comap_comp_eqToHom
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem pbTopMap_ideal :
    t.ideal t.length = (s.ideal s.length).comap (pbTopMap S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := MarkedBlowupData.pbMap_ideal (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toBlowupData) t D s.isMarked.divisible t.length le_rfl
  refine key.trans ?_
  rw [s.ctrlIdeal_eq t.length hL.le]
  exact comap_eq_comap_comp_eqToHom s.obj s.ideal hL _

private theorem pbMap_boundary_of_index_eq {kk : Type u} [Field kk] {XX' XX : Scheme.{u}}
    {qq : XX' ⟶ Spec (CommRingCat.of kk)} {gg : XX' ⟶ XX} [AlgebraicGeometry.Flat gg]
    {II : XX.IdealSheafData} {mm : ℕ} {EE : List XX.IdealSheafData} {dd : BlowupData XX}
    (tt : MarkedBlowupData qq (II.comap gg) mm (EE.map fun A => A.comap gg))
    (DD : StrictPullbackSeq gg tt.toMarkedSeq.toBlowupSeq dd.toSeq)
    (hNd : ∀ i ≤ dd.length, AlgebraicGeometry.IsLocallyNoetherian (dd.obj i))
    (hNt : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (dd.bdry EE j).map
        (fun A => A.comap (tt.pbMap DD i hi ≫ eqToHom (congrArg (fun n => dd.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.pbMap_boundary DD hNd hNt i hi

theorem pbTopMap_boundary [AlgebraicGeometry.Flat g]
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (pbTopMap S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := pbMap_boundary_of_index_eq (dd := s.toBlowupData) (II := S.ideal) (mm := S.mult)
    (EE := S.boundary) (gg := g) t D hNs hNt t.length s.length le_rfl hlen
  rw [MarkedBlowupData.bdry_eq s s.length le_rfl] at key
  exact key

private theorem smooth_comp_eqToHom {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem smooth_topMap {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : BlowupSeq X'} {s : BlowupSeq X}
    (D : StrictPullbackSeq g t s) : AlgebraicGeometry.Smooth D.topMap := by
  rw [StrictPullbackSeq.topMap_eq]
  exact smooth_comp_eqToHom _ _ (StrictPullbackSeq.smooth_comp D t.length le_rfl)

theorem smooth_pbTopMap [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (pbTopMap S g s t D) := by
  rw [pbTopMap_eq]
  exact smooth_topMap D

private theorem surjective_comp_eqToHom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem surjective_topMap {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSeq X'} {s : BlowupSeq X}
    (D : StrictPullbackSeq g t s) : AlgebraicGeometry.Surjective D.topMap := by
  rw [StrictPullbackSeq.topMap_eq]
  exact surjective_comp_eqToHom _
    (surjective_of_isPullback_blowupMap g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem surjective_pbTopMap [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (pbTopMap S g s t D) := by
  rw [pbTopMap_eq]
  exact surjective_topMap D

private theorem tuned_congr (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @tuned k _ _ X p hp I m = @tuned k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem pbTopMap_tunedTop [AlgebraicGeometry.Smooth g]
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pbTriple S g).structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid) :
    (tunedTop S s hftS).comap (pbTopMap S g s t D) = tunedTop (pbTriple S g) t hftT := by
  have hmor : pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap)
      = t.proj t.length ≫ (pbTriple S g).structMap := pbTopMap_comp_pbStructMap S g s t D
  have hid : t.ideal t.length = (s.ideal s.length).comap (pbTopMap S g s t D) :=
    pbTopMap_ideal S g s t D
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := by
    have h0 := hVc.smooth
    rwa [structMap_callTriple S s hftS extra keep] at h0
  have := hftS
  have := hftT
  have := smooth_pbTopMap S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap)) := by
    rw [hmor]
    exact hftT
  rw [tunedTop_eq, tunedTop_eq,
    ← tuned_comap S.base (s.proj s.length ≫ S.structMap) (pbTopMap S g s t D)
      (s.ideal s.length) S.mult]
  exact tuned_congr S.base hmor _ _ hid.symm
    (MarkedTriple.pullbackAlong_mult S Y (g ≫ S.structMap) g).symm

theorem pbTriple_callTriple [AlgebraicGeometry.Smooth g]
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pbTriple S g).structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid) :
    ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
          (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
          (pbTopMap S g s t D)).withBoundary
        (@List.append (t.obj t.length).IdealSheafData (pbExtra S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      MaxContactStep.callTriple (pbTriple S g) t hftT (pbExtra S g s t D extra) keep := by
  have hstruct : pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap)
      = t.proj t.length ≫ (pbTriple S g).structMap := pbTopMap_comp_pbStructMap S g s t D
  have hideal : (tunedTop S s hftS).comap (pbTopMap S g s t D) = tunedTop (pbTriple S g) t hftT :=
    pbTopMap_tunedTop S g s t D hftS hftT extra keep hVc
  simp only [MaxContactStep.callTriple, MarkedTriple.pullbackAlong, MarkedTriple.withBoundary]
  congr 1

private theorem map_comap_append_drop {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E Bd : List X₂.IdealSheafData) (Bd' : List X₁.IdealSheafData) (n : ℕ)
    (h : Bd' = Bd.map (fun A' => A'.comap f)) :
    List.map (fun Dv : X₂.IdealSheafData => Dv.comap f) (E ++ Bd.drop n)
      = List.map (fun Dv : X₂.IdealSheafData => Dv.comap f) E ++ Bd'.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem isStrictPullbackSeq_of_spec {P : ℕ → Prop} {jj : ℕ} {A B : Principalization.{u}}
    (hspec : IsDivisorRedSpec P jj A B) (T : MarkedTriple.{u}) (hV : T.Valid) (hP : P T.dim)
    (hO : T.OrderBounded)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structMap) (hD : T.DBalanced hft)
    (hjb : jj < T.boundary.length)
    (Yv : Scheme.{u}) (q : Yv ⟶ Spec (CommRingCat.of T.base)) (h : Yv ⟶ T.scheme)
    (hsm : AlgebraicGeometry.Smooth h) (hsu : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.structMap = q) (E' : List Yv.IdealSheafData)
    (hbe : MarkedTriple.BoundaryEquiv (T.pullbackAlong Yv q h).boundary E')
    (htake : List.take (jj + 1) E' = List.take (jj + 1) (T.pullbackAlong Yv q h).boundary)
    (hV2 : ((T.pullbackAlong Yv q h).withBoundary E').Valid)
    (hP2 : P ((T.pullbackAlong Yv q h).withBoundary E').dim)
    (hO2 : ((T.pullbackAlong Yv q h).withBoundary E').OrderBounded)
    (hft2 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.pullbackAlong Yv q h).withBoundary E').structMap)
    (hD2 : ((T.pullbackAlong Yv q h).withBoundary E').DBalanced hft2)
    (hjb2 : jj < ((T.pullbackAlong Yv q h).withBoundary E').boundary.length) :
    IsStrictPullbackSeq h (A ((T.pullbackAlong Yv q h).withBoundary E')).toBlowupSeq
      (A T).toBlowupSeq := by
  have := hsm
  have := hsu
  exact hspec.smooth_pullback_strict T hV hP hO hD hjb Yv q h hq E' hbe htake hV2 hP2 hO2 hD2 hjb2

theorem isStrictPullbackSeq_callStep [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (P : ℕ → Prop) (A : ℕ → Principalization.{u}) (B : Principalization.{u}) (j : ℕ)
    (hspec : IsDivisorRedSpec P j (A j) B)
    (rc : (S' : MarkedTriple.{u}) → S'.dim ≤ T.dim → ℕ → S'.Seq)
    (hrc : ∀ (S' : MarkedTriple.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (pbTriple S g).structMap))
    (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (pbTriple S g).Valid)
    (hO' : ∀ x : ↥(pbTriple S g).scheme,
      orderAt (pbTriple S g).ideal x ≤ (((pbTriple S g).mult : ℕ) : ℕ∞))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (MaxContactStep.callTriple S s hftS extra keep).dim ≤ T.dim)
    (hP : P (MaxContactStep.callTriple S s hftS extra keep).dim)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      coSupport (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅)
    (hdim' : (MaxContactStep.callTriple (pbTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep).dim ≤ T.dim)
    (hP' : P (MaxContactStep.callTriple (pbTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep).dim)
    (hVc' : (MaxContactStep.callTriple (pbTriple S g) t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep).Valid)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap)
      ((t.boundary t.length).drop keep)).length)
    (hsep' : ∀ Dv ∈ (t.boundary t.length).take keep,
      coSupport (t.ideal t.length) (pbTriple S g).mult ∩
        (Dv.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (StrictPullbackSeq g
      (MaxContactBody.callStep hinv T rc (pbTriple S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap)
        keep j).toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T rc S s extra keep j).toMarkedSeq.toBlowupSeq) := by
  have hsm : AlgebraicGeometry.Smooth (pbTopMap S g s t D) := smooth_pbTopMap S g s t D
  have hsu : AlgebraicGeometry.Surjective (pbTopMap S g s t D) := surjective_pbTopMap S g s t D
  have hmult : (pbTriple S g).mult = S.mult :=
    MarkedTriple.pullbackAlong_mult S Y (g ≫ S.structMap) g
  have hm' : 1 ≤ (pbTriple S g).mult := le_of_le_of_eq hm hmult.symm
  have hb1 : (MaxContactStep.callTriple S s hftS extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have hbd : ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
        (pbTopMap S g s t D)).boundary
      = pbExtra S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (MarkedTriple.pullbackAlong_boundary (MaxContactStep.callTriple S s hftS extra keep)
        (t.obj t.length)
        (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
        (pbTopMap S g s t D)).trans ?_
    exact map_comap_append_drop (pbTopMap S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (pbTopMap_boundary S g s t D hNs hNt)
  have hbe : MarkedTriple.BoundaryEquiv
      ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
        (pbTopMap S g s t D)).boundary
      (pbExtra S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → MarkedTriple.BoundaryEquiv L L' := by
      rintro L L' rfl
      exact MarkedTriple.BoundaryEquiv.refl L
    exact hrefl _ _ hbd
  have htake : List.take (j + 1) (pbExtra S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
            (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
            (pbTopMap S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) hbd.symm
  have hkey : ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
        (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
        (pbTopMap S g s t D)).withBoundary
        (pbExtra S g s t D extra ++ (t.boundary t.length).drop keep)
      = MaxContactStep.callTriple (pbTriple S g) t hftT
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep :=
    pbTriple_callTriple S g s t D hftS hftT extra keep hVc
  have hO1 : (MaxContactStep.callTriple S s hftS extra keep).OrderBounded :=
    orderBounded_callTriple hstar S hV hm hO s hftS extra keep hVc
  have hD1 := dBalanced_callTriple hstar S hV hm hO s hftS extra keep hVc
  have hjb1 : j < (MaxContactStep.callTriple S s hftS extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have hO2' := orderBounded_callTriple hstar (pbTriple S g) hV' hm' hO' t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep hVc'
  have hD2' := dBalanced_callTriple hstar (pbTriple S g) hV' hm' hO' t hftT
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep hVc'
  have hfacts : ∀ T' : MarkedTriple.{u},
      T' = MaxContactStep.callTriple (pbTriple S g) t hftT
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep →
      T'.Valid ∧ P T'.dim ∧ T'.OrderBounded ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.structMap, T'.DBalanced hft := by
    rintro T' rfl
    exact ⟨hVc', hP', hO2', hj', fun _ => hD2'⟩
  obtain ⟨hV2, hP2, hO2, hjb2, hD2⟩ := hfacts _ hkey
  have h0 := isStrictPullbackSeq_of_spec hspec (MaxContactStep.callTriple S s hftS extra keep)
      hVc hP hO1 _ hD1 hjb1 (t.obj t.length)
      (pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
      (pbTopMap S g s t D) hsm hsu rfl
      (pbExtra S g s t D extra ++ (t.boundary t.length).drop keep) hbe htake
      hV2 hP2 hO2 hV2.locallyOfFiniteType (hD2 hV2.locallyOfFiniteType) hjb2
  have hspb : IsStrictPullbackSeq (pbTopMap S g s t D)
      (A j (MaxContactStep.callTriple (pbTriple S g) t hftT
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep)).toBlowupSeq
      (A j (MaxContactStep.callTriple S s hftS extra keep)).toBlowupSeq :=
    IsStrictPullbackSeq.of_eq (eq_of_heq ((A j).toBlowupSeq_heq_of_eq hkey)) rfl h0
  obtain ⟨hmkS, hSeq, -⟩ := callStep_eq_concat hstar hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep hftS hdim hP hVc hj hsep
  obtain ⟨hmkT, hTeq, -⟩ := callStep_eq_concat hstar hinv T P A B j hspec rc hrc (pbTriple S g)
    hV' hm' hO' t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.topMap) keep
    hftT hdim' hP' hVc' hj' hsep'
  rw [hSeq, hTeq]
  refine ⟨(MarkedBlowupData.isStrictPullbackSeq_concat g s _ t _ hinv D ?_).toStrictPullbackSeq⟩
  exact (IsStrictPullbackSeq.of_eq
    (BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq _ _ _ _ _ hmkT).symm
    (BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq _ _ _ _ _ hmkS).symm
    ((hspb.equiv_upper (BlowupData.ofSeq_toSeq_equiv _).symm).equiv_lower
      (BlowupData.ofSeq_toSeq_equiv _).symm)).toStrictPullbackSeq

end CallStep

end Hironaka

end
