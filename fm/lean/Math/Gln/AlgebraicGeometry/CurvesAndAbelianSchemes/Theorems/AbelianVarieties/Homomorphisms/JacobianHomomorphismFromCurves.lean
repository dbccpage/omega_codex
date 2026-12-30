import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IntegralOverAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianBijectiveHomomorphismCharZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianProductOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianProperIntegralCommutative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace ProdFoldCurvesSol

variable {k : Type u} [Field k] {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k g)

local notation "S" => Spec (CommRingCat.of k)

def fold {n : ℕ} {C : Fin n → Scheme.{u}} {c : ∀ i : Fin n, C i ⟶ S} (ν : ∀ i : Fin n, SchemeHomOver (c i) g)
    (y : ∀ i : Fin n, SchemeHomOver (𝟙 S) (c i)) : SchemeHomOver (𝟙 S) g :=
  (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (ν i)).foldr
    (fun Q R => L.mul (𝟙 S) Q R) (L.one (𝟙 S))

theorem fold_zero {C : Fin 0 → Scheme.{u}} {c : ∀ i : Fin 0, C i ⟶ S} (ν : ∀ i : Fin 0, SchemeHomOver (c i) g)
    (y : ∀ i : Fin 0, SchemeHomOver (𝟙 S) (c i)) : fold L ν y = L.one (𝟙 S) := by
  simp [fold]

theorem fold_succ {n : ℕ} {C : Fin (n + 1) → Scheme.{u}} {c : ∀ i : Fin (n + 1), C i ⟶ S}
    (ν : ∀ i : Fin (n + 1), SchemeHomOver (c i) g) (y : ∀ i : Fin (n + 1), SchemeHomOver (𝟙 S) (c i)) :
    fold L ν y = L.mul (𝟙 S) (NeronModelInfra.schemeHomOverComp (y 0) (ν 0))
      (fold L (fun i : Fin n => ν i.succ) (fun i : Fin n => y i.succ)) := by
  simp only [fold, List.ofFn_succ, List.foldr_cons]

structure Datum {n : ℕ} (C : Fin n → Scheme.{u}) (c : ∀ i : Fin n, C i ⟶ S) (ν : ∀ i : Fin n, SchemeHomOver (c i) g) where
  X : Scheme.{u}
  x : X ⟶ S
  proper : IsProper x
  integral : IsIntegral X
  V : SchemeHomOver x g
  surj : ∀ P : SchemeHomOver (𝟙 S) x, ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 S) (c i),
    NeronModelInfra.schemeHomOverComp P V = fold L ν y
  lift : ∀ y : ∀ i : Fin n, SchemeHomOver (𝟙 S) (c i), ∃ P : SchemeHomOver (𝟙 S) x,
    NeronModelInfra.schemeHomOverComp P V = fold L ν y

theorem eq_id_of_over (P : SchemeHomOver (𝟙 S) (𝟙 S)) : P.1 = 𝟙 S := by
  simpa using P.2

def datumZero (C : Fin 0 → Scheme.{u}) (c : ∀ i : Fin 0, C i ⟶ S) (ν : ∀ i : Fin 0, SchemeHomOver (c i) g) :
    Datum L C c ν where
  X := S
  x := 𝟙 S
  proper := inferInstance
  integral := inferInstance
  V := L.one (𝟙 S)
  surj P := ⟨fun i => i.elim0, by
    rw [fold_zero]
    apply Subtype.ext
    show P.1 ≫ (L.one (𝟙 S)).1 = (L.one (𝟙 S)).1
    rw [eq_id_of_over P, Category.id_comp]⟩
  lift y := ⟨⟨𝟙 S, Category.id_comp _⟩, by
    rw [fold_zero]
    apply Subtype.ext
    show 𝟙 S ≫ (L.one (𝟙 S)).1 = (L.one (𝟙 S)).1
    rw [Category.id_comp]⟩

section Step

variable {C₀ : Scheme.{u}} (c₀ : C₀ ⟶ Spec (CommRingCat.of k)) (ν₀ : SchemeHomOver c₀ g)
  {X' : Scheme.{u}} (x' : X' ⟶ Spec (CommRingCat.of k)) (V' : SchemeHomOver x' g)

def stepStr : pullback c₀ x' ⟶ S := pullback.fst c₀ x' ≫ c₀

theorem stepStr_eq : stepStr c₀ x' = pullback.snd c₀ x' ≫ x' := pullback.condition

def V₁ : SchemeHomOver (stepStr c₀ x') g :=
  ⟨pullback.fst c₀ x' ≫ ν₀.1, by rw [Category.assoc, ν₀.2]; rfl⟩

def V₂ : SchemeHomOver (stepStr c₀ x') g :=
  ⟨pullback.snd c₀ x' ≫ V'.1, by rw [Category.assoc, V'.2, stepStr_eq]⟩

def stepV : SchemeHomOver (stepStr c₀ x') g := L.mul (stepStr c₀ x') (V₁ c₀ ν₀ x') (V₂ c₀ x' V')

theorem comp_stepV {T : Scheme.{u}} {t : T ⟶ S} (P : SchemeHomOver t (stepStr c₀ x')) :
    NeronModelInfra.schemeHomOverComp P (stepV L c₀ ν₀ x' V') =
      L.mul t ⟨(P.1 ≫ pullback.fst c₀ x') ≫ ν₀.1, by rw [Category.assoc, ν₀.2, Category.assoc]; exact P.2⟩
        ⟨(P.1 ≫ pullback.snd c₀ x') ≫ V'.1, by
          rw [Category.assoc, V'.2, Category.assoc, ← stepStr_eq]; exact P.2⟩ := by
  have hnat : NeronModelInfra.schemeHomOverComp P (stepV L c₀ ν₀ x' V') =
      GoodReductionJacobian.schemeHomOverComp P.1 P.2 (stepV L c₀ ν₀ x' V') := Subtype.ext rfl
  rw [hnat, stepV, L.mul_natural]
  congr 1

section Instances

variable [IsProper c₀] [IsIntegral C₀] [IsProper x'] [IsIntegral X']

scoped instance : IsProper (stepStr c₀ x') := inferInstanceAs (IsProper (pullback.fst c₀ x' ≫ c₀))

variable [IsAlgClosed k]

scoped instance isIntegral_pullback_step : IsIntegral (pullback c₀ x') := by
  haveI : GeometricallyIntegral x' := geometricallyIntegral_of_isAlgClosed x'
  haveI : IsLocallyNoetherian C₀ := LocallyOfFiniteType.isLocallyNoetherian c₀
  infer_instance

end Instances

end Step

def datumSucc [IsAlgClosed k] {n : ℕ} (C : Fin (n + 1) → Scheme.{u}) (c : ∀ i : Fin (n + 1), C i ⟶ S)
    (hp : ∀ i, IsProper (c i)) (hi : ∀ i, IsIntegral (C i)) (ν : ∀ i : Fin (n + 1), SchemeHomOver (c i) g)
    (D : Datum L (fun i : Fin n => C i.succ) (fun i : Fin n => c i.succ) (fun i : Fin n => ν i.succ)) :
    Datum L C c ν := by
  haveI : IsProper (c 0) := hp 0
  haveI : IsIntegral (C 0) := hi 0
  haveI : IsProper D.x := D.proper
  haveI : IsIntegral D.X := D.integral
  refine
    { X := pullback (c 0) D.x
      x := stepStr (c 0) D.x
      proper := inferInstance
      integral := inferInstance
      V := stepV L (c 0) (ν 0) D.x D.V
      surj := fun P => ?_
      lift := fun y => ?_ }
  ·
    let y₀ : SchemeHomOver (𝟙 S) (c 0) := ⟨P.1 ≫ pullback.fst (c 0) D.x, by rw [Category.assoc]; exact P.2⟩
    let P' : SchemeHomOver (𝟙 S) D.x := ⟨P.1 ≫ pullback.snd (c 0) D.x, by
      rw [Category.assoc, ← stepStr_eq]; exact P.2⟩
    obtain ⟨y', hy'⟩ := D.surj P'
    refine ⟨Fin.cases y₀ y', ?_⟩
    rw [fold_succ, comp_stepV]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [← hy']
    rfl
  · obtain ⟨P', hP'⟩ := D.lift fun i => y i.succ
    refine ⟨⟨pullback.lift (y 0).1 P'.1 ((y 0).2.trans P'.2.symm), by
      show pullback.lift (y 0).1 P'.1 _ ≫ (pullback.fst (c 0) D.x ≫ c 0) = 𝟙 S
      rw [← Category.assoc, pullback.lift_fst]; exact (y 0).2⟩, ?_⟩
    rw [fold_succ, comp_stepV, ← hP']
    congr 1
    · apply Subtype.ext
      show (pullback.lift (y 0).1 P'.1 _ ≫ pullback.fst (c 0) D.x) ≫ (ν 0).1 = (y 0).1 ≫ (ν 0).1
      rw [pullback.lift_fst]
    · apply Subtype.ext
      show (pullback.lift (y 0).1 P'.1 _ ≫ pullback.snd (c 0) D.x) ≫ D.V.1 = P'.1 ≫ D.V.1
      rw [pullback.lift_snd]

def datum [IsAlgClosed k] : ∀ (n : ℕ) (C : Fin n → Scheme.{u}) (c : ∀ i : Fin n, C i ⟶ S)
    (_ : ∀ i, IsProper (c i)) (_ : ∀ i, IsIntegral (C i)) (ν : ∀ i : Fin n, SchemeHomOver (c i) g), Datum L C c ν
  | 0, C, c, _, _, ν => datumZero L C c ν
  | n + 1, C, c, hp, hi, ν =>
      datumSucc L C c hp hi ν
        (datum n (fun i : Fin n => C i.succ) (fun i : Fin n => c i.succ) (fun i => hp i.succ) (fun i => hi i.succ)
          (fun i : Fin n => ν i.succ))

end ProdFoldCurvesSol
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed.ProdFoldCurvesSol"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed.ProdFoldCurvesSol"

open ProdFoldCurvesSol in
theorem solution
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k g)
    {n : ℕ} {C : Fin n → Scheme.{u}} (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
    [∀ i : Fin n, IsProper (c i)] [∀ i : Fin n, IsIntegral (C i)]
    (ν : ∀ i : Fin n, SchemeHomOver (c i) g) :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (CommRingCat.of k)) (_ : IsProper x) (_ : IsIntegral X)
      (V : SchemeHomOver x g),
      (∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) x,
        ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
          NeronModelInfra.schemeHomOverComp P V =
            (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (ν i)).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R) (L.one (𝟙 (Spec (CommRingCat.of k))))) ∧
      (∀ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
        ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) x,
          NeronModelInfra.schemeHomOverComp P V =
            (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (ν i)).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R) (L.one (𝟙 (Spec (CommRingCat.of k))))) := by
  let D := datum L n C c (fun i => inferInstance) (fun i => inferInstance) ν
  exact ⟨D.X, D.x, D.proper, D.integral, D.V, D.surj, D.lift⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k g)
    {n : ℕ} {C : Fin n → Scheme.{u}} (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
    [∀ i : Fin n, IsProper (c i)] [∀ i : Fin n, IsIntegral (C i)]
    (ν : ∀ i : Fin n, SchemeHomOver (c i) g) :
    ∃ (X : Scheme.{u}) (x : X ⟶ Spec (CommRingCat.of k)) (_ : IsProper x) (_ : IsIntegral X)
      (V : SchemeHomOver x g),
      (∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) x,
        ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
          NeronModelInfra.schemeHomOverComp P V =
            (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (ν i)).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R) (L.one (𝟙 (Spec (CommRingCat.of k))))) ∧
      (∀ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
        ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) x,
          NeronModelInfra.schemeHomOverComp P V =
            (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (ν i)).foldr
              (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R) (L.one (𝟙 (Spec (CommRingCat.of k))))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_lift_schemeTheoreticImage_of_isReduced

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u

p2m_open "CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_lift_schemeTheoreticImage_of_isReduced.AlgebraicGeometry Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.IdealSheafData.le_ofIdeals_iff Scheme.Hom QuasiCompact Scheme.preimage_basicOpen Scheme Scheme.Hom.imageι Scheme.basicOpen_zero Scheme.IdealSheafData.ker_subschemeι IsClosedImmersion IsReduced eq_zero_of_basicOpen_eq_bot IsClosedImmersion.lift IsClosedImmersion.lift_fac Scheme.Hom.ker_apply Scheme.IdealSheafData.ofIdeals Scheme.IdealSheafData"
p2m_open "AlgebraicGeometry"

namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "IdealSheafData.le_ofIdeals_iff Hom Γ preimage_basicOpen Hom.imageι basicOpen_zero IdealSheafData.ker_subschemeι basicOpen Hom.ker_apply Opens IdealSheafData.ofIdeals IdealSheafData" namespace Hom p2m_export "AlgebraicGeometry.Scheme.Hom" "image app imageι ker preimage_basicOpen ker_apply" end Scheme.Hom
p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom" in

theorem Scheme.Hom.basicOpen_inter_closure_range_eq_empty {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (s : Γ(Y, U)) (hs : f.app U s = 0) :
    (Y.basicOpen s : Set Y) ∩ closure (Set.range f.base) = ∅ := by
  have hpre : f ⁻¹ᵁ Y.basicOpen s = ⊥ := by
    rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero]
  have hdisj : (Y.basicOpen s : Set Y) ∩ Set.range f.base = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hy x hx
    have : x ∈ f ⁻¹ᵁ Y.basicOpen s := by
      change f.base x ∈ (Y.basicOpen s : Set Y); rw [hx]; exact hy
    rw [hpre] at this
    exact this

  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy, hyc⟩
  have hopen : IsOpen ((Y.basicOpen s : Set Y)) := (Y.basicOpen s).isOpen
  rw [mem_closure_iff] at hyc
  obtain ⟨z, hz1, hz2⟩ := hyc _ hopen hy
  have : z ∈ (Y.basicOpen s : Set Y) ∩ Set.range f.base := ⟨hz1, hz2⟩
  rw [hdisj] at this
  exact this

p2m_open_scoped "AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom" in

theorem Scheme.Hom.ker_le_ker_of_range_subset_closure {X Y T : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (u : T ⟶ Y) [IsReduced T] (h : Set.range u.base ⊆ closure (Set.range f.base)) :
    f.ker ≤ u.ker := by
  change f.ker ≤ Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (u.app U).hom
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U s hs
  rw [Scheme.Hom.ker_apply] at hs
  change u.app U s = 0
  apply eq_zero_of_basicOpen_eq_bot
  rw [← Scheme.preimage_basicOpen]
  ext1
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h1 : u.base t ∈ (Y.basicOpen s : Set Y) := ht
  have h2 : u.base t ∈ closure (Set.range f.base) := h ⟨t, rfl⟩
  have := Scheme.Hom.basicOpen_inter_closure_range_eq_empty f s hs
  exact (Set.eq_empty_iff_forall_notMem.mp this) (u.base t) ⟨h1, h2⟩

end AlgebraicGeometry

theorem solution
    {X Y T : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (u : T ⟶ Y) [IsReduced T]
    (h : Set.range u.base ⊆ closure (Set.range f.base)) :
    ∃ v : T ⟶ f.image, v ≫ f.imageι = u := by
  refine ⟨IsClosedImmersion.lift f.imageι u ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.Hom.ker_le_ker_of_range_subset_closure f u h
end S_AlgebraicGeometry_Scheme_Hom_exists_lift_schemeTheoreticImage_of_isReduced
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

theorem AlgebraicGeometry.Scheme.Hom.exists_lift_schemeTheoreticImage_of_isReduced
    {X Y T : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (u : T ⟶ Y) [IsReduced T]
    (h : Set.range u.base ⊆ closure (Set.range f.base)) :
    ∃ v : T ⟶ f.image, v ≫ f.imageι = u := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_exists_lift_schemeTheoreticImage_of_isReduced.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_comp_eq_mul_of_isReduced_of_isClosedImmersion_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace ReducedSubgroupClosureSol

section Inv

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) *
      GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    show L.mul t' _ _ = L.one t'
    rw [← L.mul_natural, L.inv_mul_cancel, L.one_natural]
  exact eq_inv_of_mul_eq_one_left h

end Inv

section Jacobson

variable {k : Type u} [Field k] [IsAlgClosed k]

theorem range_subset_of_forall_section {Y G : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType y]
    (φ : Y ⟶ G) {W : Set G} (hW : IsClosed W)
    (H : ∀ s : Spec (CommRingCat.of k) ⟶ Y, s ≫ y = 𝟙 _ → (s ≫ φ) (IsLocalRing.closedPoint k) ∈ W) :
    Set.range φ ⊆ W := by
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y := Spec (CommRingCat.of k)) y

  have hopen : IsOpen (φ ⁻¹' W)ᶜ := (hW.preimage φ.continuous).isOpen_compl
  by_contra hne
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := Set.not_subset.mp hne
  have hne' : ((φ ⁻¹' W)ᶜ).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne' hopen.isLocallyClosed
  apply hx
  have := H (pointOfClosedPoint y x hxc) (pointOfClosedPoint_comp y x hxc)
  rwa [Scheme.Hom.comp_apply, pointOfClosedPoint_apply] at this

end Jacobson

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] (L : RelativeGroupLaw k g)
  {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of k)} (ι : SchemeHomOver z g)
  [IsClosedImmersion ι.1] [IsReduced Z]

local notation "S" => Spec (CommRingCat.of k)

omit [IsAlgClosed k] [LocallyOfFiniteType g] [IsReduced Z] in

theorem comp_ι_injective {T : Scheme.{u}} (t : T ⟶ S) :
    Function.Injective fun a : SchemeHomOver t z => NeronModelInfra.schemeHomOverComp a ι := by
  intro a b hab
  apply Subtype.ext
  rw [← cancel_mono ι.1]
  exact congrArg Subtype.val hab

def zz : pullback z z ⟶ S := pullback.fst z z ≫ z

def π₁ : SchemeHomOver (zz (z := z)) g := ⟨pullback.fst z z ≫ ι.1, by rw [Category.assoc, ι.2]; rfl⟩

def π₂ : SchemeHomOver (zz (z := z)) g :=
  ⟨pullback.snd z z ≫ ι.1, by rw [Category.assoc, ι.2]; exact pullback.condition.symm⟩

def mulG : pullback z z ⟶ G := (L.mul zz (π₁ ι) (π₂ ι)).1

def invG : Z ⟶ G := (L.inv z ι).1

omit [IsAlgClosed k] [LocallyOfFiniteType g] [IsClosedImmersion ι.1] [IsReduced Z] in

theorem lift_comp_restrictedMul {T : Scheme.{u}} {t : T ⟶ S} (a b : SchemeHomOver t z) :
    pullback.lift a.1 b.1 (a.2.trans b.2.symm) ≫ mulG L ι =
      (L.mul t (NeronModelInfra.schemeHomOverComp a ι) (NeronModelInfra.schemeHomOverComp b ι)).1 := by
  have hl : pullback.lift a.1 b.1 (a.2.trans b.2.symm) ≫ zz = t := by
    show pullback.lift a.1 b.1 _ ≫ (pullback.fst z z ≫ z) = t
    rw [← Category.assoc, pullback.lift_fst]; exact a.2
  have e : pullback.lift a.1 b.1 (a.2.trans b.2.symm) ≫ mulG L ι =
      (GoodReductionJacobian.schemeHomOverComp (pullback.lift a.1 b.1 (a.2.trans b.2.symm)) hl
        (L.mul zz (π₁ ι) (π₂ ι))).1 := rfl
  rw [e, L.mul_natural]
  congr 2
  · apply Subtype.ext
    show pullback.lift a.1 b.1 _ ≫ (pullback.fst z z ≫ ι.1) = a.1 ≫ ι.1
    rw [← Category.assoc, pullback.lift_fst]
  · apply Subtype.ext
    show pullback.lift a.1 b.1 _ ≫ (pullback.snd z z ≫ ι.1) = b.1 ≫ ι.1
    rw [← Category.assoc, pullback.lift_snd]

omit [IsAlgClosed k] [LocallyOfFiniteType g] [IsClosedImmersion ι.1] [IsReduced Z] in

theorem comp_invG {T : Scheme.{u}} {t : T ⟶ S} (a : SchemeHomOver t z) :
    a.1 ≫ invG L ι = (L.inv t (NeronModelInfra.schemeHomOverComp a ι)).1 := by
  have e : a.1 ≫ invG L ι = (GoodReductionJacobian.schemeHomOverComp a.1 a.2 (L.inv z ι)).1 := rfl
  rw [e, inv_natural]
  rfl

variable
  (hone : ∃ o : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
    NeronModelInfra.schemeHomOverComp o ι = L.one (𝟙 (Spec (CommRingCat.of k))))
  (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
    ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      NeronModelInfra.schemeHomOverComp w ι =
        L.mul (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι)
          (NeronModelInfra.schemeHomOverComp y ι))
  (hinv : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
    ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      NeronModelInfra.schemeHomOverComp w ι =
        L.inv (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι))

omit [IsReduced Z] in
include hmul in

theorem range_restrictedMul_subset_range : Set.range (mulG L ι) ⊆ Set.range ι.1 := by
  haveI : LocallyOfFiniteType (ι.1 ≫ g) := inferInstance
  haveI : LocallyOfFiniteType z := ι.2 ▸ this
  haveI : LocallyOfFiniteType (zz (z := z)) := inferInstanceAs (LocallyOfFiniteType (pullback.fst z z ≫ z))
  refine range_subset_of_forall_section zz (mulG L ι) ι.1.isClosedMap.isClosed_range ?_
  intro s hs

  let a : SchemeHomOver (𝟙 S) z := ⟨s ≫ pullback.fst z z, by rw [Category.assoc]; exact hs⟩
  let b : SchemeHomOver (𝟙 S) z := ⟨s ≫ pullback.snd z z, by
    rw [Category.assoc]; exact (congrArg (s ≫ ·) pullback.condition.symm).trans hs⟩
  have hsab : s = pullback.lift a.1 b.1 (a.2.trans b.2.symm) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
  obtain ⟨w, hw⟩ := hmul a b
  rw [hsab, lift_comp_restrictedMul, ← hw]
  exact ⟨w.1 (IsLocalRing.closedPoint k), by rw [← Scheme.Hom.comp_apply]; rfl⟩

omit [IsReduced Z] in
include hinv in

theorem range_restrictedInv_subset_range : Set.range (invG L ι) ⊆ Set.range ι.1 := by
  haveI : LocallyOfFiniteType (ι.1 ≫ g) := inferInstance
  haveI : LocallyOfFiniteType z := ι.2 ▸ this
  refine range_subset_of_forall_section z (invG L ι) ι.1.isClosedMap.isClosed_range ?_
  intro s hs
  obtain ⟨w, hw⟩ := hinv ⟨s, hs⟩
  have e : s ≫ invG L ι = (L.inv (𝟙 S) (NeronModelInfra.schemeHomOverComp ⟨s, hs⟩ ι)).1 := comp_invG L ι ⟨s, hs⟩
  rw [e, ← hw]
  exact ⟨w.1 (IsLocalRing.closedPoint k), by rw [← Scheme.Hom.comp_apply]; rfl⟩

omit [IsAlgClosed k] [LocallyOfFiniteType g] [IsReduced Z] in

theorem ker_le_of_range_subset {Y : Scheme.{u}} [IsReduced Y] (φ : Y ⟶ G) (h : Set.range φ ⊆ Set.range ι.1) :
    ι.1.ker ≤ φ.ker := by
  obtain ⟨v, hv⟩ := Scheme.Hom.exists_lift_schemeTheoreticImage_of_isReduced ι.1 φ (h.trans subset_closure)
  rw [← hv]
  refine le_trans ?_ (Scheme.Hom.le_ker_comp v ι.1.imageι)
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]

include hmul in

theorem exists_mulZ : ∃ mZ : pullback z z ⟶ Z, mZ ≫ ι.1 = mulG L ι := by
  haveI : LocallyOfFiniteType (ι.1 ≫ g) := inferInstance
  haveI : LocallyOfFiniteType z := ι.2 ▸ this
  haveI : GeometricallyReduced z := GeometricallyReduced.of_isReduced_of_perfectField z
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  haveI : IsReduced (pullback z z) := inferInstance
  exact ⟨IsClosedImmersion.lift ι.1 (mulG L ι) (ker_le_of_range_subset ι _ (range_restrictedMul_subset_range L ι hmul)),
    IsClosedImmersion.lift_fac _ _ _⟩

include hinv in

theorem exists_lift_restrictedInv : ∃ iZ : Z ⟶ Z, iZ ≫ ι.1 = invG L ι :=
  ⟨IsClosedImmersion.lift ι.1 (invG L ι) (ker_le_of_range_subset ι _ (range_restrictedInv_subset_range L ι hinv)),
    IsClosedImmersion.lift_fac _ _ _⟩

include hone hmul hinv in
theorem main :
    ∃ LZ : RelativeGroupLaw k z,
      ∀ {T : Scheme.{u}} (t : T ⟶ S) (x y : SchemeHomOver t z),
        NeronModelInfra.schemeHomOverComp (LZ.mul t x y) ι =
          L.mul t (NeronModelInfra.schemeHomOverComp x ι) (NeronModelInfra.schemeHomOverComp y ι) := by
  obtain ⟨mZ, hmZ⟩ := exists_mulZ L ι hmul
  obtain ⟨iZ, hiZ⟩ := exists_lift_restrictedInv L ι hinv
  obtain ⟨o, ho⟩ := hone
  have ho' : o.1 ≫ ι.1 = (L.one (𝟙 S)).1 := congrArg Subtype.val ho

  have hmZz : mZ ≫ z = mulG L ι ≫ g := by rw [← hmZ, Category.assoc, ι.2]
  have hiZz : iZ ≫ z = invG L ι ≫ g := by rw [← hiZ, Category.assoc, ι.2]

  let mul : ∀ {T : Scheme.{u}} (t : T ⟶ S), SchemeHomOver t z → SchemeHomOver t z → SchemeHomOver t z :=
    fun t x y => ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ mZ, by
      rw [Category.assoc, hmZz, ← Category.assoc, lift_comp_restrictedMul]
      exact (L.mul t _ _).2⟩
  let one : ∀ {T : Scheme.{u}} (t : T ⟶ S), SchemeHomOver t z := fun t => ⟨t ≫ o.1, by
      rw [Category.assoc, o.2, Category.comp_id]⟩
  let inv : ∀ {T : Scheme.{u}} (t : T ⟶ S), SchemeHomOver t z → SchemeHomOver t z := fun t x =>
    ⟨x.1 ≫ iZ, by
      rw [Category.assoc, hiZz, ← Category.assoc, comp_invG]
      exact (L.inv t _).2⟩

  have Kmul : ∀ {T : Scheme.{u}} (t : T ⟶ S) (x y : SchemeHomOver t z),
      NeronModelInfra.schemeHomOverComp (mul t x y) ι =
        L.mul t (NeronModelInfra.schemeHomOverComp x ι) (NeronModelInfra.schemeHomOverComp y ι) := by
    intro T t x y
    apply Subtype.ext
    show (pullback.lift x.1 y.1 _ ≫ mZ) ≫ ι.1 = _
    rw [Category.assoc, hmZ, lift_comp_restrictedMul]
  have IwahoriPowerSubgroup : ∀ {T : Scheme.{u}} (t : T ⟶ S), NeronModelInfra.schemeHomOverComp (one t) ι = L.one t := by
    intro T t
    apply Subtype.ext
    show (t ≫ o.1) ≫ ι.1 = (L.one t).1
    rw [Category.assoc, ho', ← L.one_natural (𝟙 S) t t (Category.comp_id t)]
    rfl
  have Kinv : ∀ {T : Scheme.{u}} (t : T ⟶ S) (x : SchemeHomOver t z),
      NeronModelInfra.schemeHomOverComp (inv t x) ι = L.inv t (NeronModelInfra.schemeHomOverComp x ι) := by
    intro T t x
    apply Subtype.ext
    show (x.1 ≫ iZ) ≫ ι.1 = _
    rw [Category.assoc, hiZ, comp_invG]

  have Kbc : ∀ {T T' : Scheme.{u}} (t : T ⟶ S) (t' : T' ⟶ S) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
      (x : SchemeHomOver t z),
      NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ x) ι =
        GoodReductionJacobian.schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp x ι) := by
    intro T T' t t' ψ hψ x
    exact Subtype.ext (Category.assoc _ _ _)
  refine ⟨{ mul := mul
            one := one
            inv := inv
            mul_assoc := ?_
            one_mul := ?_
            mul_one := ?_
            inv_mul_cancel := ?_
            mul_natural := ?_ }, fun t x y => Kmul t x y⟩
  · intro T t a b c
    apply comp_ι_injective ι t
    show NeronModelInfra.schemeHomOverComp (mul t (mul t a b) c) ι = NeronModelInfra.schemeHomOverComp (mul t a (mul t b c)) ι
    rw [Kmul, Kmul, Kmul, Kmul, L.mul_assoc]
  · intro T t a
    apply comp_ι_injective ι t
    show NeronModelInfra.schemeHomOverComp (mul t (one t) a) ι = NeronModelInfra.schemeHomOverComp a ι
    rw [Kmul, IwahoriPowerSubgroup, L.one_mul]
  · intro T t a
    apply comp_ι_injective ι t
    show NeronModelInfra.schemeHomOverComp (mul t a (one t)) ι = NeronModelInfra.schemeHomOverComp a ι
    rw [Kmul, IwahoriPowerSubgroup, L.mul_one]
  · intro T t a
    apply comp_ι_injective ι t
    show NeronModelInfra.schemeHomOverComp (mul t (inv t a) a) ι = NeronModelInfra.schemeHomOverComp (one t) ι
    rw [Kmul, Kinv, IwahoriPowerSubgroup, L.inv_mul_cancel]
  · intro T T' t t' ψ hψ a b
    apply comp_ι_injective ι t'
    show NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ (mul t a b)) ι =
      NeronModelInfra.schemeHomOverComp (mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ a)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ b)) ι
    rw [Kbc, Kmul, Kmul, L.mul_natural, Kbc, Kbc]

end Main

end ReducedSubgroupClosureSol

end

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] (L : RelativeGroupLaw k g)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of k)} (ι : SchemeHomOver z g)
    [IsClosedImmersion ι.1] [IsReduced Z]
    (hone : ∃ o : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      NeronModelInfra.schemeHomOverComp o ι = L.one (𝟙 (Spec (CommRingCat.of k))))
    (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
        NeronModelInfra.schemeHomOverComp w ι =
          L.mul (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι)
            (NeronModelInfra.schemeHomOverComp y ι))
    (hinv : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
        NeronModelInfra.schemeHomOverComp w ι =
          L.inv (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι)) :
    ∃ LZ : RelativeGroupLaw k z,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t z),
        NeronModelInfra.schemeHomOverComp (LZ.mul t x y) ι =
          L.mul t (NeronModelInfra.schemeHomOverComp x ι) (NeronModelInfra.schemeHomOverComp y ι) :=
  ReducedSubgroupClosureSol.main L ι hone hmul hinv
end S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_comp_eq_mul_of_isReduced_of_isClosedImmersion_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_relativeGroupLaw_comp_eq_mul_of_isReduced_of_isClosedImmersion_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType g] (L : RelativeGroupLaw k g)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of k)} (ι : SchemeHomOver z g)
    [IsClosedImmersion ι.1] [IsReduced Z]
    (hone : ∃ o : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      NeronModelInfra.schemeHomOverComp o ι = L.one (𝟙 (Spec (CommRingCat.of k))))
    (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
        NeronModelInfra.schemeHomOverComp w ι =
          L.mul (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι)
            (NeronModelInfra.schemeHomOverComp y ι))
    (hinv : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
      ∃ w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) z,
        NeronModelInfra.schemeHomOverComp w ι =
          L.inv (𝟙 (Spec (CommRingCat.of k))) (NeronModelInfra.schemeHomOverComp x ι)) :
    ∃ LZ : RelativeGroupLaw k z,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t z),
        NeronModelInfra.schemeHomOverComp (LZ.mul t x y) ι =
          L.mul t (NeronModelInfra.schemeHomOverComp x ι) (NeronModelInfra.schemeHomOverComp y ι) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_comp_eq_mul_of_isReduced_of_isClosedImmersion_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_mapPt_eq_of_forall_curve_eq_mapPt_of_isAlgClosed
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

noncomputable section

namespace AlgebraicGraphHomomorphism

universe u

theorem map_foldr_eq_foldr_map {α β : Type*} (mA : α → α → α) (eA : α) (mB : β → β → β) (eB : β)
    (φ : α → β) (hmul : ∀ a b, φ (mA a b) = mB (φ a) (φ b)) (hone : φ eA = eB) (l : List α) :
    φ (l.foldr mA eA) = (l.map φ).foldr mB eB := by
  induction l with
  | nil => simpa using hone
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, hmul, ih]

section Points

variable {k : Type u} [Field k]

theorem map_one_of_map_mul {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    {f' : A' ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f) (L' : RelativeGroupLaw k f')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (h : SchemeHomOver t f → SchemeHomOver t f')
    (hh : ∀ P Q, h (L.mul t P Q) = L'.mul t (h P) (h Q)) :
    h (L.one t) = L'.one t := by
  letI := L'.pointGroup t
  have e : h (L.one t) * h (L.one t) = h (L.one t) := by
    show L'.mul t _ _ = _
    rw [← hh, L.one_mul]
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem map_inv_of_map_mul {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    {f' : A' ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f) (L' : RelativeGroupLaw k f')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (h : SchemeHomOver t f → SchemeHomOver t f')
    (hh : ∀ P Q, h (L.mul t P Q) = L'.mul t (h P) (h Q)) (P : SchemeHomOver t f) :
    h (L.inv t P) = L'.inv t (h P) := by
  letI := L'.pointGroup t
  have e : h (L.inv t P) * h P = 1 := by
    show L'.mul t _ _ = L'.one t
    rw [← hh, L.inv_mul_cancel, map_one_of_map_mul L L' t h hh]
  exact eq_inv_of_mul_eq_one_left e

theorem prodFstPt_foldr {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    {f' : A' ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f) (L' : RelativeGroupLaw k f')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (l : List (SchemeHomOver t (prodStr f f'))) :
    prodFstPt (l.foldr (fun Q R => (L.prod L').mul t Q R) ((L.prod L').one t)) =
      (l.map prodFstPt).foldr (fun Q R => L.mul t Q R) (L.one t) :=
  map_foldr_eq_foldr_map _ _ _ _ prodFstPt
    (fun a b => by rw [RelativeGroupLaw.prod_mul, prodFstPt_prodPairPt])
    (by rw [RelativeGroupLaw.prod_one, prodFstPt_prodPairPt]) l

theorem prodSndPt_foldr {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    {f' : A' ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f) (L' : RelativeGroupLaw k f')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (l : List (SchemeHomOver t (prodStr f f'))) :
    prodSndPt (l.foldr (fun Q R => (L.prod L').mul t Q R) ((L.prod L').one t)) =
      (l.map prodSndPt).foldr (fun Q R => L'.mul t Q R) (L'.one t) :=
  map_foldr_eq_foldr_map _ _ _ _ prodSndPt
    (fun a b => by rw [RelativeGroupLaw.prod_mul, prodSndPt_prodPairPt])
    (by rw [RelativeGroupLaw.prod_one, prodSndPt_prodPairPt]) l

end Points

section Image

universe v

theorem isReduced_image {X Y : Scheme.{v}} (σ : X ⟶ Y) [QuasiCompact σ] [IsReduced X] :
    IsReduced σ.image := by
  suffices H : ∀ x : σ.image, _root_.IsReduced (σ.image.presheaf.stalk x) by
    haveI := H
    exact isReduced_of_isReduced_stalk _
  intro x

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (σ.imageι x)) isOpen_univ
  have hV : IsAffineOpen (σ.imageι ⁻¹ᵁ U) := hU.preimage σ.imageι
  have hxV : x ∈ σ.imageι ⁻¹ᵁ U := hxU

  haveI hred : _root_.IsReduced Γ(σ.image, σ.imageι ⁻¹ᵁ U) :=
    isReduced_of_injective _ (σ.toImage_app_injective ⟨U, hU⟩)

  letI := σ.image.presheaf.algebra_section_stalk (⟨x, hxV⟩ : (σ.imageι ⁻¹ᵁ U : σ.image.Opens))
  haveI := hV.isLocalization_stalk ⟨x, hxV⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl _ hred

theorem range_imageι_eq {X Y : Scheme.{v}} (σ : X ⟶ Y) [QuasiCompact σ] (hσ : IsClosed (Set.range σ)) :
    Set.range σ.imageι = Set.range σ := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, hσ.closure_eq]

end Image

section RatPts

variable {k : Type u} [Field k] [IsAlgClosed k]

theorem exists_section_of_nonempty {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t] [Nonempty T] :
    ∃ s : Spec (CommRingCat.of k) ⟶ T, s ≫ t = 𝟙 _ := by
  haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace (Y := Spec (CommRingCat.of k)) t
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set T).Nonempty)
    isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint t x hx, pointOfClosedPoint_comp t x hx⟩

end RatPts

section Main

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
  (hA : AbelianSchemePropertyBundle k f)
  {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of k)) (L' : RelativeGroupLaw k f')
  (hA' : AbelianSchemePropertyBundle k f')
  (h : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f')
  (hh : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
    h (L.mul (𝟙 (Spec (CommRingCat.of k))) P Q) = L'.mul (𝟙 (Spec (CommRingCat.of k))) (h P) (h Q))
  {n : ℕ} (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
  (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i)
  (hC : ∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i))
  (hsurj : ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
    ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
      (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
          (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
          (L.one (𝟙 (Spec (CommRingCat.of k)))) = P)
  (w : ∀ i : Fin n, C i ⟶ A') (hw : ∀ i : Fin n, w i ≫ f' = c i)
  (hhw : ∀ (i : Fin n) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i)),
    h (mapPt (ν i) (hν i) y) = mapPt (w i) (hw i) y)

local notation "S" => Spec (CommRingCat.of k)

include hA hA' hh hC hsurj hhw in
theorem main :
    ∃ (u : A ⟶ A') (hu : u ≫ f' = f),
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, mapPt u hu P = h P := by
  classical

  haveI : IsProper f := hA.proper
  haveI : IsProper f' := hA'.proper
  have hB : AbelianSchemePropertyBundle k (prodStr f f') := abelianSchemePropertyBundle_prodStr hA hA'
  haveI : IsProper (prodStr f f') := hB.proper
  haveI : GeometricallyIntegral (prodStr f f') := hB.geometricallyIntegral
  have hcB : (L.prod L').IsCommutative :=
    RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral (L.prod L')
  haveI : IsIntegral A := hA.isIntegral_of_field

  have hh1 : h (L.one (𝟙 S)) = L'.one (𝟙 S) := map_one_of_map_mul L L' (𝟙 S) h hh
  have hhinv : ∀ P, h (L.inv (𝟙 S) P) = L'.inv (𝟙 S) (h P) := map_inv_of_map_mul L L' (𝟙 S) h hh

  let νw : ∀ i : Fin n, SchemeHomOver (c i) (prodStr f f') := fun i => prodPairPt ⟨ν i, hν i⟩ ⟨w i, hw i⟩
  haveI : ∀ i : Fin n, IsProper (c i) := fun i => (hC i).1
  haveI : ∀ i : Fin n, IsIntegral (C i) := fun i => (hC i).2.2
  obtain ⟨X, x, hxP, hXint, V, hVa, hVb⟩ :=
    RelativeGroupLaw.exists_isProper_isIntegral_forall_schemeHomOverComp_eq_foldr_of_isAlgClosed (L.prod L') c νw
  haveI : IsProper x := hxP
  haveI : IsIntegral X := hXint

  let foldA : (∀ i : Fin n, SchemeHomOver (𝟙 S) (c i)) → SchemeHomOver (𝟙 S) f := fun y =>
    (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr (fun Q R => L.mul (𝟙 S) Q R) (L.one (𝟙 S))
  let foldA' : (∀ i : Fin n, SchemeHomOver (𝟙 S) (c i)) → SchemeHomOver (𝟙 S) f' := fun y =>
    (List.ofFn (fun i : Fin n => mapPt (w i) (hw i) (y i))).foldr (fun Q R => L'.mul (𝟙 S) Q R) (L'.one (𝟙 S))
  let foldB : (∀ i : Fin n, SchemeHomOver (𝟙 S) (c i)) → SchemeHomOver (𝟙 S) (prodStr f f') := fun y =>
    (List.ofFn fun i : Fin n => NeronModelInfra.schemeHomOverComp (y i) (νw i)).foldr
      (fun Q R => (L.prod L').mul (𝟙 S) Q R) ((L.prod L').one (𝟙 S))
  have foldB_fst : ∀ y, prodFstPt (foldB y) = foldA y := by
    intro y
    simp only [foldB, foldA, prodFstPt_foldr, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    show prodFstPt (NeronModelInfra.schemeHomOverComp (y i) (prodPairPt ⟨ν i, hν i⟩ ⟨w i, hw i⟩)) = _
    rw [prodFstPt_schemeHomOverComp, prodFstPt_prodPairPt]
    rfl
  have foldB_snd : ∀ y, prodSndPt (foldB y) = foldA' y := by
    intro y
    simp only [foldB, foldA', prodSndPt_foldr, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    show prodSndPt (NeronModelInfra.schemeHomOverComp (y i) (prodPairPt ⟨ν i, hν i⟩ ⟨w i, hw i⟩)) = _
    rw [prodSndPt_schemeHomOverComp, prodSndPt_prodPairPt]
    rfl

  have h_foldA : ∀ y, h (foldA y) = foldA' y := by
    intro y
    simp only [foldA, foldA']
    rw [map_foldr_eq_foldr_map _ _ (fun Q R => L'.mul (𝟙 S) Q R) (L'.one (𝟙 S)) h hh hh1, List.map_ofFn]
    congr 2
    funext i
    exact hhw i (y i)

  have key1 : ∀ P : SchemeHomOver (𝟙 S) x,
      prodSndPt (NeronModelInfra.schemeHomOverComp P V) = h (prodFstPt (NeronModelInfra.schemeHomOverComp P V)) := by
    intro P
    obtain ⟨y, hy⟩ := hVa P
    change NeronModelInfra.schemeHomOverComp P V = foldB y at hy
    rw [hy, foldB_fst, foldB_snd, h_foldA]

  have key2 : ∀ Q : SchemeHomOver (𝟙 S) f,
      ∃ P : SchemeHomOver (𝟙 S) x, prodFstPt (NeronModelInfra.schemeHomOverComp P V) = Q := by
    intro Q
    obtain ⟨y, hy⟩ := hsurj Q
    obtain ⟨P, hP⟩ := hVb y
    refine ⟨P, ?_⟩
    change NeronModelInfra.schemeHomOverComp P V = foldB y at hP
    rw [hP, foldB_fst]
    exact hy

  let σ : X ⟶ pullback f f' := V.1
  have hσ : σ ≫ prodStr f f' = x := V.2
  haveI : IsProper (σ ≫ prodStr f f') := by rw [hσ]; infer_instance
  haveI : IsProper σ := IsProper.of_comp σ (prodStr f f')
  let Z : Scheme.{0} := σ.image
  let ιZ : Z ⟶ pullback f f' := σ.imageι
  let z : Z ⟶ S := ιZ ≫ prodStr f f'
  let ι : SchemeHomOver z (prodStr f f') := ⟨ιZ, rfl⟩
  haveI : IsClosedImmersion ι.1 := inferInstanceAs (IsClosedImmersion σ.imageι)
  haveI : IsReduced Z := isReduced_image σ
  haveI : LocallyOfFiniteType z := inferInstanceAs (LocallyOfFiniteType (ιZ ≫ prodStr f f'))
  have hrange : Set.range ιZ = Set.range σ := range_imageι_eq σ σ.isClosedMap.isClosed_range

  have ι_inj : ∀ {T : Scheme.{0}} (t : T ⟶ S),
      Function.Injective fun a : SchemeHomOver t z => NeronModelInfra.schemeHomOverComp a ι := by
    intro T t a b hab
    apply Subtype.ext
    rw [← cancel_mono ιZ]
    exact congrArg Subtype.val hab

  have key3 : ∀ ζ : SchemeHomOver (𝟙 S) z,
      ∃ P : SchemeHomOver (𝟙 S) x, NeronModelInfra.schemeHomOverComp P V = NeronModelInfra.schemeHomOverComp ζ ι := by
    intro ζ
    obtain ⟨ξ, hξ⟩ : ιZ (ζ.1 (IsLocalRing.closedPoint k)) ∈ Set.range σ := hrange ▸ Set.mem_range_self _
    obtain ⟨z₀, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ζ.1 ≫ ιZ) (g := σ)
      (IsLocalRing.closedPoint k) ξ (by rw [Scheme.Hom.comp_apply, hξ])
    haveI : Nonempty ↥(pullback (ζ.1 ≫ ιZ) σ) := ⟨z₀⟩
    haveI : LocallyOfFiniteType (σ ≫ prodStr f f') := by rw [hσ]; infer_instance
    haveI : LocallyOfFiniteType σ := locallyOfFiniteType_of_comp σ (prodStr f f')
    obtain ⟨s, hs⟩ := exists_section_of_nonempty (pullback.fst (ζ.1 ≫ ιZ) σ)
    refine ⟨⟨s ≫ pullback.snd (ζ.1 ≫ ιZ) σ, ?_⟩, ?_⟩
    · rw [Category.assoc, ← hσ, ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc,
        Category.assoc, ← Category.assoc s, hs, Category.id_comp]
      exact ζ.2
    · apply Subtype.ext
      show (s ≫ pullback.snd (ζ.1 ≫ ιZ) σ) ≫ σ = ζ.1 ≫ ιZ
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]

  have key4 : ∀ ζ : SchemeHomOver (𝟙 S) z,
      prodSndPt (NeronModelInfra.schemeHomOverComp ζ ι) = h (prodFstPt (NeronModelInfra.schemeHomOverComp ζ ι)) := by
    intro ζ
    obtain ⟨P, hP⟩ := key3 ζ
    rw [← hP]
    exact key1 P

  have key5 : ∀ Q : SchemeHomOver (𝟙 S) f,
      ∃ ζ : SchemeHomOver (𝟙 S) z, prodFstPt (NeronModelInfra.schemeHomOverComp ζ ι) = Q := by
    intro Q
    obtain ⟨P, hP⟩ := key2 Q
    refine ⟨⟨P.1 ≫ σ.toImage, ?_⟩, ?_⟩
    · show (P.1 ≫ σ.toImage) ≫ (ιZ ≫ prodStr f f') = 𝟙 S
      rw [Category.assoc, ← Category.assoc σ.toImage, Scheme.Hom.toImage_imageι, hσ]
      exact P.2
    · rw [← hP]
      congr 1
      apply Subtype.ext
      show (P.1 ≫ σ.toImage) ≫ ιZ = P.1 ≫ σ
      rw [Category.assoc, Scheme.Hom.toImage_imageι]

  have key6 : ∀ ζ ζ' : SchemeHomOver (𝟙 S) z,
      prodFstPt (NeronModelInfra.schemeHomOverComp ζ ι) = prodFstPt (NeronModelInfra.schemeHomOverComp ζ' ι) →
        ζ = ζ' := by
    intro ζ ζ' e
    apply ι_inj
    apply prodPt_ext e
    rw [key4, key4, e]

  have hone : ∃ o : SchemeHomOver (𝟙 S) z, NeronModelInfra.schemeHomOverComp o ι = (L.prod L').one (𝟙 S) := by
    obtain ⟨ζ, hζ⟩ := key5 (L.one (𝟙 S))
    refine ⟨ζ, prodPt_ext ?_ ?_⟩
    · rw [hζ, RelativeGroupLaw.prod_one, prodFstPt_prodPairPt]
    · rw [key4, hζ, hh1, RelativeGroupLaw.prod_one, prodSndPt_prodPairPt]
  have hmul : ∀ a b : SchemeHomOver (𝟙 S) z, ∃ w' : SchemeHomOver (𝟙 S) z,
      NeronModelInfra.schemeHomOverComp w' ι =
        (L.prod L').mul (𝟙 S) (NeronModelInfra.schemeHomOverComp a ι) (NeronModelInfra.schemeHomOverComp b ι) := by
    intro a b
    obtain ⟨ζ, hζ⟩ := key5 (L.mul (𝟙 S) (prodFstPt (NeronModelInfra.schemeHomOverComp a ι))
      (prodFstPt (NeronModelInfra.schemeHomOverComp b ι)))
    refine ⟨ζ, prodPt_ext ?_ ?_⟩
    · rw [hζ, RelativeGroupLaw.prod_mul, prodFstPt_prodPairPt]
    · rw [key4, hζ, hh, RelativeGroupLaw.prod_mul, prodSndPt_prodPairPt, ← key4, ← key4]
  have hinv : ∀ a : SchemeHomOver (𝟙 S) z, ∃ w' : SchemeHomOver (𝟙 S) z,
      NeronModelInfra.schemeHomOverComp w' ι = (L.prod L').inv (𝟙 S) (NeronModelInfra.schemeHomOverComp a ι) := by
    intro a
    obtain ⟨ζ, hζ⟩ := key5 (L.inv (𝟙 S) (prodFstPt (NeronModelInfra.schemeHomOverComp a ι)))
    refine ⟨ζ, prodPt_ext ?_ ?_⟩
    · rw [hζ, RelativeGroupLaw.prod_inv, prodFstPt_prodPairPt]
    · rw [key4, hζ, hhinv, RelativeGroupLaw.prod_inv, prodSndPt_prodPairPt, ← key4]
  obtain ⟨LZ, hLZ⟩ :=
    RelativeGroupLaw.exists_relativeGroupLaw_comp_eq_mul_of_isReduced_of_isClosedImmersion_of_isAlgClosed
      (L.prod L') ι hone hmul hinv
  have hcZ : LZ.IsCommutative := by
    intro T t a b
    apply ι_inj t
    show NeronModelInfra.schemeHomOverComp (LZ.mul t a b) ι = NeronModelInfra.schemeHomOverComp (LZ.mul t b a) ι
    rw [hLZ, hLZ, hcB.mul_comm]

  let p : SchemeHomOver z f := ⟨ιZ ≫ pullback.fst f f', by simp only [Category.assoc]; rfl⟩
  have hp_fst : ∀ {T : Scheme.{0}} (t : T ⟶ S) (a : SchemeHomOver t z),
      NeronModelInfra.schemeHomOverComp a p = prodFstPt (NeronModelInfra.schemeHomOverComp a ι) := by
    intro T t a
    exact Subtype.ext (Category.assoc _ _ _).symm
  have hp : ∀ {T : Scheme.{0}} (t : T ⟶ S) (a b : SchemeHomOver t z),
      NeronModelInfra.schemeHomOverComp (LZ.mul t a b) p =
        L.mul t (NeronModelInfra.schemeHomOverComp a p) (NeronModelInfra.schemeHomOverComp b p) := by
    intro T t a b
    rw [hp_fst, hp_fst, hp_fst, hLZ, RelativeGroupLaw.prod_mul, prodFstPt_prodPairPt]
  haveI : IsProper p.1 := inferInstanceAs (IsProper (ιZ ≫ pullback.fst f f'))
  have hbij : Function.Bijective fun a : SchemeHomOver (𝟙 S) z => NeronModelInfra.schemeHomOverComp a p := by
    constructor
    · intro a b e
      apply key6
      rw [← hp_fst, ← hp_fst]
      exact e
    · intro Q
      obtain ⟨ζ, hζ⟩ := key5 Q
      exact ⟨ζ, (hp_fst _ ζ).trans hζ⟩
  haveI hiso : IsIso p.1 :=
    RelativeGroupLaw.isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero LZ hcZ L p hp hbij

  have hu : (inv p.1 ≫ ιZ ≫ pullback.snd f f') ≫ f' = f := by
    rw [Category.assoc, Category.assoc, pullback_snd_comp_eq_prodStr]
    show inv p.1 ≫ (ιZ ≫ pullback.fst f f') ≫ f = f
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  refine ⟨inv p.1 ≫ ιZ ≫ pullback.snd f f', hu, ?_⟩
  intro P
  obtain ⟨ζ, hζ⟩ := key5 P
  have hζ' : ζ.1 ≫ p.1 = P.1 := by
    rw [← hp_fst] at hζ
    exact congrArg Subtype.val hζ
  have e1 : P.1 ≫ inv p.1 = ζ.1 := by
    rw [← hζ', Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have e2 : mapPt (inv p.1 ≫ ιZ ≫ pullback.snd f f') hu P = prodSndPt (NeronModelInfra.schemeHomOverComp ζ ι) := by
    apply Subtype.ext
    show P.1 ≫ inv p.1 ≫ ιZ ≫ pullback.snd f f' = (ζ.1 ≫ ιZ) ≫ pullback.snd f f'
    rw [← Category.assoc, e1, Category.assoc]
  rw [e2, key4, hζ]

end Main

end AlgebraicGraphHomomorphism

end

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f)
    {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of k)) (L' : RelativeGroupLaw k f')
    (hA' : AbelianSchemePropertyBundle k f')

    (h : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f')
    (hh : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      h (L.mul (𝟙 (Spec (CommRingCat.of k))) P Q) = L'.mul (𝟙 (Spec (CommRingCat.of k))) (h P) (h Q))

    {n : ℕ} (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
    (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i)
    (hC : ∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i))
    (hsurj : ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
        (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
            (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
            (L.one (𝟙 (Spec (CommRingCat.of k)))) = P)

    (w : ∀ i : Fin n, C i ⟶ A') (hw : ∀ i : Fin n, w i ≫ f' = c i)
    (hhw : ∀ (i : Fin n) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i)),
      h (mapPt (ν i) (hν i) y) = mapPt (w i) (hw i) y) :
    ∃ (u : A ⟶ A') (hu : u ≫ f' = f),
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, mapPt u hu P = h P :=
  AlgebraicGraphHomomorphism.main k f L hA f' L' hA' h hh C c ν hν hC hsurj w hw hhw
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_mapPt_eq_of_forall_curve_eq_mapPt_of_isAlgClosed
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.prodInr_comp_prodFst GoodReductionJacobian.RelativeGroupLaw.prod_inv GoodReductionJacobian.prodInl_comp_prodSnd GoodReductionJacobian.prodInr_comp_prodSnd GoodReductionJacobian.prodInl_comp_prodFst GoodReductionJacobian.prodFstPt_prodPairPt GoodReductionJacobian.prodFst_coe GoodReductionJacobian.prodSndPt_prodPairPt GoodReductionJacobian.RelativeGroupLaw.prod_one GoodReductionJacobian.prodPairPt_coe GoodReductionJacobian.prodPairPt_prodFstPt_prodSndPt GoodReductionJacobian.prodFstPt_coe GoodReductionJacobian.RelativeGroupLaw.prod_mul GoodReductionJacobian.prodSndPt_coe GoodReductionJacobian.prodSnd_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_hom_mapPt_eq_of_forall_curve_eq_mapPt_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f)
    {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of k)) (L' : RelativeGroupLaw k f')
    (hA' : AbelianSchemePropertyBundle k f')

    (h : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f')
    (hh : ∀ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      h (L.mul (𝟙 (Spec (CommRingCat.of k))) P Q) = L'.mul (𝟙 (Spec (CommRingCat.of k))) (h P) (h Q))

    {n : ℕ} (C : Fin n → Scheme.{0}) (c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of k))
    (ν : ∀ i : Fin n, C i ⟶ A) (hν : ∀ i : Fin n, ν i ≫ f = c i)
    (hC : ∀ i : Fin n, IsProper (c i) ∧ SmoothOfRelativeDimension 1 (c i) ∧ IsIntegral (C i))
    (hsurj : ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      ∃ y : ∀ i : Fin n, SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i),
        (List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (y i))).foldr
            (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of k))) Q R)
            (L.one (𝟙 (Spec (CommRingCat.of k)))) = P)

    (w : ∀ i : Fin n, C i ⟶ A') (hw : ∀ i : Fin n, w i ≫ f' = c i)
    (hhw : ∀ (i : Fin n) (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c i)),
      h (mapPt (ν i) (hν i) y) = mapPt (w i) (hw i) y) :
    ∃ (u : A ⟶ A') (hu : u ≫ f' = f),
      ∀ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, mapPt u hu P = h P := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_hom_mapPt_eq_of_forall_curve_eq_mapPt_of_isAlgClosed.solution
end
