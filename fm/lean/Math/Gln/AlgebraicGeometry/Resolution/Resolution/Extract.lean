import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

structure ExtractSetup (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] : Type (u + 1) where
  princ : PrincAlg.{u}
  dim : ℕ
  emb : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin dim))
  emb_closedImmersion : AlgebraicGeometry.IsClosedImmersion emb
  emb_nonzeroOnComponents : NonzeroOnComponents (Scheme.Hom.ker emb)
  emb_comp : emb ≫ affineSpaceIdxStruct k (ULift.{u} (Fin dim)) = pY
  ambient_smooth : AlgebraicGeometry.Smooth (affineSpaceIdxStruct k (ULift.{u} (Fin dim)))
  resolutionField1 : CoordinatesDef2 (affineSpaceIdxStruct k (ULift.{u} (Fin dim)))
      ([] : List (affineSpaceIdx k (ULift.{u} (Fin dim))).IdealSheafData)

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : ExtractSetup k Y pY)

abbrev ambient : Scheme.{u} := affineSpaceIdx k (ULift.{u} (Fin S.dim))

abbrev ambientStruct : S.ambient ⟶ Spec (CommRingCat.of k) :=
  affineSpaceIdxStruct k (ULift.{u} (Fin S.dim))

def princSeq : MarkedSeq S.ambientStruct (Scheme.Hom.ker S.emb)
    ([] : List S.ambient.IdealSheafData) :=
  haveI := S.ambient_smooth
  S.princ k S.ambient S.ambientStruct (Scheme.Hom.ker S.emb) S.emb_nonzeroOnComponents []
    S.resolutionField1

def ambientSeq : BlowupSeq S.ambient := S.princSeq.toBlowupSeq

abbrev len : ℕ := S.ambientSeq.length

abbrev level (i : ℕ) : Scheme.{u} := S.ambientSeq.obj i

abbrev blowdown (i : ℕ) : S.level (i + 1) ⟶ S.level i := S.ambientSeq.blowupMap i

abbrev ambientCenter (i : ℕ) : (S.level i).IdealSheafData := S.ambientSeq.center i

def resolutionDef11 (i : ℕ) : (S.level i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.level j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv))
    (fun j ih => strictTransform (S.blowdown j) (S.ambientCenter j) ih) i

@[simp] theorem aliveIdeal_zero :
    S.resolutionDef11 0 = Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv) := rfl

@[simp] theorem aliveIdeal_succ (i : ℕ) :
    S.resolutionDef11 (i + 1) =
      strictTransform (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i) := rfl

abbrev resolutionDef17 (i : ℕ) : Scheme.{u} := (S.resolutionDef11 i).subscheme

abbrev resolutionDef21 (i : ℕ) : S.resolutionDef17 i ⟶ S.level i := (S.resolutionDef11 i).subschemeι

theorem aliveScheme_noetherianSpace (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.level i)] :
    TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) :=
  noetherianSpace_subscheme (S.resolutionDef11 i)

theorem exists_aliveMap (i : ℕ) :
    ∃ f : S.resolutionDef17 (i + 1) ⟶ S.resolutionDef17 i,
      f ≫ S.resolutionDef21 i = S.resolutionDef21 (i + 1) ≫ S.blowdown i := by
  have hle : S.resolutionDef11 i ≤ (S.resolutionDef11 (i + 1)).map (S.blowdown i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.resolutionDef11 i) (S.blowdown i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.blowdown i)
      (comap_le_strictTransform (S.blowdown i) (S.ambientCenter i) (S.resolutionDef11 i))
  exact ⟨(S.resolutionDef11 (i + 1)).subschemeMap (S.resolutionDef11 i) (S.blowdown i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def resolutionDef14 (i : ℕ) : S.resolutionDef17 (i + 1) ⟶ S.resolutionDef17 i := (S.exists_aliveMap i).choose

theorem aliveMap_comp (i : ℕ) :
    S.resolutionDef14 i ≫ S.resolutionDef21 i = S.resolutionDef21 (i + 1) ≫ S.blowdown i :=
  (S.exists_aliveMap i).choose_spec

def frozenComponents (i : ℕ) : Set (Set ↥(S.resolutionDef17 i)) :=
  {C | C ∈ irreducibleComponents ↥(S.resolutionDef17 i) ∧
    (S.resolutionDef21 i).base '' C ⊆ ((S.ambientCenter i).support : Set ↥(S.level i))}

theorem mem_frozenComponents (i : ℕ) (C : Set ↥(S.resolutionDef17 i)) :
    C ∈ S.frozenComponents i ↔
      C ∈ irreducibleComponents ↥(S.resolutionDef17 i) ∧
        (S.resolutionDef21 i).base '' C ⊆ ((S.ambientCenter i).support : Set ↥(S.level i)) := Iff.rfl

def frozenLocus (i : ℕ) : Set ↥(S.resolutionDef17 i) := ⋃₀ (S.frozenComponents i)

theorem frozenLocus_eq (i : ℕ) : S.frozenLocus i = ⋃₀ (S.frozenComponents i) := rfl

theorem isClosed_frozenLocus (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)] :
    IsClosed (S.frozenLocus i) := by
  have hfin : (irreducibleComponents ↥(S.resolutionDef17 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.frozenComponents i ⊆ irreducibleComponents ↥(S.resolutionDef17 i) := fun C hC =>
    ((S.mem_frozenComponents i C).mp hC).1
  have hfin' : (S.frozenComponents i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.frozenComponents i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion hfin'
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def frozenClosed (i : ℕ) : TopologicalSpace.Closeds ↥(S.resolutionDef17 i) :=
  ⟨closure (S.frozenLocus i), isClosed_closure⟩

theorem frozenClosed_coe (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)] :
    (S.frozenClosed i : Set ↥(S.resolutionDef17 i)) = S.frozenLocus i := by
  show closure (S.frozenLocus i) = S.frozenLocus i
  exact (S.isClosed_frozenLocus i).closure_eq

def frozenIdeal (i : ℕ) : (S.resolutionDef17 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.frozenClosed i)

theorem frozenIdeal_eq (i : ℕ) :
    S.frozenIdeal i = Scheme.IdealSheafData.vanishingIdeal (S.frozenClosed i) := rfl

abbrev frozenScheme (i : ℕ) : Scheme.{u} := (S.frozenIdeal i).subscheme

abbrev frozenι (i : ℕ) : S.frozenScheme i ⟶ S.resolutionDef17 i := (S.frozenIdeal i).subschemeι

def frozenCompl (i : ℕ) : (S.resolutionDef17 i).Opens := (S.frozenClosed i).compl

theorem frozenCompl_coe (i : ℕ) :
    ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)) =
      (S.frozenClosed i : Set ↥(S.resolutionDef17 i))ᶜ := rfl

def ambientCenterTrace (i : ℕ) : (S.resolutionDef17 i).IdealSheafData :=
  (S.ambientCenter i).comap (S.resolutionDef21 i)

theorem ambientCenterTrace_eq (i : ℕ) :
    S.ambientCenterTrace i = (S.ambientCenter i).comap (S.resolutionDef21 i) := rfl

def resolutionDef9 (i : ℕ) : (S.resolutionDef17 i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫ (S.frozenCompl i).ι)

theorem aliveCenter_eq (i : ℕ) :
    S.resolutionDef9 i =
      Scheme.Hom.ker
        (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫
          (S.frozenCompl i).ι) := rfl

def frozenTotal (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.frozenScheme j) i

@[simp] theorem frozenTotal_zero : S.frozenTotal 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem frozenTotal_succ (i : ℕ) :
    S.frozenTotal (i + 1) = (S.frozenTotal i ⨿ S.frozenScheme i) := rfl

abbrev totalSpace (i : ℕ) : Scheme.{u} := S.resolutionDef17 i ⨿ S.frozenTotal i

def transition (i : ℕ) : S.totalSpace (i + 1) ⟶ S.totalSpace i :=
  coprod.desc (S.resolutionDef14 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i)
        (S.frozenι i ≫ coprod.inl) :
      S.frozenTotal i ⨿ S.frozenScheme i ⟶ S.totalSpace i)

theorem transition_inl (i : ℕ) :
    (coprod.inl : S.resolutionDef17 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.transition i =
      S.resolutionDef14 i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) := by
  exact coprod.inl_desc _ _

def totalCenter (i : ℕ) : (S.totalSpace i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.resolutionDef9 i).subschemeι ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i))

theorem totalCenter_eq (i : ℕ) :
    S.totalCenter i =
      Scheme.Hom.ker
        ((S.resolutionDef9 i).subschemeι ≫
          (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) := rfl

private theorem exists_coprodRightUnitor_inl_comp {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem exists_kerSubschemeIso {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have hci2 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have hm2 : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem exists_totalIsoZero :
    ∃ e : S.totalSpace 0 ≅ Y,
      (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ e.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv) = S.resolutionDef21 0 := by
  have := S.emb_closedImmersion
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.ambientSeq.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := exists_kerSubschemeIso (S.emb ≫ S.ambientSeq.isoZero.inv)
  exact exists_coprodRightUnitor_inl_comp (Scheme.Hom.ker (S.emb ≫ S.ambientSeq.isoZero.inv))
    (S.emb ≫ S.ambientSeq.isoZero.inv) e0 he0

def totalIsoZero : S.totalSpace 0 ≅ Y := S.exists_totalIsoZero.choose

theorem totalIsoZero_spec :
    (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom ≫
        (S.emb ≫ S.ambientSeq.isoZero.inv) = S.resolutionDef21 0 :=
  S.exists_totalIsoZero.choose_spec

def totalTower : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.transition i).op)).leftOp

theorem totalTower_obj (i : ℕ) : S.totalTower.obj (Opposite.op i) = S.totalSpace i := rfl

theorem totalTower_map_succ (i : ℕ) :
    S.totalTower.map (homOfLE (Nat.le_succ i)).op = S.transition i := by
  show ((Functor.ofSequence fun j => (S.transition j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.transition i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def IsExtractionBlowup : Prop :=
  ∀ i, i < S.len → IsBlowup (S.totalTower.map (homOfLE (Nat.le_succ i)).op) (S.totalCenter i)

def rawSeq (h : S.IsExtractionBlowup) : BlowupSeq Y where
  length := S.len
  tower := S.totalTower
  isoZero := S.totalIsoZero
  center := S.totalCenter
  isBlowup := h

@[simp] theorem rawSeq_length (h : S.IsExtractionBlowup) : (S.rawSeq h).length = S.len := rfl

@[simp] theorem rawSeq_tower (h : S.IsExtractionBlowup) : (S.rawSeq h).tower = S.totalTower := rfl

theorem rawSeq_isoZero (h : S.IsExtractionBlowup) : (S.rawSeq h).isoZero = S.totalIsoZero := rfl

@[simp] theorem rawSeq_center (h : S.IsExtractionBlowup) (i : ℕ) :
    (S.rawSeq h).center i = S.totalCenter i := rfl

def prunedSeq (h : S.IsExtractionBlowup) : BlowupSeq Y := (S.rawSeq h).prune

end ExtractSetup

def ExtractSetup.ofAffine (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY] :
    ExtractSetup k Y pY where
  princ := A
  dim := (hemb k Y pY).choose
  emb := (hemb k Y pY).choose_spec.choose
  emb_closedImmersion := (hemb k Y pY).choose_spec.choose_spec.1
  emb_nonzeroOnComponents := (hemb k Y pY).choose_spec.choose_spec.2.1
  emb_comp := (hemb k Y pY).choose_spec.choose_spec.2.2
  ambient_smooth := hsm k ((hemb k Y pY).choose)
  resolutionField1 := hsnc k ((hemb k Y pY).choose)

def ExtractionWorks (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).IsExtractionBlowup

def extractedAffineRule (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (h : ExtractionWorks A hemb hsnc hsm) : AffineRule.{u} := by
  intro k _ _ Y pY _ _ _ _
  exact (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).prunedSeq (h k Y pY)

end Hironaka

end
