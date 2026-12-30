import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

structure ChartSetup (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] : Type (u + 1) where
  ambient : Scheme.{u}
  ambientStruct : ambient ⟶ Spec (CommRingCat.of k)
  isAffine_ambient : AlgebraicGeometry.IsAffine ambient
  smooth_ambientStruct : AlgebraicGeometry.Smooth ambientStruct
  locallyOfFiniteType_ambientStruct : AlgebraicGeometry.LocallyOfFiniteType ambientStruct
  quasiCompact_ambientStruct : AlgebraicGeometry.QuasiCompact ambientStruct
  emb : Y ⟶ ambient
  isClosedImmersion_emb : AlgebraicGeometry.IsClosedImmersion emb
  emb_comp : emb ≫ ambientStruct = pY
  ambientSeq : BlowupSeq ambient

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

instance instIsAffineAmbient (T : ChartSetup k Y pY) :
    AlgebraicGeometry.IsAffine T.ambient := T.isAffine_ambient

instance instSmoothAmbientStruct (T : ChartSetup k Y pY) :
    AlgebraicGeometry.Smooth T.ambientStruct := T.smooth_ambientStruct

instance instLocallyOfFiniteTypeAmbientStruct (T : ChartSetup k Y pY) :
    AlgebraicGeometry.LocallyOfFiniteType T.ambientStruct :=
  T.locallyOfFiniteType_ambientStruct

instance instQuasiCompactAmbientStruct (T : ChartSetup k Y pY) :
    AlgebraicGeometry.QuasiCompact T.ambientStruct := T.quasiCompact_ambientStruct

instance instIsClosedImmersionEmb (T : ChartSetup k Y pY) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.isClosedImmersion_emb

variable (T : ChartSetup k Y pY)

abbrev len : ℕ := T.ambientSeq.length

abbrev level (i : ℕ) : Scheme.{u} := T.ambientSeq.obj i

abbrev blowdown (i : ℕ) : T.level (i + 1) ⟶ T.level i := T.ambientSeq.blowupMap i

abbrev ambientCenter (i : ℕ) : (T.level i).IdealSheafData := T.ambientSeq.center i

def resolutionDef11 (i : ℕ) : (T.level i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.level j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.ambientSeq.isoZero.inv))
    (fun j ih => strictTransform (T.blowdown j) (T.ambientCenter j) ih) i

@[simp] theorem aliveIdeal_zero :
    T.resolutionDef11 0 = Scheme.Hom.ker (T.emb ≫ T.ambientSeq.isoZero.inv) := rfl

@[simp] theorem aliveIdeal_succ (i : ℕ) :
    T.resolutionDef11 (i + 1) =
      strictTransform (T.blowdown i) (T.ambientCenter i) (T.resolutionDef11 i) := rfl

abbrev resolutionDef17 (i : ℕ) : Scheme.{u} := (T.resolutionDef11 i).subscheme

abbrev resolutionDef21 (i : ℕ) : T.resolutionDef17 i ⟶ T.level i := (T.resolutionDef11 i).subschemeι

theorem comap_aliveIdeal_le (i : ℕ) :
    (T.resolutionDef11 i).comap (T.blowdown i) ≤ T.resolutionDef11 (i + 1) :=
  comap_le_strictTransform _ _ _

theorem exists_aliveMap (i : ℕ) :
    ∃ f : T.resolutionDef17 (i + 1) ⟶ T.resolutionDef17 i,
      f ≫ T.resolutionDef21 i = T.resolutionDef21 (i + 1) ≫ T.blowdown i := by
  have hle : T.resolutionDef11 i ≤ (T.resolutionDef11 (i + 1)).map (T.blowdown i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.comap_aliveIdeal_le i)
  exact ⟨(T.resolutionDef11 (i + 1)).subschemeMap (T.resolutionDef11 i) (T.blowdown i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.resolutionDef11 (i + 1)) (T.resolutionDef11 i)
      (T.blowdown i) hle⟩

def resolutionDef14 (i : ℕ) : T.resolutionDef17 (i + 1) ⟶ T.resolutionDef17 i := (T.exists_aliveMap i).choose

theorem aliveMap_comp (i : ℕ) :
    T.resolutionDef14 i ≫ T.resolutionDef21 i = T.resolutionDef21 (i + 1) ≫ T.blowdown i :=
  (T.exists_aliveMap i).choose_spec

def frozenComponents (i : ℕ) : Set (Set ↥(T.resolutionDef17 i)) :=
  {C | C ∈ irreducibleComponents ↥(T.resolutionDef17 i) ∧
    (T.resolutionDef21 i).base '' C ⊆ ((T.ambientCenter i).support : Set ↥(T.level i))}

theorem mem_frozenComponents (i : ℕ) (C : Set ↥(T.resolutionDef17 i)) :
    C ∈ T.frozenComponents i ↔
      C ∈ irreducibleComponents ↥(T.resolutionDef17 i) ∧
        (T.resolutionDef21 i).base '' C ⊆ ((T.ambientCenter i).support : Set ↥(T.level i)) := Iff.rfl

def frozenLocus (i : ℕ) : Set ↥(T.resolutionDef17 i) := ⋃₀ (T.frozenComponents i)

theorem frozenLocus_eq (i : ℕ) : T.frozenLocus i = ⋃₀ (T.frozenComponents i) := rfl

theorem isClosed_frozenLocus (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.resolutionDef17 i)] :
    IsClosed (T.frozenLocus i) := by
  have hIC : (irreducibleComponents ↥(T.resolutionDef17 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.frozenComponents i ⊆ irreducibleComponents ↥(T.resolutionDef17 i) :=
    fun C hC => ((T.mem_frozenComponents i C).mp hC).1
  have hfin : (T.frozenComponents i).Finite := hIC.subset hsub
  rw [T.frozenLocus_eq i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def frozenClosed (i : ℕ) : TopologicalSpace.Closeds ↥(T.resolutionDef17 i) :=
  ⟨closure (T.frozenLocus i), isClosed_closure⟩

theorem frozenClosed_coe (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.resolutionDef17 i)] :
    (T.frozenClosed i : Set ↥(T.resolutionDef17 i)) = T.frozenLocus i := by
  show closure (T.frozenLocus i) = T.frozenLocus i
  exact (T.isClosed_frozenLocus i).closure_eq

def frozenIdeal (i : ℕ) : (T.resolutionDef17 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.frozenClosed i)

theorem frozenIdeal_eq (i : ℕ) :
    T.frozenIdeal i = Scheme.IdealSheafData.vanishingIdeal (T.frozenClosed i) := rfl

abbrev frozenScheme (i : ℕ) : Scheme.{u} := (T.frozenIdeal i).subscheme

abbrev frozenι (i : ℕ) : T.frozenScheme i ⟶ T.resolutionDef17 i := (T.frozenIdeal i).subschemeι

def frozenCompl (i : ℕ) : (T.resolutionDef17 i).Opens := (T.frozenClosed i).compl

theorem frozenCompl_coe (i : ℕ) :
    ((T.frozenCompl i : (T.resolutionDef17 i).Opens) : Set ↥(T.resolutionDef17 i)) =
      (T.frozenClosed i : Set ↥(T.resolutionDef17 i))ᶜ := rfl

def ambientCenterTrace (i : ℕ) : (T.resolutionDef17 i).IdealSheafData :=
  (T.ambientCenter i).comap (T.resolutionDef21 i)

theorem ambientCenterTrace_eq (i : ℕ) :
    T.ambientCenterTrace i = (T.ambientCenter i).comap (T.resolutionDef21 i) := rfl

def resolutionDef9 (i : ℕ) : (T.resolutionDef17 i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.ambientCenterTrace i).comap (T.frozenCompl i).ι).subschemeι ≫ (T.frozenCompl i).ι)

theorem aliveCenter_eq (i : ℕ) :
    T.resolutionDef9 i =
      Scheme.Hom.ker
        (((T.ambientCenterTrace i).comap (T.frozenCompl i).ι).subschemeι ≫
          (T.frozenCompl i).ι) := rfl

def frozenTotal (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.frozenScheme j) i

@[simp] theorem frozenTotal_zero : T.frozenTotal 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem frozenTotal_succ (i : ℕ) :
    T.frozenTotal (i + 1) = (T.frozenTotal i ⨿ T.frozenScheme i) := rfl

abbrev totalSpace (i : ℕ) : Scheme.{u} := T.resolutionDef17 i ⨿ T.frozenTotal i

def transition (i : ℕ) : T.totalSpace (i + 1) ⟶ T.totalSpace i :=
  coprod.desc (T.resolutionDef14 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
        (T.frozenι i ≫ coprod.inl) :
      T.frozenTotal i ⨿ T.frozenScheme i ⟶ T.totalSpace i)

theorem transition_inl (i : ℕ) :
    (coprod.inl : T.resolutionDef17 (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.transition i =
      T.resolutionDef14 i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i) := by
  exact coprod.inl_desc (T.resolutionDef14 i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i))
    (coprod.desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
      (T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)) :
      T.frozenTotal i ⨿ T.frozenScheme i ⟶ T.totalSpace i)

theorem transition_inr_inl (i : ℕ) :
    (coprod.inl : T.frozenTotal i ⟶ T.frozenTotal (i + 1)) ≫
        (coprod.inr : T.frozenTotal (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.transition i =
      (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i) := by
  have h : (coprod.inr : T.frozenTotal (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.transition i =
      (coprod.desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
          (T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)) :
        T.frozenTotal i ⨿ T.frozenScheme i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.frozenTotal (i + 1) ⟶ T.totalSpace i =>
        (coprod.inl : T.frozenTotal i ⟶ T.frozenTotal (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
      (T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)))

theorem transition_inr_inr (i : ℕ) :
    (coprod.inr : T.frozenScheme i ⟶ T.frozenTotal (i + 1)) ≫
        (coprod.inr : T.frozenTotal (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.transition i =
      T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i) := by
  have h1 : (coprod.inr : T.frozenTotal (i + 1) ⟶ T.totalSpace (i + 1)) ≫ T.transition i =
      (coprod.desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
          (T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)) :
        T.frozenTotal i ⨿ T.frozenScheme i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.frozenScheme i ⟶ T.frozenTotal i ⨿ T.frozenScheme i) ≫
      (coprod.desc (coprod.inr : T.frozenTotal i ⟶ T.totalSpace i)
          (T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)) :
        T.frozenTotal i ⨿ T.frozenScheme i ⟶ T.totalSpace i) =
      T.frozenι i ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.frozenTotal (i + 1) ⟶ T.totalSpace i =>
        (coprod.inr : T.frozenScheme i ⟶ T.frozenTotal (i + 1)) ≫ f) h1)
    h2

def totalCenter (i : ℕ) : (T.totalSpace i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.resolutionDef9 i).subschemeι ≫ (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i))

theorem totalCenter_eq (i : ℕ) :
    T.totalCenter i =
      Scheme.Hom.ker
        ((T.resolutionDef9 i).subschemeι ≫
          (coprod.inl : T.resolutionDef17 i ⟶ T.totalSpace i)) := rfl

private theorem exists_kerSubschemeIso_of_isClosedImmersion {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem exists_coprodIso_of_isInitial {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem exists_totalIsoZero :
    ∃ e : T.totalSpace 0 ≅ Y,
      (coprod.inl : T.resolutionDef17 0 ⟶ T.totalSpace 0) ≫ e.hom ≫
          (T.emb ≫ T.ambientSeq.isoZero.inv) = T.resolutionDef21 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.ambientSeq.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := exists_kerSubschemeIso_of_isClosedImmersion
    (T.emb ≫ T.ambientSeq.isoZero.inv)
  have hB : IsInitial (T.frozenTotal 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    exists_coprodIso_of_isInitial (A := T.resolutionDef17 0) (B := T.frozenTotal 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.ambientSeq.isoZero.inv)) he

def totalIsoZero : T.totalSpace 0 ≅ Y := T.exists_totalIsoZero.choose

theorem totalIsoZero_spec :
    (coprod.inl : T.resolutionDef17 0 ⟶ T.totalSpace 0) ≫ T.totalIsoZero.hom ≫
        (T.emb ≫ T.ambientSeq.isoZero.inv) = T.resolutionDef21 0 :=
  T.exists_totalIsoZero.choose_spec

def totalTower : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.transition i).op)).leftOp

theorem totalTower_obj (i : ℕ) : T.totalTower.obj (Opposite.op i) = T.totalSpace i := rfl

theorem totalTower_map_succ (i : ℕ) :
    T.totalTower.map (homOfLE (Nat.le_succ i)).op = T.transition i := by
  show ((Functor.ofSequence (fun j => (T.transition j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.transition i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def IsExtractionBlowup : Prop :=
  ∀ i, i < T.len → IsBlowup (T.totalTower.map (homOfLE (Nat.le_succ i)).op) (T.totalCenter i)

def rawSeq (h : T.IsExtractionBlowup) : BlowupSeq Y where
  length := T.len
  tower := T.totalTower
  isoZero := T.totalIsoZero
  center := T.totalCenter
  isBlowup := h

@[simp] theorem rawSeq_length (h : T.IsExtractionBlowup) : (T.rawSeq h).length = T.len := rfl

@[simp] theorem rawSeq_tower (h : T.IsExtractionBlowup) : (T.rawSeq h).tower = T.totalTower := rfl

theorem rawSeq_isoZero (h : T.IsExtractionBlowup) : (T.rawSeq h).isoZero = T.totalIsoZero := rfl

@[simp] theorem rawSeq_center (h : T.IsExtractionBlowup) (i : ℕ) :
    (T.rawSeq h).center i = T.totalCenter i := rfl

def prunedSeq (h : T.IsExtractionBlowup) : BlowupSeq Y := (T.rawSeq h).prune

end ChartSetup

private theorem locallyOfFiniteType_affineSpaceIdxStruct_ulift (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (affineSpaceIdxStruct k (ULift.{u} (Fin n))) := by
  unfold affineSpaceIdxStruct
  infer_instance

private theorem quasiCompact_affineSpaceIdxStruct_ulift (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (affineSpaceIdxStruct k (ULift.{u} (Fin n))) := by
  unfold affineSpaceIdxStruct
  infer_instance

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

def toChartSetup (S : ExtractSetup k Y pY) : ChartSetup k Y pY where
  ambient := S.ambient
  ambientStruct := S.ambientStruct
  isAffine_ambient := inferInstance
  smooth_ambientStruct := S.ambient_smooth
  locallyOfFiniteType_ambientStruct := locallyOfFiniteType_affineSpaceIdxStruct_ulift k S.dim
  quasiCompact_ambientStruct := quasiCompact_affineSpaceIdxStruct_ulift k S.dim
  emb := S.emb
  isClosedImmersion_emb := S.emb_closedImmersion
  emb_comp := S.emb_comp
  ambientSeq := S.ambientSeq

theorem toChartSetup_ambient (S : ExtractSetup k Y pY) :
    S.toChartSetup.ambient = S.ambient := rfl

theorem toChartSetup_emb (S : ExtractSetup k Y pY) :
    S.toChartSetup.emb = S.emb := rfl

theorem toChartSetup_ambientSeq (S : ExtractSetup k Y pY) :
    S.toChartSetup.ambientSeq = S.ambientSeq := rfl

theorem toChartSetup_level (S : ExtractSetup k Y pY) (i : ℕ) :
    S.toChartSetup.level i = S.level i := rfl

theorem toChartSetup_aliveIdeal (S : ExtractSetup k Y pY) (i : ℕ) :
    S.toChartSetup.resolutionDef11 i = S.resolutionDef11 i := rfl

theorem toChartSetup_isExtractionBlowup (S : ExtractSetup k Y pY) :
    S.toChartSetup.IsExtractionBlowup ↔ S.IsExtractionBlowup := Iff.rfl

theorem toChartSetup_rawSeq (S : ExtractSetup k Y pY) (h : S.IsExtractionBlowup) :
    S.toChartSetup.rawSeq ((toChartSetup_isExtractionBlowup S).mpr h) = S.rawSeq h := rfl

theorem toChartSetup_prunedSeq (S : ExtractSetup k Y pY) (h : S.IsExtractionBlowup) :
    S.toChartSetup.prunedSeq ((toChartSetup_isExtractionBlowup S).mpr h) = S.prunedSeq h := by
  show (S.toChartSetup.rawSeq ((toChartSetup_isExtractionBlowup S).mpr h)).prune
      = (S.rawSeq h).prune
  exact congrArg BlowupSeq.prune (toChartSetup_rawSeq S h)

end ExtractSetup

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

def toChartSetup (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) : ChartSetup k Y pY where
  ambient := D.ambient
  ambientStruct := D.ambientStruct
  isAffine_ambient := D.isAffine_ambient
  smooth_ambientStruct := D.smooth_ambientStruct
  locallyOfFiniteType_ambientStruct := D.locallyOfFiniteType_ambientStruct
  quasiCompact_ambientStruct := D.quasiCompact_ambientStruct
  emb := D.emb
  isClosedImmersion_emb := D.isClosedImmersion_emb
  emb_comp := D.comp_eq
  ambientSeq :=
    (A k D.ambient D.ambientStruct (Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker
      ([] : List D.ambient.IdealSheafData) D.sncEmpty).toBlowupSeq

theorem toChartSetup_ambient (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    (D.toChartSetup A).ambient = D.ambient := rfl

theorem toChartSetup_emb (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    (D.toChartSetup A).emb = D.emb := rfl

theorem toChartSetup_ambientSeq (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    (D.toChartSetup A).ambientSeq =
      (A k D.ambient D.ambientStruct (Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker
        ([] : List D.ambient.IdealSheafData) D.sncEmpty).toBlowupSeq := rfl

end EmbeddingDatum

def ChartExtractionWorks (A : PrincAlg.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pY),
    (D.toChartSetup A).IsExtractionBlowup

def embeddedRuleOfPrinc (A : PrincAlg.{u}) (h : ChartExtractionWorks A) : EmbeddedRule.{u} := by
  intro k _ _ Y pY _ _ _ _ D
  exact (D.toChartSetup A).prunedSeq (h k Y pY D)

theorem embeddedRuleOfPrinc_apply (A : PrincAlg.{u}) (h : ChartExtractionWorks A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y pY) :
    embeddedRuleOfPrinc A h k Y pY D = (D.toChartSetup A).prunedSeq (h k Y pY D) := rfl

def affineSpaceChart (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY] :
    EmbeddingDatum k Y pY where
  ambient := affineSpaceIdx k (ULift.{u} (Fin (hemb k Y pY).choose))
  ambientStruct := affineSpaceIdxStruct k (ULift.{u} (Fin (hemb k Y pY).choose))
  emb := (hemb k Y pY).choose_spec.choose
  isAffine_ambient := inferInstance
  smooth_ambientStruct := hsm k ((hemb k Y pY).choose)
  locallyOfFiniteType_ambientStruct :=
    locallyOfFiniteType_affineSpaceIdxStruct_ulift k ((hemb k Y pY).choose)
  quasiCompact_ambientStruct :=
    quasiCompact_affineSpaceIdxStruct_ulift k ((hemb k Y pY).choose)
  isClosedImmersion_emb := (hemb k Y pY).choose_spec.choose_spec.1
  nonzeroOnComponents_ker := (hemb k Y pY).choose_spec.choose_spec.2.1
  comp_eq := (hemb k Y pY).choose_spec.choose_spec.2.2
  sncEmpty := hsnc k ((hemb k Y pY).choose)

theorem affineSpaceChart_toChartSetup (A : PrincAlg.{u}) (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY] :
    (affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A =
      (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).toChartSetup := rfl

def affineSpaceSelection (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    EmbeddedSelection.{u} := by
  intro k _ _ Y pY _ _ _ _
  exact affineSpaceChart hemb hsnc hsm k Y pY

theorem affineSpaceSelection_apply (hemb : AffineEmbedsInAffineSpace.{u})
    (hsnc : DescentDef1.{u}) (hsm : AffineSpaceIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    affineSpaceSelection hemb hsnc hsm k Y pY = affineSpaceChart hemb hsnc hsm k Y pY := rfl

theorem embeddedRuleOfPrinc_affineSpaceChart (A : PrincAlg.{u}) (h : ChartExtractionWorks A)
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (hw : ExtractionWorks A hemb hsnc hsm)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    embeddedRuleOfPrinc A h k Y pY (affineSpaceChart hemb hsnc hsm k Y pY) =
      extractedAffineRule A hemb hsnc hsm hw k Y pY := by
  have hT := affineSpaceChart_toChartSetup A hemb hsnc hsm k Y pY
  have key : ∀ (T₁ T₂ : ChartSetup k Y pY), T₁ = T₂ →
      ∀ (h₁ : T₁.IsExtractionBlowup) (h₂ : T₂.IsExtractionBlowup),
        T₁.prunedSeq h₁ = T₂.prunedSeq h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc embeddedRuleOfPrinc A h k Y pY (affineSpaceChart hemb hsnc hsm k Y pY)
      = ((affineSpaceChart hemb hsnc hsm k Y pY).toChartSetup A).prunedSeq
          (h k Y pY (affineSpaceChart hemb hsnc hsm k Y pY)) :=
        embeddedRuleOfPrinc_apply A h k Y pY (affineSpaceChart hemb hsnc hsm k Y pY)
    _ = ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).toChartSetup).prunedSeq
          ((ExtractSetup.toChartSetup_isExtractionBlowup
            (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)).mpr (hw k Y pY)) :=
        key _ _ hT _ _
    _ = (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).prunedSeq (hw k Y pY) :=
        ExtractSetup.toChartSetup_prunedSeq (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY)
          (hw k Y pY)
    _ = extractedAffineRule A hemb hsnc hsm hw k Y pY := rfl

end Hironaka

end
