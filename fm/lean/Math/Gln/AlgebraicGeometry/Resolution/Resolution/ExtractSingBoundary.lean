import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineFrozenConditions
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartAliveTopology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractCenterLocus
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractComponents
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem base_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem isIso_stalkMap_openImmersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace ExtractSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : ExtractSetup k Y pY)

private theorem mem_support_ker_image {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← base_comp_apply, hfac]⟩

theorem mem_support_aliveCenter_of_mem_support_ambientCenter (i : ℕ) (p : ↥(S.resolutionDef17 i))
    (hp : p ∈ ((S.frozenCompl i : (S.resolutionDef17 i).Opens) : Set ↥(S.resolutionDef17 i)))
    (hmem : (S.resolutionDef21 i).base p ∈ ((S.ambientCenter i).support : Set ↥(S.level i))) :
    p ∈ (((S.resolutionDef9 i).support : TopologicalSpace.Closeds ↥(S.resolutionDef17 i)) :
      Set ↥(S.resolutionDef17 i)) := by
  have hU : p ∈ S.frozenCompl i := hp
  have htrace : p ∈ ((S.ambientCenterTrace i).support : Set ↥(S.resolutionDef17 i)) := by
    rw [S.ambientCenterTrace_eq i]
    exact Scheme.IdealSheafData.mem_support_comap.mpr hmem
  have hq0 : (⟨p, hU⟩ : ↥(S.frozenCompl i)) ∈
      ((((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).support :
        TopologicalSpace.Closeds ↥(S.frozenCompl i).toScheme) :
        Set ↥(S.frozenCompl i).toScheme) :=
    Scheme.IdealSheafData.mem_support_comap.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at hq0
  obtain ⟨q, hq⟩ := hq0
  have hmain := mem_support_ker_image
    (((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).subschemeι ≫ (S.frozenCompl i).ι) q
  rw [base_comp_apply, hq] at hmain
  rw [S.aliveCenter_eq i]
  exact hmain

private theorem mem_singularLocus_of_not_clear_aux
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hopen : ∀ j < S.len, IsOpen (S.frozenLocus j))
    (hcent : S.ResolutionDef4) :
    ∀ (i : ℕ), i ≤ S.len → ∀ p : ↥(S.resolutionDef17 i),
      ¬ S.toChartSetup.Clear i ((S.resolutionDef21 i).base p) →
      (S.resolutionDef10 i ≫ S.resolutionDef20).base p ∈
        ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hNl : ∀ m, m ≤ S.len → TopologicalSpace.NoetherianSpace ↥(S.level m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.toChartSetup.clear_zero _) hp
  | succ j ih =>
      intro hj p hp
      have hjlt : j < S.len := Nat.lt_of_succ_le hj
      have hjle : j ≤ S.len := Nat.le_of_lt hjlt
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.level j) := hNl j hjle
      have hNa : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 j) :=
        S.aliveScheme_noetherianSpace j
      have hNl' : TopologicalSpace.NoetherianSpace ↥(S.level (j + 1)) := hNl (j + 1) hj
      have key : (S.resolutionDef21 j).base ((S.resolutionDef14 j).base p)
          = (S.blowdown j).base ((S.resolutionDef21 (j + 1)).base p) := by
        have h : (S.resolutionDef14 j ≫ S.resolutionDef21 j).base p
            = (S.resolutionDef21 (j + 1) ≫ S.blowdown j).base p := by
          rw [S.aliveMap_comp j]
        simpa using h
      have hdown : (S.resolutionDef10 (j + 1) ≫ S.resolutionDef20).base p
          = (S.resolutionDef10 j ≫ S.resolutionDef20).base ((S.resolutionDef14 j).base p) := by
        simp
      rw [hdown]
      by_cases hc : (S.blowdown j).base ((S.resolutionDef21 (j + 1)).base p) ∈
          ((S.ambientCenter j).support : Set ↥(S.level j))
      · have hfc : (S.resolutionDef14 j).base p ∈
            ((S.frozenCompl j : (S.resolutionDef17 j).Opens) : Set ↥(S.resolutionDef17 j)) :=
          S.resolution_lemma63 j hjlt hNa hNl' (hopen j hjlt) ⟨p, rfl⟩
        have hmem : (S.resolutionDef21 j).base ((S.resolutionDef14 j).base p) ∈
            ((S.ambientCenter j).support : Set ↥(S.level j)) := by
          rw [key]
          exact hc
        exact hcent j hjlt ((S.resolutionDef14 j).base p)
          (S.mem_support_aliveCenter_of_mem_support_ambientCenter j ((S.resolutionDef14 j).base p)
            hfc hmem)
      · refine ih hjle ((S.resolutionDef14 j).base p) ?_
        intro hcl
        have hcl' : S.toChartSetup.Clear j ((S.blowdown j).base ((S.resolutionDef21 (j + 1)).base p)) := by
          rw [← key]
          exact hcl
        exact hp ((S.toChartSetup.clear_succ j ((S.resolutionDef21 (j + 1)).base p)).mpr ⟨hc, hcl'⟩)

theorem mem_singularLocus_of_not_clear [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hopen : ∀ j < S.len, IsOpen (S.frozenLocus j))
    (hcent : S.ResolutionDef4)
    (i : ℕ) (hi : i ≤ S.len) (p : ↥(S.resolutionDef17 i))
    (hp : ¬ S.toChartSetup.Clear i ((S.resolutionDef21 i).base p)) :
    (S.resolutionDef10 i ≫ S.resolutionDef20).base p ∈
      ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  mem_singularLocus_of_not_clear_aux S hN hopen hcent i hi p hp

private theorem mem_support_strictTransform {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (hZ : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((Hironaka.strictTransform π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [Hironaka.support_strictTransform π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD hZ))

private theorem clear_of_forall_notMem_boundary_aux
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) :
    ∀ (i : ℕ), i ≤ S.princSeq.length → ∀ x : ↥(S.princSeq.obj i),
      (∀ E ∈ S.princSeq.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.princSeq.obj i)) :
          Set ↥(S.princSeq.obj i))) →
      S.toChartSetup.Clear i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.toChartSetup.clear_zero x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.princSeq.length := hi
      have hbnd := S.princSeq.boundary_succ_eq i hilt
      have hexc : S.princSeq.exceptional i ∈ S.princSeq.boundary (i + 1) := by
        rw [hbnd]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.princSeq.blowupMap i).base x) ∉
          (((S.princSeq.center i).support :
            TopologicalSpace.Closeds ↥(S.princSeq.obj i)) : Set ↥(S.princSeq.obj i)) := by
        intro hmem
        refine hx _ hexc ?_
        rw [S.princSeq.exceptional_eq i]
        exact Scheme.IdealSheafData.mem_support_comap.mpr hmem
      refine (S.toChartSetup.clear_succ i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.princSeq.blowupMap i).base x) ?_
      intro E hE hmem
      have hLN : AlgebraicGeometry.IsLocallyNoetherian (S.princSeq.obj (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (Hironaka.strictTransform (S.princSeq.blowupMap i) (S.princSeq.center i) E)
        ?_ ?_
      · rw [hbnd]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @mem_support_strictTransform (S.princSeq.obj i) (S.princSeq.obj (i + 1))
          (S.princSeq.blowupMap i) hLN (S.princSeq.center i) E x hmem hnc

theorem clear_of_forall_notMem_boundary
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (i : ℕ) (hi : i ≤ S.len) (x : ↥(S.level i))
    (hx : ∀ E ∈ S.boundary i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.level i)) :
      Set ↥(S.level i))) :
    S.toChartSetup.Clear i x :=
  clear_of_forall_notMem_boundary_aux S hN i hi x hx

private theorem isIso_comp_commRingCat {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (hv : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := hv
  infer_instance

private theorem isIso_of_isIso_comp_right {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hv : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := hv
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem isIso_stalkMap_of_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact isIso_of_isIso_comp_right _ _ hf hfg

private theorem comap_injective_of_isIso {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem strictTransform_comap_ι {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (Hironaka.strictTransform π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [Hironaka.strictTransform_eq_ker_restrict π Z D]
  exact Hironaka.comap_ker_subschemeι_comp _ _

private theorem isOpenImmersion_restrict_comp {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (hker : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have hciα : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have hk1 := Hironaka.ker_comap_ι_eq_ker_morphismRestrict ι₁ (π ⁻¹ᵁ V)
  have hk0 := Hironaka.ker_comap_ι_eq_ker_morphismRestrict ι₀ V
  have hcomp := Hironaka.comap_ker_comp_of_isOpenImmersion (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have hkereq : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine comap_injective_of_isIso (π ∣_ V) _ _ ?_
    rw [hcomp, ← hk1, hker, hk0]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq hkereq.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have hIso : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac hkereq
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem blowdown_comp_levelStruct (j : ℕ) :
    S.blowdown j ≫ S.levelStruct j = S.levelStruct (j + 1) := by
  have h := Hironaka.BlowupSeq.structMap_succ S.ambientSeq j
  rw [ExtractSetup.levelStruct_def, ExtractSetup.levelStruct_def, h,
    CategoryTheory.Category.assoc]

private theorem aliveDown_comp_levelStruct (i : ℕ) :
    S.resolutionDef10 i ≫ S.resolutionDef21 0 ≫ S.levelStruct 0 = S.resolutionDef21 i ≫ S.levelStruct i := by
  induction i with
  | zero => rw [ExtractSetup.aliveDown_zero, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [ExtractSetup.aliveDown_succ, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.aliveMap_comp j, CategoryTheory.Category.assoc,
        blowdown_comp_levelStruct S j]

private theorem frozenToBase_comp_structure (i : ℕ) :
    S.frozenToBase i ≫ pY = S.frozenι i ≫ S.resolutionDef21 i ≫ S.levelStruct i := by
  rw [ExtractSetup.frozenToBase_def, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, ExtractSetup.aliveToBase_comp,
    ← aliveDown_comp_levelStruct S i]

private theorem isIso_stalkMap_aliveDown
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (j : ℕ) :
    j ≤ S.len → ∀ a : ↥(S.resolutionDef17 j),
      S.toChartSetup.Clear j ((S.resolutionDef21 j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.resolutionDef10 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [ExtractSetup.aliveDown_zero]
      exact isIso_stalkMap_openImmersion
        (CategoryTheory.CategoryStruct.id (S.resolutionDef17 0)) a
  | succ j ih =>
      intro hj a ha
      have hjlt : j < S.len := Nat.lt_of_succ_le hj
      have hNoe : AlgebraicGeometry.IsNoetherian (S.level (j + 1)) := hN (j + 1) hj
      have hNs : TopologicalSpace.NoetherianSpace ↥(S.level (j + 1)) := inferInstance
      obtain ⟨hnc, hcl⟩ := (S.toChartSetup.clear_succ j ((S.resolutionDef21 (j + 1)).base a)).mp ha
      have haO : a ∈ (S.resolutionDef21 (j + 1) ⁻¹ᵁ
          (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.blowdown j ∣_ ((S.ambientCenter j).support.compl)) :=
        S.toChartSetup.isIso_blowdown_restrict_offCenterOpen j hjlt
      have hker : (AlgebraicGeometry.Scheme.Hom.ker (S.resolutionDef21 (j + 1))).comap
            (Scheme.Opens.ι (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.resolutionDef21 j)).comap
              (Scheme.Opens.ι ((S.ambientCenter j).support.compl))).comap
              (S.blowdown j ∣_ ((S.ambientCenter j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.aliveIdeal_succ j]
        exact strictTransform_comap_ι (S.blowdown j) (S.ambientCenter j) (S.resolutionDef11 j)
      have hoi : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.resolutionDef21 (j + 1) ⁻¹ᵁ
            (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl)) ≫ S.resolutionDef14 j) :=
        isOpenImmersion_restrict_comp (S.blowdown j) (S.resolutionDef21 j) (S.resolutionDef21 (j + 1))
          (S.resolutionDef14 j) ((S.ambientCenter j).support.compl) (S.aliveMap_comp j) hker
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.resolutionDef14 j) a) :=
        isIso_stalkMap_of_comp
          (Scheme.Opens.ι (S.resolutionDef21 (j + 1) ⁻¹ᵁ
            (S.blowdown j ⁻¹ᵁ (S.ambientCenter j).support.compl))) (S.resolutionDef14 j)
          ⟨a, haO⟩ (isIso_stalkMap_openImmersion _ _) (isIso_stalkMap_openImmersion _ _)
      have hb : (S.resolutionDef21 j).base ((S.resolutionDef14 j).base a)
          = (S.blowdown j).base ((S.resolutionDef21 (j + 1)).base a) := by
        have h := congrArg (fun f : S.resolutionDef17 (j + 1) ⟶ S.level j => f.base a)
          (S.aliveMap_comp j)
        simpa using h
      have hclj : S.toChartSetup.Clear j ((S.resolutionDef21 j).base ((S.resolutionDef14 j).base a)) := by
        rw [hb]
        exact hcl
      have hih := ih (Nat.le_of_succ_le hj) ((S.resolutionDef14 j).base a) hclj
      rw [ExtractSetup.aliveDown_succ, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact isIso_comp_commRingCat _ _ hih h2

private theorem formallySmooth_of_isIso {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem formallySmooth_of_comp_isIso {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (formallySmooth_of_isIso (CategoryTheory.inv ψ))

theorem notMem_singularLocus_frozenToBase_of_clear [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hopen : ∀ j < S.len, IsOpen (S.frozenLocus j))
    (hsmooth : S.FrozenSmooth)
    (i : ℕ) (hi : i < S.len) (q : ↥(S.frozenScheme i))
    (hq : S.toChartSetup.Clear i ((S.resolutionDef21 i).base ((S.frozenι i).base q))) :
    (S.frozenToBase i).base q ∉
      ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have hred : AlgebraicGeometry.IsReduced (S.resolutionDef17 i) :=
    S.isReduced_aliveScheme hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.level i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) :=
    S.aliveScheme_noetherianSpace i
  obtain ⟨e, he⟩ := S.exists_iso_frozenScheme_frozenOpen i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.frozenι i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.resolutionDef20 :=
    Hironaka.isOpenImmersion_aliveToBase S
  have hchain := isIso_stalkMap_aliveDown S hN i (le_of_lt hi) ((S.frozenι i).base q) hq
  have hsm : AlgebraicGeometry.Smooth (S.frozenToBase i ≫ pY) := by
    rw [frozenToBase_comp_structure S i]
    exact hsmooth i hi
  have hstq : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.frozenToBase i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.resolutionDef20
        ((S.resolutionDef10 i).base ((S.frozenι i).base q))) := isIso_stalkMap_openImmersion _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.frozenι i) q) :=
      isIso_stalkMap_openImmersion _ _
    rw [ExtractSetup.frozenToBase_def, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact isIso_comp_commRingCat _ _ (isIso_comp_commRingCat _ _ h1 hchain) h2
  have htop : (S.frozenToBase i ≫ pY).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr hsm
  have hmemq : q ∈ (S.frozenToBase i ≫ pY).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have hfs := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp hmemq
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfs
  have hfs2 : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap pY
      ((S.frozenToBase i).base q))).FormallySmooth :=
    formallySmooth_of_comp_isIso _ _ hfs
  have hin : (S.frozenToBase i).base q ∈ pY.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr hfs2
  exact hmem hin

theorem notMem_singularLocus_frozenToBase_of_notMem_boundary [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hopen : ∀ j < S.len, IsOpen (S.frozenLocus j))
    (hsmooth : S.FrozenSmooth)
    (i : ℕ) (hi : i < S.len) (q : ↥(S.frozenScheme i))
    (hq : ∀ E ∈ S.boundary i,
      (S.resolutionDef21 i).base ((S.frozenι i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i))) :
    (S.frozenToBase i).base q ∉
      ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hclear : S.toChartSetup.Clear i ((S.resolutionDef21 i).base ((S.frozenι i).base q)) :=
    clear_of_forall_notMem_boundary S hN i (le_of_lt hi)
      ((S.resolutionDef21 i).base ((S.frozenι i).base q)) hq
  exact notMem_singularLocus_frozenToBase_of_clear S hN hopen hsmooth i hi q hclear

end ExtractSetup

private theorem not_clear_of_mem_support_boundary_aux {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) :
    ∀ (i : ℕ), i ≤ S.princSeq.length →
      ∀ E : (S.princSeq.obj i).IdealSheafData, E ∈ S.princSeq.boundary i →
        ∀ x : ↥(S.princSeq.obj i), x ∈ (E.support : Set ↥(S.princSeq.obj i)) →
          ¬ S.toChartSetup.Clear i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.princSeq.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hcl
      have hilt : i < S.princSeq.length := hi
      rw [S.princSeq.boundary_succ_eq i hilt, List.mem_append] at hE
      have hcl' := (S.toChartSetup.clear_succ i x).mp hcl
      rcases hE with hE | hE
      · obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.princSeq.blowupMap i)).support :
            Set ↥(S.princSeq.obj (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (Hironaka.totalTransform_le_strictTransform (S.princSeq.blowupMap i)
              (S.princSeq.center i) E') hx
        have hmem2 : (S.princSeq.blowupMap i).base x ∈
            (E'.support : Set ↥(S.princSeq.obj i)) :=
          Isolation.mem_support_of_mem_support_comap (S.princSeq.blowupMap i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hE' _ hmem2 hcl'.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.princSeq.exceptional_eq i] at hx
        have hmem2 : (S.princSeq.blowupMap i).base x ∈
            ((S.princSeq.center i).support : Set ↥(S.princSeq.obj i)) :=
          Isolation.mem_support_of_mem_support_comap (S.princSeq.blowupMap i)
            (S.princSeq.center i) x hx
        exact hcl'.1 hmem2

theorem not_clear_of_mem_support_boundary (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY]
    (i : ℕ) (hi : i ≤ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len)
    (E : ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i).IdealSheafData)
    (hE : E ∈ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).boundary i)
    (x : ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) :
      Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i))) :
    ¬ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).toChartSetup.Clear i x :=
  not_clear_of_mem_support_boundary_aux (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY) i hi E hE
    x hx

theorem boundary_preimage_subset_singularLocus_preimage (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (hopen : ∀ j < (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len,
      IsOpen ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenLocus j))
    (hcent : (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).ResolutionDef4)
    (i : ℕ) (hi : i < (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len) :
    ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i ≫
          (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base ⁻¹'
        (⋃ E ∈ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).boundary i,
          ((E.support : TopologicalSpace.Closeds
              ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) :
            Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i))) ⊆
      ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenToBase i).base ⁻¹'
        ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i ≫
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base q ∈
      ⋃ E ∈ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).boundary i,
        ((E.support : TopologicalSpace.Closeds
            ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) :
          Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i ≫
        (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base q
      = ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base
          (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base q) :=
    base_comp_apply _ _ q
  rw [hbase] at hmem
  have hnc := not_clear_of_mem_support_boundary A hemb hsnc hsm k Y pY i (le_of_lt hi) E hE
    (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base
      (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base q)) hmem
  have hsing := (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).mem_singularLocus_of_not_clear
    (isNoetherian_level_ofAffine A hemb hsnc hsm k Y pY) hopen hcent i (le_of_lt hi)
    (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base q) hnc
  show ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenToBase i).base q ∈
    ((singularLocus pY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [ExtractSetup.frozenToBase_def, base_comp_apply]
  exact hsing

theorem frozenSingEqBoundary_ofAffine (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.QuasiCompact pY]
    (hopen : ∀ j < (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len,
      IsOpen ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenLocus j))
    (hsmooth : (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenSmooth)
    (hcent : (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).ResolutionDef4) :
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenSingEqBoundary := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (boundary_preimage_subset_singularLocus_preimage A hemb hsnc hsm k Y pY hopen hcent i hi)
  intro q hq
  by_contra hcon
  have hboundary : ∀ E ∈ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).boundary i,
      ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i).base
          (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) :
          Set ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := base_comp_apply
      ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).frozenι i)
      ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (ExtractSetup.ofAffine A hemb hsnc hsm k Y
      pY).notMem_singularLocus_frozenToBase_of_notMem_boundary
    (isNoetherian_level_ofAffine A hemb hsnc hsm k Y pY) hopen hsmooth i hi q hboundary hq

theorem affineFrozenSingEqBoundary (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u})
    (hiso : ExtractionIsolates A hemb hsnc hsm)
    (hsmooth : AffineFrozenSmooth A hemb hsnc hsm)
    (hwork : ExtractionWorks A hemb hsnc hsm)
    (hcent : AffineCentersOverSing A hemb hsnc hsm hwork) :
    AffineFrozenSingEqBoundary A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  refine frozenSingEqBoundary_ofAffine A hemb hsnc hsm k Y pY (hiso k Y pY)
    (hsmooth k Y pY) ?_
  exact ExtractSetup.resolution_lemma6
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY) (hwork k Y pY) (hcent k Y pY)

end Hironaka

end
