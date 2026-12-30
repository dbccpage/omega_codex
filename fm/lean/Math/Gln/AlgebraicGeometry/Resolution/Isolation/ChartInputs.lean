import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCOpenImmersion
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartIsolationStep
import Gln.AlgebraicGeometry.Resolution.Isolation.Step
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartAliveTopology
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

def Clear (S : ChartSetup k Y pY) : ∀ (i : ℕ), ↥(S.level i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) ∧
        Clear S i ((S.blowdown i).base x)

@[simp] theorem clear_zero (S : ChartSetup k Y pY) (x : ↥(S.level 0)) : S.Clear 0 x := trivial

@[simp] theorem clear_succ (S : ChartSetup k Y pY) (i : ℕ) (x : ↥(S.level (i + 1))) :
    S.Clear (i + 1) x ↔
      ((S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) ∧
        S.Clear i ((S.blowdown i).base x)) :=
  Iff.rfl

private theorem clear_aliveι_of_isGenericPoint_aux [AlgebraicGeometry.IsReduced Y]
    (S : ChartSetup k Y pY)
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) :
    ∀ (i : ℕ), i ≤ S.len → ∀ C : Set ↥(S.resolutionDef17 i),
      C ∈ irreducibleComponents ↥(S.resolutionDef17 i) →
      ∀ ξ : ↥(S.resolutionDef17 i), IsGenericPoint ξ C →
      S.Clear i ((S.resolutionDef21 i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.clear_zero _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.len := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', hη', hfr⟩ := S.exists_component_aliveMap hN i hi' C hC ξ hξ
    have key : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base ξ)
        = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base ξ) := by
      have h : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base ξ
          = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base ξ := by
        rw [S.aliveMap_comp i]
      simpa using h
    refine (S.clear_succ i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.notMem_ambientCenter_support_of_isGenericPoint i C' hC' hfr _ hη'
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ hη'

theorem clear_aliveι_of_isGenericPoint [AlgebraicGeometry.IsReduced Y] (S : ChartSetup k Y pY)
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i ≤ S.len)
    (C : Set ↥(S.resolutionDef17 i)) (hC : C ∈ irreducibleComponents ↥(S.resolutionDef17 i))
    (ξ : ↥(S.resolutionDef17 i)) (hξ : IsGenericPoint ξ C) :
    S.Clear i ((S.resolutionDef21 i).base ξ) :=
  clear_aliveι_of_isGenericPoint_aux S hN i hi C hC ξ hξ

theorem isOpenImmersion_ι_comp_blowdown (S : ChartSetup k Y pY) (i : ℕ) (hi : i < S.len)
    (U : (S.level (i + 1)).Opens)
    (hU : (U : Set ↥(S.level (i + 1))) ⊆
      ⇑(S.blowdown i).base ⁻¹' ((S.offCenterOpen i : (S.level i).Opens) : Set ↥(S.level i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.blowdown i) := by
  have : CategoryTheory.IsIso (S.blowdown i ∣_ S.offCenterOpen i) :=
    S.isIso_blowdown_restrict_offCenterOpen i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.blowdown i ∣_ S.offCenterOpen i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.offCenterOpen i) := by
    intro x hx
    exact hU hx
  have key : (S.level (i + 1)).homOfLE hle ≫
      ((S.blowdown i ∣_ S.offCenterOpen i) ≫ (S.offCenterOpen i).ι) = U.ι ≫ S.blowdown i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem mem_image_aliveι_of_mem_image_aliveι_succ (S : ChartSetup k Y pY) (i : ℕ)
    (C : Set ↥(S.resolutionDef17 (i + 1))) (η : ↥(S.resolutionDef17 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.resolutionDef17 i)) (hη' : IsGenericPoint ((S.resolutionDef14 i).base η) C')
    (x : ↥(S.level (i + 1))) (hx : x ∈ ⇑(S.resolutionDef21 (i + 1)).base '' C) :
    (S.blowdown i).base x ∈ ⇑(S.resolutionDef21 i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.resolutionDef14 i).base := (S.resolutionDef14 i).base.hom.continuous
  have hηC : closure ({η} : Set ↥(S.resolutionDef17 (i + 1))) = C := hη
  have hηC' : closure ({(S.resolutionDef14 i).base η} : Set ↥(S.resolutionDef17 i)) = C' := hη'
  have hclosed : IsClosed (⇑(S.resolutionDef14 i).base ⁻¹' C') := by
    rw [← hηC']
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.resolutionDef14 i).base ⁻¹' C' := by
    rw [← hηC]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← hηC']
    exact subset_closure rfl
  refine ⟨(S.resolutionDef14 i).base c, hsub hc, ?_⟩
  have key : ((S.resolutionDef14 i) ≫ (S.resolutionDef21 i)).base c
      = ((S.resolutionDef21 (i + 1)) ≫ (S.blowdown i)).base c := by
    rw [S.aliveMap_comp i]
  simpa using key

private theorem mem_closure_singleton_of_base_mem {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (hoe : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [comp_base_apply V.ι π (⟨x, hx⟩ : ↥V), comp_base_apply V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := hoe.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem mem_image_aliveι_succ_of_mem_image [AlgebraicGeometry.IsReduced Y]
    (S : ChartSetup k Y pY) (i : ℕ) (hi : i < S.len)
    (C : Set ↥(S.resolutionDef17 (i + 1))) (η : ↥(S.resolutionDef17 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.resolutionDef17 i)) (hη' : IsGenericPoint ((S.resolutionDef14 i).base η) C')
    (x : ↥(S.level (i + 1)))
    (hx : (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.level i)))
    (hmem : (S.blowdown i).base x ∈ ⇑(S.resolutionDef21 i).base '' C') :
    x ∈ ⇑(S.resolutionDef21 (i + 1)).base '' C := by
  have hgenA : IsGenericPoint ((S.resolutionDef21 (i + 1)).base η) (⇑(S.resolutionDef21 (i + 1)).base '' C) :=
    Hironaka.isGenericPoint_image_of_isClosedEmbedding (S.isolationField1 (i + 1)) hη
  have hgenB : IsGenericPoint ((S.resolutionDef21 i).base ((S.resolutionDef14 i).base η))
      (⇑(S.resolutionDef21 i).base '' C') :=
    Hironaka.isGenericPoint_image_of_isClosedEmbedding (S.isolationField1 i) hη'
  have hclA : closure ({(S.resolutionDef21 (i + 1)).base η} : Set ↥(S.level (i + 1)))
      = ⇑(S.resolutionDef21 (i + 1)).base '' C := hgenA
  have hclB : closure ({(S.resolutionDef21 i).base ((S.resolutionDef14 i).base η)} : Set ↥(S.level i))
      = ⇑(S.resolutionDef21 i).base '' C' := hgenB
  have key : (S.resolutionDef21 i).base ((S.resolutionDef14 i).base η)
      = (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base η) := by
    have h : (S.resolutionDef14 i ≫ S.resolutionDef21 i).base η
        = (S.resolutionDef21 (i + 1) ≫ S.blowdown i).base η := by
      rw [S.aliveMap_comp i]
    simpa using h
  have hclosure : (S.blowdown i).base x ∈
      closure ({(S.blowdown i).base ((S.resolutionDef21 (i + 1)).base η)} : Set ↥(S.level i)) := by
    rw [← key, hclB]
    exact hmem
  have hy₀ : (S.blowdown i).base ((S.resolutionDef21 (i + 1)).base η) ∉
      ((S.ambientCenter i).support : Set ↥(S.level i)) := by
    intro hmemc
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr hmemc)
      ((S.ambientCenter i).support).2 hclosure)
  obtain ⟨V, hVdef⟩ : ∃ V : (S.level (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.blowdown i).base).obj (S.offCenterOpen i) := ⟨_, rfl⟩
  have hVsub : (V : Set ↥(S.level (i + 1))) ⊆
      ⇑(S.blowdown i).base ⁻¹'
        ((S.offCenterOpen i : (S.level i).Opens) : Set ↥(S.level i)) := by
    rw [hVdef]
    intro y hy
    exact hy
  have hoi : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.blowdown i) :=
    S.isOpenImmersion_ι_comp_blowdown i hi V hVsub
  have hxV : x ∈ V := by
    rw [hVdef]
    exact hx
  have hyV : (S.resolutionDef21 (i + 1)).base η ∈ V := by
    rw [hVdef]
    exact hy₀
  have hmain := mem_closure_singleton_of_base_mem (S.blowdown i) V
    (V.ι ≫ S.blowdown i).isOpenEmbedding hxV hyV hclosure
  rw [← hclA]
  exact hmain

theorem mem_image_aliveι_iff_of_notMem_ambientCenter [AlgebraicGeometry.IsReduced Y]
    (S : ChartSetup k Y pY)
    (_hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j)) (i : ℕ) (hi : i < S.len)
    (C : Set ↥(S.resolutionDef17 (i + 1))) (η : ↥(S.resolutionDef17 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.resolutionDef17 i)) (hη' : IsGenericPoint ((S.resolutionDef14 i).base η) C')
    (x : ↥(S.level (i + 1)))
    (hx : (S.blowdown i).base x ∉ ((S.ambientCenter i).support : Set ↥(S.level i))) :
    ((S.blowdown i).base x ∈ ⇑(S.resolutionDef21 i).base '' C') ↔ (x ∈ ⇑(S.resolutionDef21 (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact mem_image_aliveι_succ_of_mem_image S i hi C η hη C' hη' x hx hmem
  · intro hxC
    exact mem_image_aliveι_of_mem_image_aliveι_succ S i C η hη C' hη' x hxC

end ChartSetup

namespace Isolation

theorem mem_support_of_mem_support_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [Hironaka.support_comap_eq] at hx
  exact hx

def reducedVanishing : VanishingAssignment.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem preimage_congr_of_inter_eq {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem vanishingIdeal_ideal_congr {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (preimage_congr_of_inter_eq h (fun a => (V.2.fromSpec).base a) hg)

theorem agreeNear_vanishingIdeal_of_inter_eq {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    AgreeNear (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (agreeNear_iff _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine vanishingIdeal_ideal_congr Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem comap_top_mul_aux {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have hPtop : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [hPtop, ← Ideal.one_eq_top, one_mul]

theorem comap_eq_comap_comp_of_mul_eq {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine comap_top_mul_aux _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  [AlgebraicGeometry.QuasiCompact pY]

omit [AlgebraicGeometry.QuasiCompact pY] in
theorem isNoetherian_level_toChartSetup (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    ∀ i ≤ (D.toChartSetup A).len,
      AlgebraicGeometry.IsNoetherian ((D.toChartSetup A).level i) :=
  fun i hi => (D.toChartSetup A).isNoetherian_level i hi

private theorem not_clear_of_mem_boundary_support_aux (D : EmbeddingDatum k Y pY)
    (A : PrincAlg.{u}) :
    ∀ (i : ℕ), i ≤ (D.toChartSetup A).len →
      ∀ E : ((chartPrincSeq k Y pY D A).obj i).IdealSheafData,
        E ∈ (chartPrincSeq k Y pY D A).boundary i →
        ∀ x : ↥((D.toChartSetup A).level i),
          x ∈ (E.support : Set ↥((chartPrincSeq k Y pY D A).obj i)) →
          ¬ (D.toChartSetup A).Clear i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx hcl
      rw [(chartPrincSeq k Y pY D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hcl
      have hilt : i < (chartPrincSeq k Y pY D A).length := hi
      rw [(chartPrincSeq k Y pY D A).boundary_succ_eq i hilt, List.mem_append] at hE
      have hcl' := ((D.toChartSetup A).clear_succ i x).mp hcl
      rcases hE with hE | hE
      · obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((chartPrincSeq k Y pY D A).blowupMap i)).support :
            Set ↥((chartPrincSeq k Y pY D A).obj (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (Hironaka.totalTransform_le_strictTransform
              ((chartPrincSeq k Y pY D A).blowupMap i)
              ((chartPrincSeq k Y pY D A).center i) E') hx
        have hmem2 : ((chartPrincSeq k Y pY D A).blowupMap i).base x ∈
            (E'.support : Set ↥((chartPrincSeq k Y pY D A).obj i)) :=
          mem_support_of_mem_support_comap ((chartPrincSeq k Y pY D A).blowupMap i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hE' _ hmem2 hcl'.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(chartPrincSeq k Y pY D A).exceptional_eq i] at hx
        have hmem2 : ((chartPrincSeq k Y pY D A).blowupMap i).base x ∈
            (((chartPrincSeq k Y pY D A).center i).support :
              Set ↥((chartPrincSeq k Y pY D A).obj i)) :=
          mem_support_of_mem_support_comap ((chartPrincSeq k Y pY D A).blowupMap i)
            ((chartPrincSeq k Y pY D A).center i) x hx
        exact hcl'.1 hmem2

theorem not_clear_of_mem_boundary_support (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (i : ℕ) (hi : i ≤ (D.toChartSetup A).len)
    (E : ((chartPrincSeq k Y pY D A).obj i).IdealSheafData)
    (hE : E ∈ (chartPrincSeq k Y pY D A).boundary i)
    (x : ↥((D.toChartSetup A).level i))
    (hx : x ∈ (E.support : Set ↥((chartPrincSeq k Y pY D A).obj i))) :
    ¬ (D.toChartSetup A).Clear i x :=
  not_clear_of_mem_boundary_support_aux D A i hi E hE x hx

private theorem ker_congr {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem comap_ker_iso {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := ker_congr h2.symm
  rw [h3]
  exact Hironaka.comap_ker_comp_of_isOpenImmersion (j ≫ e.inv) e.hom

private theorem radical_ker_scheme {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have hrad : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) hrad
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem radical_of_eq_ker {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact radical_ker_scheme f

theorem chartPrincSeq_ideal_zero_eq_vanishingIdeal [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (hcl : IsClosed (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base)) :
    (chartPrincSeq k Y pY D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base, hcl⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).level 0)) := by
  have hB : (D.toChartSetup A).resolutionDef11 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (chartPrincSeq k Y pY D A).isoZero.inv) :=
    ChartSetup.aliveIdeal_zero (D.toChartSetup A)
  have hA : (chartPrincSeq k Y pY D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (chartPrincSeq k Y pY D A).isoZero.inv) := by
    rw [MarkedSeq.ideal_zero, Hironaka.BlowupSeq.structMap_zero]
    exact comap_ker_iso D.emb (chartPrincSeq k Y pY D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base, hcl⟩ :
      TopologicalSpace.Closeds ↥((D.toChartSetup A).level 0))
      = ((D.toChartSetup A).resolutionDef11 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.toChartSetup A).resolutionDef11 0))
  have hrad : ((D.toChartSetup A).resolutionDef11 0).radical = (D.toChartSetup A).resolutionDef11 0 :=
    radical_of_eq_ker ((D.toChartSetup A).resolutionDef11 0)
      (D.emb ≫ (chartPrincSeq k Y pY D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base, hcl⟩ :
        TopologicalSpace.Closeds ↥((D.toChartSetup A).level 0))
      = (D.toChartSetup A).resolutionDef11 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact hrad
  exact hA.trans (hB.symm.trans key.symm)

def IsolationClaim (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i),
  ∀ ξ : ↥((D.toChartSetup A).resolutionDef17 i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.toChartSetup A).resolutionDef21 i).base '' C),
    AgreeNear ((chartPrincSeq k Y pY D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.toChartSetup A).level i)))
        (((D.toChartSetup A).resolutionDef21 i).base ξ) ∧
      orderAt ((chartPrincSeq k Y pY D A).ideal i)
        (((D.toChartSetup A).resolutionDef21 i).base ξ) = 1

private theorem eq_of_isField_stalk {X : Scheme.{u}} (x : ↥X)
    (hfield : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := hfield.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem closure_mem_components {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem no_generization_transport {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← comp_base_apply e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← comp_base_apply e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem not_isField_stalk_aliveι_zero {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (ξ : ↥((D.toChartSetup A).resolutionDef17 0)) :
    ¬ IsField ↑(((D.toChartSetup A).level 0).presheaf.stalk
      (((D.toChartSetup A).resolutionDef21 0).base ξ)) := by
  intro hfield
  have hB : (D.toChartSetup A).resolutionDef11 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (chartPrincSeq k Y pY D A).isoZero.inv) :=
    ChartSetup.aliveIdeal_zero (D.toChartSetup A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (chartPrincSeq k Y pY D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (chartPrincSeq k Y pY D A).isoZero.inv) :=
    comap_ker_iso D.emb (chartPrincSeq k Y pY D A).isoZero
  have hxsupp : ((D.toChartSetup A).resolutionDef21 0).base ξ ∈
      ((((D.toChartSetup A).resolutionDef11 0).support) : Set ↥((D.toChartSetup A).level 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.toChartSetup A).resolutionDef11 0)]
    exact ⟨ξ, rfl⟩
  have hz : (chartPrincSeq k Y pY D A).isoZero.hom.base
        (((D.toChartSetup A).resolutionDef21 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.ambient) := by
    refine mem_support_of_mem_support_comap (chartPrincSeq k Y pY D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact hxsupp
  have hnogen : ∀ y, y ⤳ ((D.toChartSetup A).resolutionDef21 0).base ξ
      → y = ((D.toChartSetup A).resolutionDef21 0).base ξ :=
    fun y hy => eq_of_isField_stalk _ hfield y hy
  have hcomp := closure_mem_components
    ((chartPrincSeq k Y pY D A).isoZero.hom.base (((D.toChartSetup A).resolutionDef21 0).base ξ))
    (no_generization_transport (chartPrincSeq k Y pY D A).isoZero
      (((D.toChartSetup A).resolutionDef21 0).base ξ) hnogen)
  exact D.nonzeroOnComponents_ker _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem isolationClaim_zero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    IsolationClaim D A 0 := by
  classical
  intro C hC ξ hξ hCcl
  have : AlgebraicGeometry.IsLocallyNoetherian ((chartPrincSeq k Y pY D A).obj 0) :=
    ((D.toChartSetup A).isNoetherian_level 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.toChartSetup A).resolutionDef17 0) :=
    (D.toChartSetup A).isolationField2 (isNoetherian_level_toChartSetup D A) 0
      (Nat.zero_le _)
  have hemb := (D.toChartSetup A).isolationField1 0
  have hclr : IsClosed (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base) := hemb.isClosed_range
  have hid0 := chartPrincSeq_ideal_zero_eq_vanishingIdeal D A hclr
  set Bad : Set ↥((D.toChartSetup A).level 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) \ {C}),
      ⇑((D.toChartSetup A).resolutionDef21 0).base '' C'' with hBaddef
  have hfin : (irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have hBadcl : IsClosed Bad := by
    rw [hBaddef]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      hemb.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.toChartSetup A).resolutionDef21 0).base ξ ∈ Badᶜ := by
    intro hmem
    rw [hBaddef] at hmem
    obtain ⟨C'', hC''D, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, hzC'', hz⟩ := hxim
    have hzξ : z = ξ := hemb.injective hz
    subst hzξ
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hzC'')
        (isClosed_of_mem_irreducibleComponents C'' hC''D.1)
    exact hC''D.2 (subset_antisymm (hC.2 hC''D.1.1 hsub) hsub)
  have hinter : (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base) ∩ Badᶜ
      = (⇑((D.toChartSetup A).resolutionDef21 0).base '' C) ∩ Badᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [hBaddef]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.toChartSetup A).resolutionDef21 0).base ξ)
      (⇑((D.toChartSetup A).resolutionDef21 0).base '' C) :=
    Hironaka.isGenericPoint_image_of_isClosedEmbedding hemb hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.toChartSetup A).resolutionDef21 0).base))
      (⇑((D.toChartSetup A).resolutionDef21 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ hemb.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨hbirr, hbr⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.toChartSetup A).resolutionDef21 0).base ⁻¹' b) :=
        Hironaka.isIrreducible_preimage_of_isEmbedding hemb.isEmbedding hbirr hbr
      have hCsub : C ⊆ ⇑((D.toChartSetup A).resolutionDef21 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre hCsub
      obtain ⟨z, rfl⟩ := hbr hy
      exact ⟨z, hle hy, rfl⟩
  have hfield := not_isField_stalk_aliveι_zero D A ξ
  refine ⟨?_, ?_⟩
  · rw [hid0]
    exact agreeNear_vanishingIdeal_of_inter_eq _ _ ⟨Badᶜ, hBadcl.isOpen_compl⟩ _ hxU hinter
  · rw [hid0]
    exact Hironaka.orderAt_vanishingIdeal_eq_one_of_not_isField _ _ _ hmax hgen hfield

private theorem isolationClaim_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.toChartSetup A).len) (ih : IsolationClaim D A i) :
    IsolationClaim D A (i + 1) := by
  classical
  intro C hC η hηgen hCcl
  have hN := isNoetherian_level_toChartSetup D A
  have hi' : i < (D.toChartSetup A).len := Nat.lt_of_succ_le hi
  have hilt : i < (chartPrincSeq k Y pY D A).length := hi'
  obtain ⟨C', hC'm, hη', hfr⟩ :=
    (D.toChartSetup A).exists_component_aliveMap hN i hi' C hC η hηgen
  have hC'cl : IsClosed (⇑((D.toChartSetup A).resolutionDef21 i).base '' C') :=
    ((D.toChartSetup A).isolationField1 i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' hC'm)
  obtain ⟨hag, hord⟩ := ih C' hC'm _ hη' hC'cl
  obtain ⟨V, hxV, hVeq⟩ := (agreeNear_iff _ _ _).mp hag
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.toChartSetup A).level i).Opens, V' = V := ⟨V, rfl⟩
  have hkey : ((D.toChartSetup A).resolutionDef21 i).base (((D.toChartSetup A).resolutionDef14 i).base η)
      = ((D.toChartSetup A).blowdown i).base (((D.toChartSetup A).resolutionDef21 (i + 1)).base η) := by
    have h : ((D.toChartSetup A).resolutionDef14 i ≫ (D.toChartSetup A).resolutionDef21 i).base η
        = ((D.toChartSetup A).resolutionDef21 (i + 1) ≫ (D.toChartSetup A).blowdown i).base η := by
      rw [(D.toChartSetup A).aliveMap_comp i]
    simpa using h
  have hnot :=
    (D.toChartSetup A).notMem_ambientCenter_support_of_isGenericPoint i C' hC'm hfr _ hη'
  have hxV' : ((D.toChartSetup A).resolutionDef21 i).base (((D.toChartSetup A).resolutionDef14 i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have hV'eq : ((chartPrincSeq k Y pY D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
            TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap V'.ι := by
    rw [hV']; exact hVeq
  obtain ⟨U, hUdef⟩ : ∃ U : ((D.toChartSetup A).level (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.toChartSetup A).blowdown i).base).obj
        (V' ⊓ (D.toChartSetup A).offCenterOpen i) := ⟨_, rfl⟩
  have hUsub : (U : Set ↥((D.toChartSetup A).level (i + 1))) ⊆
      ⇑((D.toChartSetup A).blowdown i).base ⁻¹'
        (((D.toChartSetup A).offCenterOpen i : ((D.toChartSetup A).level i).Opens) :
          Set ↥((D.toChartSetup A).level i)) := by
    rw [hUdef]
    intro y hy
    exact hy.2
  have hmemU : ∀ y : ↥U, ((D.toChartSetup A).blowdown i).base (U.ι.base y) ∉
      (((D.toChartSetup A).ambientCenter i).support :
        Set ↥((D.toChartSetup A).level i)) := by
    intro y
    exact hUsub y.2
  have hxU : ((D.toChartSetup A).resolutionDef21 (i + 1)).base η ∈ U := by
    rw [hUdef]
    have h1 : ((D.toChartSetup A).blowdown i).base
        (((D.toChartSetup A).resolutionDef21 (i + 1)).base η) ∈ V' := by
      rw [← hkey]; exact hxV'
    have h2 : ((D.toChartSetup A).blowdown i).base
        (((D.toChartSetup A).resolutionDef21 (i + 1)).base η)
        ∈ (D.toChartSetup A).offCenterOpen i := by
      rw [← hkey]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toChartSetup A).blowdown i) :=
    ChartSetup.isOpenImmersion_ι_comp_blowdown (D.toChartSetup A) i hi' U hUsub
  have hexc : ((chartPrincSeq k Y pY D A).exceptional i).comap U.ι = ⊤ := by
    refine Hironaka.comap_ι_eq_top_of_disjoint _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(chartPrincSeq k Y pY D A).exceptional_eq i] at hmem
    exact absurd (mem_support_of_mem_support_comap
      ((chartPrincSeq k Y pY D A).blowupMap i) _ y hmem) (hUsub hy)
  have hJ : ((chartPrincSeq k Y pY D A).ideal (i + 1)).comap U.ι
      = ((chartPrincSeq k Y pY D A).ideal i).comap
          (U.ι ≫ (D.toChartSetup A).blowdown i) :=
    comap_eq_comap_comp_of_mul_eq _ U _ _ _
      ((chartPrincSeq k Y pY D A).ideal_succ i hilt) hexc
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.toChartSetup A).blowdown i).base).obj V' := by
    rw [hUdef]
    intro y hy
    exact hy.1
  have hcomapφ : ((chartPrincSeq k Y pY D A).ideal i).comap
        (U.ι ≫ (D.toChartSetup A).blowdown i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
            TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap
          (U.ι ≫ (D.toChartSetup A).blowdown i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_comp_eq_of_comap_ι_eq
      ((D.toChartSetup A).blowdown i) V' U hle _ _ hV'eq
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C', hC'cl⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).level i))).comap
        (U.ι ≫ (D.toChartSetup A).blowdown i)
      = Scheme.IdealSheafData.vanishingIdeal
          (Hironaka.closedPreimage U.ι
            (⟨⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C, hCcl⟩ :
              TopologicalSpace.Closeds ↥((D.toChartSetup A).level (i + 1)))) := by
    refine Hironaka.comap_vanishingIdeal_of_isOpenImmersion_of_coe_eq
      (U.ι ≫ (D.toChartSetup A).blowdown i) _ _ ?_
    ext y
    have hcb := comp_base_apply U.ι ((D.toChartSetup A).blowdown i) y
    have hiff := ChartSetup.mem_image_aliveι_iff_of_notMem_ambientCenter
      (D.toChartSetup A) hN i hi' C η hηgen C' hη' (U.ι.base y) (hmemU y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C := hy
      have hy2 : ((D.toChartSetup A).blowdown i).base (U.ι.base y)
          ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := hiff.mpr hy1
      have hy3 : (U.ι ≫ (D.toChartSetup A).blowdown i).base y
          ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := by
        rw [hcb]; exact hy2
      exact hy3
    · intro hy
      have hy1 : (U.ι ≫ (D.toChartSetup A).blowdown i).base y
          ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := hy
      have hy2 : ((D.toChartSetup A).blowdown i).base (U.ι.base y)
          ∈ ⇑((D.toChartSetup A).resolutionDef21 i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(agreeNear_iff _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact hJ.trans (hcomapφ.trans (hLHS.trans
      (Hironaka.comap_vanishingIdeal_of_isOpenImmersion U.ι
        (⟨⇑((D.toChartSetup A).resolutionDef21 (i + 1)).base '' C, hCcl⟩ :
          TopologicalSpace.Closeds ↥((D.toChartSetup A).level (i + 1)))).symm))
  · have e1 := Hironaka.orderAt_comap_of_isOpenImmersion U.ι
      ((chartPrincSeq k Y pY D A).ideal (i + 1))
      (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := Hironaka.orderAt_comap_of_isOpenImmersion
      (U.ι ≫ (D.toChartSetup A).blowdown i) ((chartPrincSeq k Y pY D A).ideal i)
      (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U)
    have hφp : (U.ι ≫ (D.toChartSetup A).blowdown i).base
        (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.toChartSetup A).resolutionDef21 i).base (((D.toChartSetup A).resolutionDef14 i).base η) := by
      rw [comp_base_apply U.ι ((D.toChartSetup A).blowdown i)
        (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U)]
      exact hkey.symm
    calc Hironaka.orderAt ((chartPrincSeq k Y pY D A).ideal (i + 1))
          (((D.toChartSetup A).resolutionDef21 (i + 1)).base η)
        = Hironaka.orderAt (((chartPrincSeq k Y pY D A).ideal (i + 1)).comap U.ι)
            (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = Hironaka.orderAt (((chartPrincSeq k Y pY D A).ideal i).comap
            (U.ι ≫ (D.toChartSetup A).blowdown i))
            (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U) := by rw [hJ]
      _ = Hironaka.orderAt ((chartPrincSeq k Y pY D A).ideal i)
            ((U.ι ≫ (D.toChartSetup A).blowdown i).base
              (⟨((D.toChartSetup A).resolutionDef21 (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = Hironaka.orderAt ((chartPrincSeq k Y pY D A).ideal i)
            (((D.toChartSetup A).resolutionDef21 i).base
              (((D.toChartSetup A).resolutionDef14 i).base η)) := by rw [hφp]
      _ = 1 := hord

private theorem isolationClaim_all {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    ∀ i : ℕ, i ≤ (D.toChartSetup A).len → IsolationClaim D A i := by
  intro i
  induction i with
  | zero => intro _; exact isolationClaim_zero D A
  | succ i ih => intro hi; exact isolationClaim_succ D A i hi (ih (Nat.le_of_succ_le hi))

theorem isolationClaim_of_le [AlgebraicGeometry.IsReduced Y] (D : EmbeddingDatum k Y pY)
    (A : PrincAlg.{u}) (i : ℕ) (hi : i ≤ (D.toChartSetup A).len) :
    IsolationClaim D A i :=
  isolationClaim_all D A i hi

theorem noetherianSpace_alive_reducedVanishing (A : PrincAlg.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
        TopologicalSpace.NoetherianSpace ↥((D.toChartSetup A).resolutionDef17 i) := by
  intro k _ _ Y _ _ pY _ _ D i hi
  exact (D.toChartSetup A).isolationField2 (isNoetherian_level_toChartSetup D A) i hi

theorem isClosedEmbedding_aliveι_reducedVanishing (A : PrincAlg.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
        Topology.IsClosedEmbedding ⇑((D.toChartSetup A).resolutionDef21 i).base := by
  intro k _ _ Y _ _ pY _ _ D i _
  exact (D.toChartSetup A).isolationField1 i

theorem generic_not_mem_member_reducedVanishing (A : PrincAlg.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
      ∀ C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i),
      ∀ ξ : ↥((D.toChartSetup A).resolutionDef17 i), IsGenericPoint ξ C →
      ∀ E ∈ (chartPrincSeq k Y pY D A).boundary i,
        ((D.toChartSetup A).resolutionDef21 i).base ξ ∉
          (E.support : Set ↥((chartPrincSeq k Y pY D A).obj i)) := by
  intro k _ _ Y _ _ pY _ _ D i hi C hC ξ hξ E hE hx
  exact not_clear_of_mem_boundary_support D A i hi E hE _ hx
    (ChartSetup.clear_aliveι_of_isGenericPoint (D.toChartSetup A)
      (isNoetherian_level_toChartSetup D A) i hi C hC ξ hξ)

theorem agreeNear_orderAt_eq_one_reducedVanishing (A : PrincAlg.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
      ∀ C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i),
      ∀ ξ : ↥((D.toChartSetup A).resolutionDef17 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toChartSetup A).resolutionDef21 i).base '' C),
        AgreeNear ((chartPrincSeq k Y pY D A).ideal i)
            (reducedVanishing ((D.toChartSetup A).level i)
              ⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C, hC⟩)
            (((D.toChartSetup A).resolutionDef21 i).base ξ) ∧
          orderAt ((chartPrincSeq k Y pY D A).ideal i)
            (((D.toChartSetup A).resolutionDef21 i).base ξ) = 1 := by
  intro k _ _ Y _ _ pY _ _ D i hi C hC ξ hξ hCcl
  exact isolationClaim_of_le D A i hi C hC ξ hξ hCcl

theorem chartIsolationInputs_reducedVanishing (A : PrincAlg.{u}) :
    ChartIsolationInputs reducedVanishing A :=
  { isolationField2 := noetherianSpace_alive_reducedVanishing A
    isolationField1 := isClosedEmbedding_aliveι_reducedVanishing A
    generic_not_mem_member := generic_not_mem_member_reducedVanishing A
    agreeNear_orderAt_eq_one := agreeNear_orderAt_eq_one_reducedVanishing A }

theorem not_image_subset_boundary_support [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) (i : ℕ) (hi : i ≤ (D.toChartSetup A).len)
    (C : Set ↥((D.toChartSetup A).resolutionDef17 i))
    (hC : C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i))
    (E : ((chartPrincSeq k Y pY D A).obj i).IdealSheafData)
    (hE : E ∈ (chartPrincSeq k Y pY D A).boundary i) :
    ¬ (⇑((D.toChartSetup A).resolutionDef21 i).base '' C ⊆
        (E.support : Set ↥((chartPrincSeq k Y pY D A).obj i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact generic_not_mem_member_reducedVanishing A k Y pY D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end Isolation

end Hironaka

end
