import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.ComponentsVanishingFlat
import Gln.AlgebraicGeometry.Resolution.Descent.FlatComponentsPreimage
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

private theorem exists_pullback_subschemeι_comap {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have hker : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, hufac⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hker.ge, IsClosedImmersion.lift_fac _ _ hker.ge⟩
  obtain ⟨v, hvfac⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ hker.le, IsClosedImmersion.lift_fac _ _ hker.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, hvfac, hufac, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, hufac, hvfac, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hufac]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) hufac rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']

namespace ChartSetup

theorem noetherianSpace_aliveScheme_of_le (S : ChartSetup k Y pY) (i : ℕ) (hi : i ≤ S.len) :
    TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) := by
  have : AlgebraicGeometry.IsNoetherian (S.level i) := S.isNoetherian_level i hi
  exact S.noetherianSpace_aliveScheme i inferInstance

theorem isReduced_aliveScheme_of_le (S : ChartSetup k Y pY) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.len) : AlgebraicGeometry.IsReduced (S.resolutionDef17 i) :=
  S.isReduced_aliveScheme (fun j hj => S.isNoetherian_level j hj) i hi

end ChartSetup

namespace ChartBaseChange

variable {S : ChartSetup k Y pY} {S' : ChartSetup k' Y' pY'}

theorem mem_support_ambientCenter_iff (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len)
    (y : ↥(S'.resolutionDef17 j)) :
    (S'.resolutionDef21 j) y ∈ (↑(S'.ambientCenter j).support : Set ↥(S'.level j)) ↔
      (S.resolutionDef21 (F.reindex j)) ((F.descentDef3 j hj.le) y) ∈
        (↑(S.ambientCenter (F.reindex j)).support : Set ↥(S.level (F.reindex j))) := by
  have hcomp : (S.resolutionDef21 (F.reindex j)) ((F.descentDef3 j hj.le) y)
      = (F.levelMap j hj.le) ((S'.resolutionDef21 j) y) :=
    congrArg (fun f : S'.resolutionDef17 j ⟶ S.level (F.reindex j) => f y)
      (F.aliveCompare_comp j hj.le)
  rw [F.center_eq j hj, Hironaka.support_comap, Set.mem_preimage, hcomp]

theorem frozenLocus_eq_preimage (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    S'.frozenLocus j =
      (fun x : ↥(S'.resolutionDef17 j) => (F.descentDef3 j hj.le) x) ⁻¹'
        S.frozenLocus (F.reindex j) := by
  have := F.flat_aliveCompare j hj.le
  have himg := F.mem_support_ambientCenter_iff j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.resolutionDef17 (F.reindex j)) => (S.resolutionDef21 (F.reindex j)) z) ⁻¹'
        (↑(S.ambientCenter (F.reindex j)).support : Set ↥(S.level (F.reindex j)))) := by
    rw [← Hironaka.support_comap]
    exact ((S.ambientCenter (F.reindex j)).comap (S.resolutionDef21 (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.frozenLocus_eq j, S.frozenLocus_eq (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', hxC'⟩
    rw [S'.mem_frozenComponents] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.resolutionDef17 j) => (F.descentDef3 j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.mem_frozenComponents]
      refine ⟨Hironaka.closure_image_mem_irreducibleComponents_of_flat _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (himg y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, hxC', rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.mem_frozenComponents] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', hC'irr, hxC', hcl⟩ :=
      (Hironaka.apply_mem_irreducibleComponent_iff_of_flat (F.descentDef3 j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, hxC'⟩
    rw [S'.mem_frozenComponents]
    refine ⟨hC'irr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (himg y).2 ?_
    have hgy : (F.descentDef3 j hj.le) y ∈ C := by
      rw [← hcl]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem coe_frozenClosed_eq_preimage (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    (↑(S'.frozenClosed j) : Set ↥(S'.resolutionDef17 j)) =
      (fun x : ↥(S'.resolutionDef17 j) => (F.descentDef3 j hj.le) x) ⁻¹'
        (↑(S.frozenClosed (F.reindex j)) : Set ↥(S.resolutionDef17 (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.resolutionDef17 j) :=
    S'.noetherianSpace_aliveScheme_of_le j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 (F.reindex j)) :=
    S.noetherianSpace_aliveScheme_of_le (F.reindex j) (F.reindex_le hj.le)
  rw [S'.frozenClosed_coe j, S.frozenClosed_coe (F.reindex j), F.frozenLocus_eq_preimage j hj]

theorem frozenIdeal_eq_comap (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    S'.frozenIdeal j = (S.frozenIdeal (F.reindex j)).comap (F.descentDef3 j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.resolutionDef17 j) :=
    S'.noetherianSpace_aliveScheme_of_le j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 (F.reindex j)) :=
    S.noetherianSpace_aliveScheme_of_le (F.reindex j) (F.reindex_le hj.le)
  have := S'.isReduced_aliveScheme_of_le j hj.le
  have := S.isReduced_aliveScheme_of_le (F.reindex j) (F.reindex_le hj.le)
  have := F.flat_aliveCompare j hj.le
  have hS : S.frozenComponents (F.reindex j) ⊆
      irreducibleComponents ↥(S.resolutionDef17 (F.reindex j)) :=
    fun C hC => ((S.mem_frozenComponents (F.reindex j) C).1 hC).1
  have hZ : (↑(S.frozenClosed (F.reindex j)) : Set ↥(S.resolutionDef17 (F.reindex j)))
      = ⋃₀ S.frozenComponents (F.reindex j) := by
    rw [S.frozenClosed_coe (F.reindex j)]
    exact S.frozenLocus_eq (F.reindex j)
  have hZ' : (↑(S'.frozenClosed j) : Set ↥(S'.resolutionDef17 j))
      = ⇑(F.descentDef3 j hj.le).base ⁻¹' (⋃₀ S.frozenComponents (F.reindex j)) := by
    have h := F.coe_frozenClosed_eq_preimage j hj
    rw [S.frozenClosed_coe (F.reindex j), S.frozenLocus_eq (F.reindex j)] at h
    exact h
  rw [S'.frozenIdeal_eq j, S.frozenIdeal_eq (F.reindex j)]
  exact (comap_vanishingIdeal_sUnion (F.descentDef3 j hj.le)
    (S := S.frozenComponents (F.reindex j)) (Z := S.frozenClosed (F.reindex j))
    (Z' := S'.frozenClosed j) hS hZ hZ').symm

theorem exists_frozenCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    ∃ g : S'.frozenScheme j ⟶ S.frozenScheme (F.reindex j),
      g ≫ S.frozenι (F.reindex j) = S'.frozenι j ≫ F.descentDef3 j hj.le ∧
        IsPullback g (S'.frozenι j) (S.frozenι (F.reindex j)) (F.descentDef3 j hj.le) := by
  have key : ∀ J : (S'.resolutionDef17 j).IdealSheafData,
      J = (S.frozenIdeal (F.reindex j)).comap (F.descentDef3 j hj.le) →
      ∃ g : J.subscheme ⟶ (S.frozenIdeal (F.reindex j)).subscheme,
        g ≫ (S.frozenIdeal (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.descentDef3 j hj.le ∧
          IsPullback g J.subschemeι (S.frozenIdeal (F.reindex j)).subschemeι
            (F.descentDef3 j hj.le) := by
    rintro J rfl
    exact exists_pullback_subschemeι_comap _ _
  exact key (S'.frozenIdeal j) (F.frozenIdeal_eq_comap j hj)

def frozenCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    S'.frozenScheme j ⟶ S.frozenScheme (F.reindex j) :=
  (F.exists_frozenCompare j hj).choose

theorem frozenCompare_comp (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    F.frozenCompare j hj ≫ S.frozenι (F.reindex j) =
      S'.frozenι j ≫ F.descentDef3 j hj.le :=
  (F.exists_frozenCompare j hj).choose_spec.1

theorem frozenCompare_comp_assoc (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) {Z : Scheme.{u}}
    (h : S.resolutionDef17 (F.reindex j) ⟶ Z) :
    F.frozenCompare j hj ≫ S.frozenι (F.reindex j) ≫ h =
      S'.frozenι j ≫ F.descentDef3 j hj.le ≫ h := by
  rw [← Category.assoc, F.frozenCompare_comp j hj, Category.assoc]

theorem isPullback_frozenCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    IsPullback (F.frozenCompare j hj) (S'.frozenι j) (S.frozenι (F.reindex j))
      (F.descentDef3 j hj.le) :=
  (F.exists_frozenCompare j hj).choose_spec.2

theorem frozenCompl_eq_preimage (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    S'.frozenCompl j = (F.descentDef3 j hj.le) ⁻¹ᵁ (S.frozenCompl (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.frozenCompl j) : Set ↥(S'.resolutionDef17 j))
      = (↑(S'.frozenClosed j) : Set ↥(S'.resolutionDef17 j))ᶜ := S'.frozenCompl_coe j
  have h2 : (↑((F.descentDef3 j hj.le) ⁻¹ᵁ (S.frozenCompl (F.reindex j)))
        : Set ↥(S'.resolutionDef17 j))
      = (fun x : ↥(S'.resolutionDef17 j) => (F.descentDef3 j hj.le) x) ⁻¹'
        (↑(S.frozenCompl (F.reindex j)) : Set ↥(S.resolutionDef17 (F.reindex j))) := rfl
  rw [h1, h2, S.frozenCompl_coe (F.reindex j), Set.preimage_compl,
    F.coe_frozenClosed_eq_preimage j hj]

theorem isEmpty_of_frozen_skipped (F : ChartBaseChange S S') (s : ℕ) (hs : s < S.len)
    (hskip : ∀ j, j < S'.len → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.frozenScheme s) (p : P ⟶ S'.ambient)
    (hcomm : q ≫ S.frozenι s ≫ S.resolutionDef21 s ≫ S.ambientSeq.structMap s = p ≫ F.ambientMap) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 s) :=
    S.noetherianSpace_aliveScheme_of_le s hs.le
  constructor
  intro x
  have hcsq : (q ≫ S.frozenι s ≫ S.resolutionDef21 s) ≫ S.ambientSeq.structMap s = p ≫ F.ambientMap := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.ambientSeq.structMap s) F.ambientMap
  have hcomap := F.comap_center_skipped s hs hskip
    (pullback (S.ambientSeq.structMap s) F.ambientMap)
    (pullback.fst (S.ambientSeq.structMap s) F.ambientMap)
    (pullback.snd (S.ambientSeq.structMap s) F.ambientMap) hpb
  have hwf : hpb.lift _ _ hcsq ≫ pullback.fst (S.ambientSeq.structMap s) F.ambientMap
      = q ≫ S.frozenι s ≫ S.resolutionDef21 s := hpb.lift_fst _ _ hcsq
  have hpt : (pullback.fst (S.ambientSeq.structMap s) F.ambientMap) ((hpb.lift _ _ hcsq) x)
      = (S.resolutionDef21 s) ((S.frozenι s) (q x)) :=
    congrArg (fun f : P ⟶ S.level s => f x) hwf
  have hfl : (S.frozenι s) (q x) ∈ S.frozenLocus s := by
    have h1 : (S.frozenι s) (q x) ∈ (↑(S.frozenIdeal s).support : Set ↥(S.resolutionDef17 s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.frozenIdeal_eq s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.frozenClosed s)).le h1
    rw [S.frozenClosed_coe s] at h2
    exact h2
  have hmem : (S.resolutionDef21 s) ((S.frozenι s) (q x)) ∈
      (↑(S.ambientCenter s).support : Set ↥(S.level s)) :=
    S.image_frozenLocus_subset_support s ⟨_, hfl, rfl⟩
  have hmem2 : (hpb.lift _ _ hcsq) x ∈ (↑((S.ambientCenter s).comap
      (pullback.fst (S.ambientSeq.structMap s) F.ambientMap)).support
        : Set ↥(pullback (S.ambientSeq.structMap s) F.ambientMap)) := by
    rw [Hironaka.support_comap, Set.mem_preimage, hpt]
    exact hmem
  rw [hcomap] at hmem2
  simp at hmem2

end ChartBaseChange

end Hironaka

end
