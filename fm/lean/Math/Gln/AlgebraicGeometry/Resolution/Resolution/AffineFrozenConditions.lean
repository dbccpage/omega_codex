import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.AffineRule
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IrreducibleComponentsToolbox
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Isolation.ChartInputs
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.AffineCase
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.ExtractBlowup

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem range_base_subschemeι {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem mem_support_vanishingIdeal {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem exists_iso_subscheme_of_support {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [range_base_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have hψbase : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [hψbase y]; exact hy)⟩
  have hru : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [hru]; exact isClosed_univ)
  have hker : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hru, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  exact ⟨asIso ψ, hψ⟩

theorem exists_iso_of_range_base_eq {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have hKeq : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := exists_iso_subscheme_of_support f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := exists_iso_subscheme_of_support g (Scheme.Hom.ker f).support hB
    (by rw [← hKeq, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem isNoetherian_level_ofAffine (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (pY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType pY] :
    ∀ i ≤ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).len,
      AlgebraicGeometry.IsNoetherian ((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level i) := by
  intro i hi
  have h := ChartSetup.isNoetherian_level
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).toChartSetup i hi
  rw [ExtractSetup.toChartSetup_level] at h
  exact h

private theorem support_subset_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (mem_coSupport_one_iff I x).mp
    (coSupport_subset_coSupport_of_le_ideal h 1 ((mem_coSupport_one_iff J x).mpr hx))

private theorem mem_support_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem mem_support_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [support_comap_eq] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [support_comap_eq]
      exact hx
    exact h

private theorem exists_mem_subset_of_isIrreducible {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro hcl hsub
      have hsub' : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have hacl : IsClosed (g a) := hcl a (List.mem_cons.mpr (Or.inl rfl))
      have hUcl : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => hcl t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ hacl hUcl hsub' with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, hts⟩ := ih (fun t ht => hcl t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), hts⟩

private theorem quasiCompact_strictTransformImmersion {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (strictTransformImmersion π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (strictTransformImmersion π Z J) := by
    rw [strictTransformImmersion_eq]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((strictTransformImmersion π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem mem_support_strictTransform {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (strictTransformImmersion π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (strictTransform π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [range_base_subschemeι]
    exact (mem_support_comap π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (mem_support_comap π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ strictTransformOpens π Z J := by
    rw [strictTransformOpens_eq]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(strictTransformOpens π Z J).ι.base := by
    have hrι : Set.range ⇑(strictTransformOpens π Z J).ι.base
        = ((strictTransformOpens π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (strictTransformOpens π Z J).range_ι
    rw [hrι]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(strictTransformImmersion π Z J).base y' = x := by
    rw [strictTransformImmersion_eq]
    show ⇑(J.comap π).subschemeι.base (⇑(strictTransformOpens π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((strictTransform π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [strictTransform_eq, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def princSeqIdeal {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (j : ℕ) :
    (S.level j).IdealSheafData :=
  S.princSeq.ideal j

private theorem princSeqIdeal_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (j : ℕ)
    (hj : j < S.len) :
    exceptionalIdeal (S.blowdown j) (S.ambientCenter j) * princSeqIdeal S (j + 1)
      = (princSeqIdeal S j).comap (S.blowdown j) :=
  S.princSeq.ideal_succ j hj

private theorem princSeqIdeal_vanishes {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (j : ℕ)
    (hj : j < S.len) : princSeqIdeal S j ≤ S.ambientCenter j :=
  (vanishesAlong_iff _ _).mp (S.princSeq.ideal_vanishes j hj)

private theorem boundary_succ_eq {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (j : ℕ)
    (hj : j < S.len) :
    S.boundary (j + 1)
      = List.map (strictTransform (S.blowdown j) (S.ambientCenter j)) (S.boundary j)
        ++ [exceptionalIdeal (S.blowdown j) (S.ambientCenter j)] :=
  S.princSeq.boundary_succ j hj

private theorem mem_range_aliveι_iff {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY) (j : ℕ)
    (x : ↥(S.level j)) :
    x ∈ Set.range ⇑(S.resolutionDef21 j).base ↔ x ∈ (S.resolutionDef11 j).support := by
  have h : Set.range ⇑(S.resolutionDef21 j).base
      = (((S.resolutionDef11 j).support : TopologicalSpace.Closeds ↥(S.level j))
          : Set ↥(S.level j)) := by
    rw [S.aliveι_def j]
    exact range_base_subschemeι _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.resolutionDef21 j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.resolutionDef11 j).support : TopologicalSpace.Closeds ↥(S.level j))
        : Set ↥(S.level j)) := hx
    rw [← h] at h2
    exact h2

private theorem support_princSeqIdeal_subset {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY)
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hbase : ∀ x : ↥(S.level 0), x ∈ (princSeqIdeal S 0).support →
      x ∈ Set.range ⇑(S.resolutionDef21 0).base) :
    ∀ j ≤ S.len, ∀ x : ↥(S.level j), x ∈ (princSeqIdeal S j).support →
      x ∈ Set.range ⇑(S.resolutionDef21 j).base ∨ ∃ E ∈ S.boundary j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have hjlt : j < S.len := hj
      have hNs : AlgebraicGeometry.IsNoetherian (S.level (j + 1)) := hN (j + 1) hj
      have hNSs : TopologicalSpace.NoetherianSpace ↥(S.level (j + 1)) := inferInstance
      have hxp : x ∈ (exceptionalIdeal (S.blowdown j) (S.ambientCenter j)
          * princSeqIdeal S (j + 1)).support :=
        (mem_support_mul (exceptionalIdeal (S.blowdown j) (S.ambientCenter j))
          (princSeqIdeal S (j + 1)) x).mpr (Or.inr hx)
      rw [princSeqIdeal_succ S j hjlt] at hxp
      have hx1 : ⇑(S.blowdown j).base x ∈ (princSeqIdeal S j).support :=
        (mem_support_comap (S.blowdown j) (princSeqIdeal S j) x).mp hxp
      by_cases hexc : x ∈ (exceptionalIdeal (S.blowdown j) (S.ambientCenter j)).support
      · have hmem1 : exceptionalIdeal (S.blowdown j) (S.ambientCenter j) ∈ S.boundary (j + 1) := by
          rw [boundary_succ_eq S j hjlt]
          simp
        exact Or.inr ⟨_, hmem1, hexc⟩
      · have hnc : ⇑(S.blowdown j).base x ∉ (S.ambientCenter j).support := by
          intro hc
          apply hexc
          have h6 : x ∈ ((S.ambientCenter j).comap (S.blowdown j)).support :=
            (mem_support_comap (S.blowdown j) (S.ambientCenter j) x).mpr hc
          rw [exceptionalIdeal_eq]
          exact h6
        rcases ih (le_of_lt hjlt) (⇑(S.blowdown j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.blowdown j).base x ∈ (S.resolutionDef11 j).support :=
            (mem_range_aliveι_iff S j _).mp hA
          have h2 := mem_support_strictTransform (S.blowdown j) (S.ambientCenter j)
            (S.resolutionDef11 j)
            (quasiCompact_strictTransformImmersion (S.blowdown j) (S.ambientCenter j)
              (S.resolutionDef11 j)) x h1 hnc
          refine (mem_range_aliveι_iff S (j + 1) x).mpr ?_
          rw [S.aliveIdeal_succ_eq j]
          exact h2
        · have hmem1 : strictTransform (S.blowdown j) (S.ambientCenter j) E
              ∈ S.boundary (j + 1) := by
            rw [boundary_succ_eq S j hjlt]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have hmem2 := mem_support_strictTransform (S.blowdown j) (S.ambientCenter j) E
            (quasiCompact_strictTransformImmersion (S.blowdown j) (S.ambientCenter j) E) x hxE hnc
          exact Or.inr ⟨_, hmem1, hmem2⟩

private theorem frozen_clopen_of_facts {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] (S : ExtractSetup k Y pY)
    (hN : ∀ j ≤ S.len, AlgebraicGeometry.IsNoetherian (S.level j))
    (hsupp : ∀ j ≤ S.len, ∀ x : ↥(S.level j), x ∈ (princSeqIdeal S j).support →
      x ∈ Set.range ⇑(S.resolutionDef21 j).base ∨ ∃ E ∈ S.boundary j, x ∈ E.support)
    (hmk : ∀ j ≤ S.len, ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 j), ∀ E ∈ S.boundary j,
      ¬ (⇑(S.resolutionDef21 j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.level j)) : Set ↥(S.level j)))) :
    S.FrozenClopenInCenter := by
  intro i hi
  have hNi : AlgebraicGeometry.IsNoetherian (S.level i) := hN i hi.le
  have hNSi : TopologicalSpace.NoetherianSpace ↥(S.level i) := inferInstance
  have hNA : TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i) :=
    S.noetherianSpace_aliveScheme i hNSi
  have hsmW : AlgebraicGeometry.Smooth
      ((S.ambientCenter i).subschemeι ≫ S.levelStruct i) := S.princSeq.smooth_centerOver i hi
  have hredW : AlgebraicGeometry.IsReduced (S.ambientCenter i).subscheme :=
    isReduced_of_smooth' ((S.ambientCenter i).subschemeι ≫ S.levelStruct i) hsmW
  have hNW : TopologicalSpace.NoetherianSpace ↥(S.ambientCenter i).subscheme := inferInstance
  have hrangeA : Set.range ⇑(S.resolutionDef21 i).base
      = (((S.resolutionDef11 i).support : TopologicalSpace.Closeds ↥(S.level i))
          : Set ↥(S.level i)) := by
    rw [S.aliveι_def i]
    exact range_base_subschemeι _
  have hrangeC : Set.range ⇑((S.ambientCenter i).subschemeι).base
      = (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.level i))
          : Set ↥(S.level i)) :=
    range_base_subschemeι _
  have hdom : ∀ x : ↥(S.ambientCenter i).subscheme,
      IsDomain (((S.ambientCenter i).subscheme).presheaf.stalk x) := fun x =>
    isDomain_stalk_of_smooth' ((S.ambientCenter i).subschemeι ≫ S.levelStruct i) hsmW x
  have hsubr : ⇑(S.resolutionDef21 i).base '' S.frozenLocus i
      ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
    rw [hrangeC]
    exact S.image_frozenLocus_subset_support i
  have hRcl : IsClosed (Set.range ⇑(S.resolutionDef21 i).base ∪
      ⋃ E ∈ S.boundary i,
        ((E.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i))) := by
    refine IsClosed.union ?_ ?_
    · rw [hrangeA]
      exact ((S.resolutionDef11 i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.frozenComponents i,
      ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.resolutionDef21 i).base '' C)
        ∈ irreducibleComponents ↥(S.ambientCenter i).subscheme := by
    intro C hC
    obtain ⟨hCcomp, hCsub⟩ := (S.mem_frozenComponents i C).mp hC
    have himg : IsIrreducible (⇑(S.resolutionDef21 i).base '' C) :=
      hCcomp.1.image _ ((S.resolutionDef21 i).continuous).continuousOn
    have hsubrC : ⇑(S.resolutionDef21 i).base '' C
        ⊆ Set.range ⇑((S.ambientCenter i).subschemeι).base := by
      rw [hrangeC]
      exact hCsub
    refine ⟨isIrreducible_preimage_of_isEmbedding
      ((S.ambientCenter i).subschemeι.isEmbedding) himg hsubrC, ?_⟩
    intro s hs hKs
    have hcimg : ⇑((S.ambientCenter i).subschemeι).base ''
        (⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.resolutionDef21 i).base '' C))
        = ⇑(S.resolutionDef21 i).base '' C := Set.image_preimage_eq_of_subset hsubrC
    have hFirr : IsIrreducible (closure (⇑((S.ambientCenter i).subschemeι).base '' s)) :=
      (hs.image _ (((S.ambientCenter i).subschemeι).continuous).continuousOn).closure
    have hCsubF : ⇑(S.resolutionDef21 i).base '' C
        ⊆ closure (⇑((S.ambientCenter i).subschemeι).base '' s) := by
      rw [← hcimg]
      exact (Set.image_mono hKs).trans subset_closure
    have hcsI : ⇑((S.ambientCenter i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.resolutionDef21 i).base ∪
          ⋃ E ∈ S.boundary i,
            ((E.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (S.ambientCenter i).support := by
        have h0 : ⇑((S.ambientCenter i).subschemeι).base w
            ∈ (((S.ambientCenter i).support : TopologicalSpace.Closeds ↥(S.level i))
                : Set ↥(S.level i)) := by
          rw [← hrangeC]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.ambientCenter i).subschemeι).base w ∈ (princSeqIdeal S i).support :=
        support_subset_of_le (princSeqIdeal_vanishes S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have hFsub : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.resolutionDef21 i).base ∪
          ⋃ E ∈ S.boundary i,
            ((E.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i)) :=
      (IsClosed.closure_subset_iff hRcl).mpr hcsI
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hFirr.2 _ _
        (by rw [hrangeA]; exact ((S.resolutionDef11 i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary i).finite_toSet (fun E _ => (E.support).2))
        hFsub with hcase | hcase
    · have hG := hCcomp.2
        (isIrreducible_preimage_of_isEmbedding ((S.resolutionDef21 i).isEmbedding) hFirr hcase)
        (fun z hz => hCsubF (Set.mem_image_of_mem _ hz))
      have hFC : closure (⇑((S.ambientCenter i).subschemeι).base '' s)
          ⊆ ⇑(S.resolutionDef21 i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset hcase]
        exact Set.image_mono hG
      intro z hz
      exact hFC (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := exists_mem_subset_of_isIrreducible hFirr
        (fun E : (S.level i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.level i)) : Set ↥(S.level i)))
        (S.boundary i) (fun E _ => (E.support).2) hcase
      exact ((hmk i hi.le C hCcomp E hE) (hCsubF.trans hFE)).elim
  have hfrozU : ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.resolutionDef21 i).base '' S.frozenLocus i)
      = ⋃₀ ((fun C : Set ↥(S.resolutionDef17 i) =>
          ⇑((S.ambientCenter i).subschemeι).base ⁻¹' (⇑(S.resolutionDef21 i).base '' C))
            '' S.frozenComponents i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.frozenLocus_eq i] at hw
      obtain ⟨C, hC, hwC⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, hwC, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, hwC, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.frozenLocus_eq i]
      exact ⟨C, hC, hwC⟩
  have hopenU : IsOpen (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.resolutionDef21 i).base '' S.frozenLocus i)) := by
    rw [hfrozU]
    refine isOpen_sUnion_of_irreducibleComponents _ ?_
    · intro Zs hZs W hW hWnot
      obtain ⟨C, hC, rfl⟩ := hZs
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have heqq := irreducibleComponents_eq_of_stalk_isDomain _ hdom (hcomp C hC) hW hz1 hz2
      refine hWnot ?_
      rw [← heqq]
      exact ⟨C, hC, rfl⟩
  have hembA : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base := by
    refine ⟨(S.resolutionDef21 i).isEmbedding, ?_⟩
    rw [hrangeA]
    exact ((S.resolutionDef11 i).support).2
  have hclosedU : IsClosed (⇑((S.ambientCenter i).subschemeι).base ⁻¹'
      (⇑(S.resolutionDef21 i).base '' S.frozenLocus i)) :=
    (hembA.isClosedMap _ (S.isClosed_frozenLocus i)).preimage
      ((S.ambientCenter i).subschemeι).continuous
  obtain ⟨U, hUcoe⟩ : ∃ U : ((S.ambientCenter i).subscheme).Opens,
      (U : Set ↥(S.ambientCenter i).subscheme)
        = ⇑((S.ambientCenter i).subschemeι).base ⁻¹'
          (⇑(S.resolutionDef21 i).base '' S.frozenLocus i) :=
    ⟨⟨_, hopenU⟩, rfl⟩
  have hUcl : IsClosed ((U : Set ↥(S.ambientCenter i).subscheme)) := by
    rw [hUcoe]
    exact hclosedU
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed U hUcl
  have : AlgebraicGeometry.IsReduced (S.frozenIdeal i).subscheme := by
    rw [S.frozenIdeal_eq i]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _ _
  have hrfroz : Set.range ⇑(S.frozenι i).base = S.frozenLocus i := by
    have h1 : Set.range ⇑(S.frozenι i).base
        = (((S.frozenIdeal i).support : TopologicalSpace.Closeds ↥(S.resolutionDef17 i))
            : Set ↥(S.resolutionDef17 i)) := range_base_subschemeι _
    rw [h1, S.frozenIdeal_eq i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.frozenClosed_coe i]
  have hrf : Set.range ⇑(S.frozenι i ≫ S.resolutionDef21 i).base
      = ⇑(S.resolutionDef21 i).base '' S.frozenLocus i := by
    rw [Scheme.Hom.range_comp_base, hrfroz]
  have hrU : Set.range ⇑U.ι.base = (U : Set ↥(S.ambientCenter i).subscheme) := U.range_ι
  have hrg : Set.range ⇑(U.ι ≫ (S.ambientCenter i).subschemeι).base
      = ⇑(S.resolutionDef21 i).base '' S.frozenLocus i := by
    rw [Scheme.Hom.range_comp_base, hrU, hUcoe]
    exact Set.image_preimage_eq_of_subset hsubr
  obtain ⟨e, he⟩ := exists_iso_of_range_base_eq (S.frozenι i ≫ S.resolutionDef21 i)
    (U.ι ≫ (S.ambientCenter i).subschemeι) (hrf.trans hrg.symm)
  exact ⟨U, hUcl, e, he⟩

private theorem frozenClopenInCenter_ofAffine (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] :
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).FrozenClopenInCenter := by
  have hN := isNoetherian_level_ofAffine A hemb hsnc hsm k Y pY
  have hcl0 :
      IsClosed (Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 0).base) := by
    rw [(ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).aliveι_def 0, range_base_subschemeι]
    exact (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef11 0).support).2
  have heq : princSeqIdeal (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 0).base, hcl0⟩ :
          TopologicalSpace.Closeds ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level 0)) :=
    Isolation.chartPrincSeq_ideal_zero_eq_vanishingIdeal
      (affineSpaceChart hemb hsnc hsm k Y pY) A hcl0
  have hbase : ∀ x : ↥((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).level 0),
      x ∈ (princSeqIdeal (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY) 0).support →
        x ∈ Set.range ⇑((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).resolutionDef21 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_support_vanishingIdeal _ x hx
  refine frozen_clopen_of_facts _ hN (support_princSeqIdeal_subset _ hN hbase) ?_
  intro j hj C hC E hE
  exact Isolation.not_image_subset_boundary_support
    (affineSpaceChart hemb hsnc hsm k Y pY) A j hj C hC E hE

theorem affineFrozenSmooth (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    AffineFrozenSmooth A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi
  obtain ⟨T, hTcl, e, he⟩ := frozenClopenInCenter_ofAffine A hemb hsnc hsm k Y pY i hi
  have hsmC : AlgebraicGeometry.Smooth
      (((ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).ambientCenter i).subschemeι
        ≫ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).levelStruct i) :=
    (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).princSeq.smooth_centerOver i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed T hTcl
  have key := congrArg
    (fun m => m ≫ (ExtractSetup.ofAffine A hemb hsnc hsm k Y pY).levelStruct i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem affineFrozenClopenInCenter (A : PrincAlg.{u})
    (hemb : AffineEmbedsInAffineSpace.{u}) (hsnc : DescentDef1.{u})
    (hsm : AffineSpaceIsSmooth.{u}) :
    AffineFrozenClopenInCenter A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _
  exact frozenClopenInCenter_ofAffine A hemb hsnc hsm k Y pY

end Hironaka

end
