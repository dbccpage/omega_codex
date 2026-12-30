import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Isolation.Step
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace Isolation

abbrev chartPrincSeq (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    MarkedSeq D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.ambient D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.nonzeroOnComponents_ker [] D.sncEmpty

theorem toChartSetup_ambientSeq_eq (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (A : PrincAlg.{u}) :
    (D.toChartSetup A).ambientSeq = (chartPrincSeq k Y pY D A).toBlowupSeq :=
  D.toChartSetup_ambientSeq A

structure ChartIsolationInputs (V : VanishingAssignment.{u}) (A : PrincAlg.{u}) : Prop where
  isolationField2 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
        TopologicalSpace.NoetherianSpace ↥((D.toChartSetup A).resolutionDef17 i)
  isolationField1 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
        Topology.IsClosedEmbedding ⇑((D.toChartSetup A).resolutionDef21 i).base
  generic_not_mem_member : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
      ∀ C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i),
      ∀ ξ : ↥((D.toChartSetup A).resolutionDef17 i), IsGenericPoint ξ C →
      ∀ E ∈ (chartPrincSeq k Y pY D A).boundary i,
        ((D.toChartSetup A).resolutionDef21 i).base ξ ∉
          (E.support : Set ↥((chartPrincSeq k Y pY D A).obj i))
  agreeNear_orderAt_eq_one : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
      [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ),
      i ≤ (D.toChartSetup A).len →
      ∀ C ∈ irreducibleComponents ↥((D.toChartSetup A).resolutionDef17 i),
      ∀ ξ : ↥((D.toChartSetup A).resolutionDef17 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toChartSetup A).resolutionDef21 i).base '' C),
        AgreeNear ((chartPrincSeq k Y pY D A).ideal i)
            (V ((D.toChartSetup A).level i)
              ⟨⇑((D.toChartSetup A).resolutionDef21 i).base '' C, hC⟩)
            (((D.toChartSetup A).resolutionDef21 i).base ξ) ∧
          orderAt ((chartPrincSeq k Y pY D A).ideal i)
            (((D.toChartSetup A).resolutionDef21 i).base ξ) = 1

theorem disjoint_frozenComponent_of_princCert
    {V : VanishingAssignment.{u}} (hV : GeomInput V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : ChartSetup k Y pY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)]
    (I : (S.level i).IdealSheafData) (Mem : Set ↥(S.level i))
    (hcl : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i),
      ∀ ξ : ↥(S.resolutionDef17 i), IsGenericPoint ξ C → ((S.resolutionDef21 i).base ξ) ∉ Mem)
    (hagree : ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i),
      ∀ ξ : ↥(S.resolutionDef17 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.resolutionDef21 i).base '' C),
        AgreeNear I (V (S.level i) ⟨⇑(S.resolutionDef21 i).base '' C, hC⟩) ((S.resolutionDef21 i).base ξ) ∧
          orderAt I ((S.resolutionDef21 i).base ξ) = 1)
    (hcert : ∃ q : S.level i ⟶ Spec (CommRingCat.of k),
      PrincCert (S.level i) q I 1 Mem (S.ambientCenter i))
    {C₁ C₂ : Set ↥(S.resolutionDef17 i)}
    (h₁ : C₁ ∈ S.frozenComponents i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.resolutionDef17 i))
    (h₂' : C₂ ∉ S.frozenComponents i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := hcert
  have hiso := isolated_of_princCert (V := V) hV hq
  have hC₁comp := ((S.mem_frozenComponents i C₁).1 h₁).1
  have hC₁sub := ((S.mem_frozenComponents i C₁).1 h₁).2
  have hcl₁ : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ hC₁comp
  have hcl₂ : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, hξ₁⟩ := QuasiSober.sober hC₁comp.1 hcl₁
  obtain ⟨ξ₂, hξ₂⟩ := QuasiSober.sober h₂.1 hcl₂
  have him1 : IsClosed (⇑(S.resolutionDef21 i).base '' C₁) := hcl.isClosedMap _ hcl₁
  have him2 : IsClosed (⇑(S.resolutionDef21 i).base '' C₂) := hcl.isClosedMap _ hcl₂
  have hirr1 : IsIrreducible (⇑(S.resolutionDef21 i).base '' C₁) :=
    hC₁comp.1.image _ hcl.continuous.continuousOn
  have hirr2 : IsIrreducible (⇑(S.resolutionDef21 i).base '' C₂) :=
    h₂.1.image _ hcl.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.resolutionDef21 i).base ξ₁) (⇑(S.resolutionDef21 i).base '' C₁) :=
    isGenericPoint_image_of_isClosedEmbedding hcl hξ₁
  have hg2 : IsGenericPoint ((S.resolutionDef21 i).base ξ₂) (⇑(S.resolutionDef21 i).base '' C₂) :=
    isGenericPoint_image_of_isClosedEmbedding hcl hξ₂
  obtain ⟨hag1, hord1⟩ := hagree C₁ hC₁comp ξ₁ hξ₁ him1
  obtain ⟨hag2, hord2⟩ := hagree C₂ h₂ ξ₂ hξ₂ him2
  have hnotcenter :
      ((S.resolutionDef21 i).base ξ₂) ∉ ((S.ambientCenter i).support : Set ↥(S.level i)) := by
    intro hmem2
    apply h₂'
    rw [S.mem_frozenComponents i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.level i) (S.ambientCenter i))).mp hmem2⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.resolutionDef21 i).base '' C₁, ⇑(S.resolutionDef21 i).base '' C₂,
      (S.resolutionDef21 i).base ξ₁, (S.resolutionDef21 i).base ξ₂, (S.resolutionDef21 i).base x,
      him1, him2, hirr1, hirr2, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl hC₁sub hnotcenter (hmem C₁ hC₁comp ξ₁ hξ₁) (hmem C₂ h₂ ξ₂ hξ₂) hag1 hord1
    ((one_le_orderAt_iff_mem_support I ((S.resolutionDef21 i).base ξ₂)).1 (le_of_eq hord2.symm))

theorem isOpen_frozenLocus_of_princCert
    {V : VanishingAssignment.{u}} (hV : GeomInput V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : ChartSetup k Y pY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.resolutionDef17 i)]
    (I : (S.level i).IdealSheafData) (Mem : Set ↥(S.level i))
    (hcl : Topology.IsClosedEmbedding ⇑(S.resolutionDef21 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i),
      ∀ ξ : ↥(S.resolutionDef17 i), IsGenericPoint ξ C → ((S.resolutionDef21 i).base ξ) ∉ Mem)
    (hagree : ∀ C ∈ irreducibleComponents ↥(S.resolutionDef17 i),
      ∀ ξ : ↥(S.resolutionDef17 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.resolutionDef21 i).base '' C),
        AgreeNear I (V (S.level i) ⟨⇑(S.resolutionDef21 i).base '' C, hC⟩) ((S.resolutionDef21 i).base ξ) ∧
          orderAt I ((S.resolutionDef21 i).base ξ) = 1)
    (hcert : ∃ q : S.level i ⟶ Spec (CommRingCat.of k),
      PrincCert (S.level i) q I 1 Mem (S.ambientCenter i)) :
    IsOpen (S.frozenLocus i) := by
  rw [ChartSetup.frozenLocus_eq]
  exact isOpen_sUnion_of_irreducibleComponents _
    (fun C₁ hC₁ C₂ hC₂ hC₂' =>
      disjoint_frozenComponent_of_princCert hV S i I Mem hcl hmem hagree hcert hC₁ hC₂ hC₂')

theorem disjoint_frozenComponent_chart
    {V : VanishingAssignment.{u}} (hV : GeomInput V)
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    (hind : ChartIsolationInputs V (kollarPrincipalizationOf hres hrad))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) (i : ℕ)
    (hi : i < (D.toChartSetup (kollarPrincipalizationOf hres hrad)).len)
    {C₁ C₂ : Set ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 i)}
    (h₁ : C₁ ∈ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenComponents i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toChartSetup (kollarPrincipalizationOf hres hrad)).resolutionDef17 i))
    (h₂' : C₂ ∉ (D.toChartSetup (kollarPrincipalizationOf hres hrad)).frozenComponents i) :
    Disjoint C₁ C₂ := by
  have := hind.isolationField2 k Y pY D i (le_of_lt hi)
  have hspec := (AlgorithmRules.stageOut_maxOrderRed_spec (kollarRules hres) hB
      (schemeDim D.ambient)).cert
      (markedTripleOf k D.ambient D.ambientStruct (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (markedTripleOf_valid k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.nonzeroOnComponents_ker [] D.sncEmpty)
      (le_of_eq (markedTripleOf_dim k D.ambient D.ambientStruct
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine disjoint_frozenComponent_of_princCert hV
    (D.toChartSetup (kollarPrincipalizationOf hres hrad)) i
    ((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).ideal i)
    (⋃ E ∈ (chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).boundary i,
      (E.support : Set ↥((chartPrincSeq k Y pY D (kollarPrincipalizationOf hres hrad)).obj i)))
    (hind.isolationField1 k Y pY D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.generic_not_mem_member k Y pY D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.agreeNear_orderAt_eq_one k Y pY D i (le_of_lt hi)

theorem chartSetupIsolated_toChartSetup
    {V : VanishingAssignment.{u}} (hV : GeomInput V)
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    (hind : ChartIsolationInputs V (kollarPrincipalizationOf hres hrad))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (pY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact pY] (D : EmbeddingDatum k Y pY) :
    ChartSetup.FrozenLociOpen (D.toChartSetup (kollarPrincipalizationOf hres hrad)) := by
  intro i hi
  have := hind.isolationField2 k Y pY D i (le_of_lt hi)
  rw [ChartSetup.frozenLocus_eq]
  exact isOpen_sUnion_of_irreducibleComponents _
    (fun C₁ hC₁ C₂ hC₂ hC₂' =>
      disjoint_frozenComponent_chart hV hres hB hrad hind k Y pY D i hi hC₁ hC₂ hC₂')

theorem chartIsolation_kollarPrincipalizationOf
    {V : VanishingAssignment.{u}} (hV : GeomInput V)
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (hB : (kollarRules hres).Correct)
    (hrad : RadicalCenterProp.{u})
    (hind : ChartIsolationInputs V (kollarPrincipalizationOf hres hrad)) :
    ChartIsolation (kollarPrincipalizationOf hres hrad) := by
  intro k _ _ Y pY _ _ _ _ D
  exact chartSetupIsolated_toChartSetup hV hres hB hrad hind k Y pY D

end Isolation

end Hironaka

end
