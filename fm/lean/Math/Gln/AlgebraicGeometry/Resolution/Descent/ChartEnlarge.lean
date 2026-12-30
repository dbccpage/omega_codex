import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPushforward
import Gln.AlgebraicGeometry.Resolution.Descent.ChartPushforwardTotal
import Gln.AlgebraicGeometry.Resolution.Descent.EmbeddedAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace EmbeddingDatum

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem enlarge_comp_eq (G : EmbeddingDatum k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.ambient ⟶ A')
    (hτ : τ ≫ q = G.ambientStruct) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def enlarge (G : EmbeddingDatum k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    EmbeddingDatum k Y p :=
  embeddingDatumOf A' q (G.emb ≫ τ) hker (enlarge_comp_eq G q τ hτ) hsnc

@[simp]
theorem enlarge_ambient (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    (G.enlarge A' q τ hτ hker hsnc).ambient = A' := rfl

@[simp]
theorem enlarge_ambientStruct (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    (G.enlarge A' q τ hτ hker hsnc).ambientStruct = q := rfl

@[simp]
theorem enlarge_emb (G : EmbeddingDatum k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    (G.enlarge A' q τ hτ hker hsnc).emb = G.emb ≫ τ := rfl

private theorem imageIdeal_ker_comp {Yc A A' : Scheme.{u}} (e : Yc ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    imageIdeal σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem isPushforwardSeq_ambientSeq_enlarge [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasConstantCodim q τ c) :
    IsPushforwardSeq τ (G.toChartSetup Alg).ambientSeq
      ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).ambientSeq := by
  have himg : imageIdeal τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    imageIdeal_ker_comp G.emb τ
  have hJ : NonzeroOnComponents (imageIdeal τ (Scheme.Hom.ker G.emb)) := by
    rw [himg]; exact hker
  have key : ∀ (J : A'.IdealSheafData) (hJ' : NonzeroOnComponents J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      IsPushforwardSeq τ (G.toChartSetup Alg).ambientSeq
        (Alg k A' q J hJ' ([] : List A'.IdealSheafData) hsnc).toBlowupSeq →
      IsPushforwardSeq τ (G.toChartSetup Alg).ambientSeq
        ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).ambientSeq := by
    rintro J hJ' rfl h
    exact h
  exact key _ hJ himg
    (hAlg.pushforward k G.ambient A' G.ambientStruct q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.nonzeroOnComponents_ker hJ G.sncEmpty hsnc)

theorem equiv_embeddedRuleOfPrinc_enlarge [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (hw : ChartExtractionWorks Alg)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasConstantCodim q τ c) :
    (embeddedRuleOfPrinc Alg hw k Y p G).Equiv
      (embeddedRuleOfPrinc Alg hw k Y p (G.enlarge A' q τ hτ hker hsnc)) := by
  have P : ChartPushforward (G.toChartSetup Alg)
      ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg) :=
    @ChartPushforward.ofIsPushforwardSeq k _ _ Y _ p _ (G.toChartSetup Alg)
      ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (isPushforwardSeq_ambientSeq_enlarge G Alg hAlg A' q τ hτ hker hsnc c hc hcodim)
  exact P.prunedSeq_equiv (hw k Y p G) (hw k Y p (G.enlarge A' q τ hτ hker hsnc))

private theorem emb_comp_enlarge_eq [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    (G.toChartSetup Alg).emb ≫
        (show (G.toChartSetup Alg).ambient ⟶
            ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).ambient from τ) =
      ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).emb := rfl

private theorem isClosedImmersion_enlarge_ambientMap [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.toChartSetup Alg).ambient ⟶
          ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).ambient from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def chartPushforwardEnlarge [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasConstantCodim q τ c) :
    ChartPushforward (G.toChartSetup Alg)
      ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg) :=
  @ChartPushforward.ofIsPushforwardSeq k _ _ Y _ p _ (G.toChartSetup Alg)
    ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg) τ
    (isClosedImmersion_enlarge_ambientMap G Alg A' q τ hτ hker hsnc)
    (emb_comp_enlarge_eq G Alg A' q τ hτ hker hsnc)
    (isPushforwardSeq_ambientSeq_enlarge G Alg hAlg A' q τ hτ hker hsnc c hc hcodim)

theorem chartPushforwardEnlarge_ambientMap [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : EmbeddingDatum k Y p) (Alg : PrincAlg.{u}) (hAlg : IsPrincAlg Alg)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambientStruct)
    (hker : NonzeroOnComponents (G.emb ≫ τ).ker)
    (hsnc : CoordinatesDef2 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : HasConstantCodim q τ c) :
    (G.chartPushforwardEnlarge Alg hAlg A' q τ hτ hker hsnc c hc hcodim).ambientMap =
      (show (G.toChartSetup Alg).ambient ⟶
          ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg).ambient from τ) :=
  @ChartPushforward.ofIsPushforwardSeq_ambientMap k _ _ Y _ p _ (G.toChartSetup Alg)
    ((G.enlarge A' q τ hτ hker hsnc).toChartSetup Alg) τ
    (isClosedImmersion_enlarge_ambientMap G Alg A' q τ hτ hker hsnc)
    (emb_comp_enlarge_eq G Alg A' q τ hτ hker hsnc)
    (isPushforwardSeq_ambientSeq_enlarge G Alg hAlg A' q τ hτ hker hsnc c hc hcodim)

end EmbeddingDatum

end Hironaka

end
