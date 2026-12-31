import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.ParameterFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.ArtinExponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.RankInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.LanglandsData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.PairFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ParameterParts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.FactorsWithoutMonodromy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.IsomorphismClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.DeligneFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.InductionStep
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.FirstBlockZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.StandardFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.LevelArtinExponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.SatakeParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.Segments
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.AdditiveCharacterChange
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.HenniartCharacterisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.FieldIsomorphisms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.BaseChangeInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.ExtensionGlobalisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.WeilDeligneOperations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ExistenceAndUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.Subquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.CuspidalSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.SupercuspidalProductTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.ConstituentDetection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.MackeyGeometricLemmaKey
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.WhittakerHeredity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SlopePolygon
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Weight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.LinkedSegments
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.CuspidalSupports
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericityCriterion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem dual_dual (φ : CompletionLanglandsSubgroup t → ℂ) : dual (dual φ) = φ := funext fun g => congrArg φ (inv_inv g)
theorem hasWeilDeligne (B : IsBijection par) (F : St_factors v t ε) (C : St_classes t) : HasWeilDeligne par := fun n hn => by
  refine ⟨fun π => ?_, fun D => ?_, fun π π' D D' h h' => ?_⟩
  · obtain ⟨D, hD⟩ := (C.classes n).1.ge (F.closed n n _ _ (B.parameter π) (B.parameter π)).1
    exact ⟨D, by rw [hD, dual_dual]⟩
  · have h := (C.classes n).1.le ⟨D, rfl⟩
    exact B.surjective _ hn (F.closed n n _ _ h h).1
  · rw [← B.injective, ← (C.classes n).2, show par π = _ from h, show par π' = _ from h']
    exact ⟨fun e => by simpa only [dual_dual] using congrArg dual e, congrArg dual⟩

theorem atGoodFields [Footing] : AtGoodFields := fun K _ _ p t v a ε par good h => by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨R, laws⟩ := Deligne.s_laws
  obtain ⟨L, H⟩ := Ctx.ex good laws h
  have F := c_factors H
  have P := c_parts H.set.place
  have M := c_flat H F P
  have C := c_classes H.set.place P
  have D := c_deligne H F P M C
  have S := c_split H
  have G := c_data H
  exact ⟨⟨F.closed, F.factors, F.add, F.shift, c_exponent H F, P.parts, C.classes, C.trace, D.roots, D.monodromy⟩, G, c_standard H F S c_step c_first, c_levels H F G, c_satake H F S,
    (c_segments H P S).1, (c_segments H P S).2, c_character H, c_pairs H F G, hasWeilDeligne H.built.bijection F C, c_henniart H F P M⟩

theorem ofGeneric [Footing] : OfGeneric := fun K _ _ p t v a ε par good h => by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨R, laws⟩ := Deligne.s_laws
  obtain ⟨L, H⟩ := Ctx.ex good laws h
  have C := atGoodFields K p t v a ε par good h
  have F := c_factors H
  have P := c_parts H.set.place
  have J := c_induce L
  have T := c_theta H J
  have D := c_detect L J
  have W := c_weight H.set.place P
  have A := c_supports H P J (c_cuspidal H J) (c_mackey H J T D) C.supports
  have G : GenericCriterion ε par := fun n π μ ψ s => by
    obtain ⟨δ, u, H'⟩ := H.change s L.unif
    obtain ⟨σ, hσ, -⟩ := P.parts n _ (H.built.bijection.parameter π)
    have g := c_generic H' P J T D (whittaker_heredity H' J) (c_polygon H J) W C.supports A C.data n π σ hσ
    exact ⟨g.1, fun β E f => g.2.trans (c_linked H F P (c_flat H F P) W _ σ β E hσ f).symm⟩
  exact ⟨A, G, fun m π μ ψ β E c s g => ((G _ π μ ψ s).1.1 g).elim fun l d => C.levels m π l β E c d⟩

theorem complements [Footing] : Complements := fun K _ _ p t v a ε par good h => by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨R, laws⟩ := Deligne.s_laws
  obtain ⟨L, H⟩ := Ctx.ex good laws h
  have P := c_parts H.set.place
  have G := ofGeneric K p t v a ε par good h
  exact ⟨c_operations H.set.place P (c_classes H.set.place P), c_determined H (atGoodFields K p t v a ε par good h) (c_induce L) (whittaker_heredity H (c_induce L)) G.1 G.2.1⟩

theorem moreOf [Footing] : LocalLanglandsCorollaries ∧ OfGeneric ∧ Complements ∧ LocalLanglandsPremises := ⟨⟨c_extension, atGoodFields, c_transport, c_transfers⟩, ofGeneric, complements, local_langlands_premises⟩

theorem more : LocalLanglandsCorollaries ∧ OfGeneric ∧ Complements ∧ LocalLanglandsPremises := @moreOf Footing.free

end GeneralLinearForms.LocalBijection
