import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeTensorSymmetric
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySumFamilies
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TransferUniqueness
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
namespace CuspidalityCriteria₂
theorem formOf (hL : FormLink) {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (a : TransferCuspidality.Fam F)
    (h : π.IsUnitaryCuspidalWithSatake a) : ∃ f : RamanujanSelberg.Form F, f.n = n ∧ TransferCuspidality.Par f a ∧ (π.RepTemperedAlmostEverywhere → f.IsTemperedAtAlmostAllPlaces) := by
  obtain ⟨hc, hu, hs⟩ := h
  obtain ⟨h1, -, f, hfV, hf0, hfs⟩ := (hL F).1 n π hc hu
  refine ⟨⟨n, hc.1, f, h1 f hfV hf0⟩, rfl, Filter.Eventually.mono hs fun v hv => hfs v _ hv, fun ht => ?_⟩
  refine Filter.Eventually.mono ht ?_
  rintro v ⟨b, hb, hn⟩
  exact ⟨b, hfs v b hb, hn⟩
end CuspidalityCriteria₂
theorem tCu : TCu := by
  intro hL hFam hP hCI hSym hTen hT2 hCr hBA
  refine ⟨hP, fun a ε rec hr F _ _ hF => ?_⟩
  obtain ⟨hC1, hC2, hC3⟩ := hCI a ε rec hr F hF
  refine ⟨?_, ?_, fun K _ _ _ hK => ?_⟩
  · intro π α β h
    obtain ⟨f, -, hp, -⟩ := CuspidalityCriteria₂.formOf hL π _ h
    obtain ⟨s1, s2, s3, -⟩ := hSym F hF f α β hp
    have e : ∀ k, SymCusp rec π k ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := fun k => hC1 π α β k h
    exact ⟨fun k => (e k).trans (s1 k).2.1, (forall_congr' e).trans (s2.trans (e 6).symm), (forall_congr' e).trans s3⟩
  · intro n n' π π' a a' h h' hd
    obtain ⟨f, hn, hp, ht⟩ := CuspidalityCriteria₂.formOf hL π _ h
    obtain ⟨f', hn', hp', ht'⟩ := CuspidalityCriteria₂.formOf hL π' _ h'
    have hd' : f'.IsTemperedAtAlmostAllPlaces ∨ f'.n ≤ 6 := by
      rcases hd with d | d
      · exact Or.inr (hn'.le.trans d)
      · exact Or.inl (ht' d)
    obtain ⟨-, t2, -, t4, t5⟩ := hTen F hF f f' a a' hp hp' hd'
    have e := hC2 n n' π π' a a' h h' hd
    refine ⟨e.trans t2, e.trans t4, fun d => e.trans (t5 ?_), fun h2 hs => ?_⟩
    · rcases d with d | d
      · exact Or.inr (hn.le.trans d)
      · exact Or.inl (ht d)
    · obtain ⟨u1, u2⟩ := hT2 F hF f f' a a' hp hp' (hn.trans h2) hs
      exact ⟨fun m => e.trans (u1 (hn'.trans m)).1, fun m => e.trans (u2 (hn'.trans m))⟩
  · obtain ⟨hB, hA⟩ := hC3 K hK
    constructor
    · intro n π a h
      obtain ⟨f, hn, hp, ht⟩ := CuspidalityCriteria₂.formOf hL π _ h
      obtain ⟨ha, e⟩ := hB n π a h
      have c := (hCr F K).1 a ⟨f, hp⟩ ha
      obtain ⟨-, -, -, b4, -⟩ := (hBA F K (And.intro hF hK)).2.1 f a hp
      refine ⟨e.trans c.1, fun d => e.trans (b4 ?_), fun g => e.trans (c.2 g)⟩
      rcases d with d | d
      · exact Or.inr (hn.le.trans d)
      · exact Or.inl (ht d)
    · intro n π b h
      obtain ⟨f, -, hp, -⟩ := CuspidalityCriteria₂.formOf hL π _ h
      obtain ⟨ha, e⟩ := hA n π b h
      have c := (hCr F K).2 b ⟨f, hp⟩ ha
      exact ⟨e.trans c.1, fun g => e.trans (c.2 g)⟩
end AutomorphicRepComparison
end
end
section
namespace AutomorphicRepComparison
open AutomorphicRepresentation
theorem relUnique : RelUnique := tRu WeilDeligneDictionary.gExt WeilDeligneDictionary.indUnique WeilDeligneDictionary.imExists
section
variable (k : AutomorphicHypotheses) (j : TransferCuspidality.JacquetShalikaCuspidalityCriterion)
include k j
theorem unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion : UnitarySumCuspidalIffFamily ∧ FamLink ∧ PoleCriterion := tCm k (cuspidalModelLifting_holds k) checks.2.1 j
theorem cIff (d : AdmissibleModelClauses) : TransferCuspidalIff :=
  tCi k d twJ models (cuspidalModelLifting_holds k) (formalSumModelLifting_holds k) ramanujan_temperedness_hypotheses_model satakeInductionBaseChange_holds satakeTensorSymmetricPower_holds (unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion k j).1 (unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion k j).2.1 relUnique
theorem cuspidality (d : AdmissibleModelClauses) (s : TransferCuspidality.SymCrit) (t : TransferCuspidality.TemperedTensorCuspCriterion) (t2 : TransferCuspidality.RamakrishnanWangTensorCuspCriterion) (c : TransferCuspidality.TransferCuspidalityCriteria) (b : TransferCuspidality.BaseChangeInductionCriteria) : CuspidalityCriterion :=
  tCu checks.2.1 (unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion k j).2.1 (unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion k j).2.2 (cIff k j d) s t t2 c b
end
end AutomorphicRepComparison
end
