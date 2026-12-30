import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.LevelSubgroupOpen
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.CompactAutomorphismGroup

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroConjugation

open HE ConstantsValuationRigidity PartnerConstantSubfield

theorem levelZeroConjugation_of_parts (hcf : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hrf : LevelZeroConjugationFacts.DecompositionFixesLevelField)
    (hfs : LevelZeroConjugationFacts.FrobeniusOnConstantsExists) (hfe : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius)
    (htc : LevelZeroConjugationFacts.CompactConjugateLimit) : LevelZeroFibreConjugates := by
  intro p l _ hl hpl ka K _ _ _ _ _ _ D hR io ch _ m t _ _ e1 he MD
  have hc : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hOm := hR.2.1
  have hEv := hR.2.2.1
  obtain ⟨-, -, -, -, hfg, -, hmonoK, hKfin, -, -⟩ := id hOm
  obtain ⟨hmonoR, hcovR, -, -, hAA⟩ := id hEv
  obtain ⟨σF, hσF⟩ := hfs p
  have : CompactSpace (RatFuncZModGaloisGroup p) := PadicSections.V.TowCpt_cpt (RatFunc (ZMod p)) (RatFuncZModClosure p) inferInstance
  intro m' b hm g hg x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := hfg m'
    have hfinK := LevelGroupOpen.kLa_finite l hl D hc hcf m' b s hs
    have hkfin : (LevelConstants p l D m' b).Finite := Set.finite_coe_iff.mp hfinK
    obtain ⟨i0, hi0⟩ := LevelGroupOpen.exists_R D hmonoR hcovR _ (hkfin.insert t)
    have ht0 := hi0 t (Set.mem_insert _ _)
    have hk0 : ∀ z ∈ LevelConstants p l D m' b, z ∈ D.R i0 := fun z hz => hi0 z (Set.mem_insert_of_mem _ hz)
    unfold AA at hAA
    choose Sb hSb using hAA
    obtain ⟨SC, hSCfin, hSC⟩ := hrf p l K D hl hpl hOm hEv m' b
    let Sbad : Set (ValuationSubring K) := (⋃ i ∈ (Finset.range (i0 + 1) : Set ℕ), Sb i) ∪ SC
    have hSbad : Sbad.Finite :=
      ((Finset.range (i0 + 1)).finite_toSet.biUnion (fun i _ => (hSb i).1)).union hSCfin
    have hgood : ∀ u ∈ D.PL, below u ∉ Sbad → ∀ i ≤ i0, PartnerConjugateToLevel.EvGood (p := p) D i u := by
      intro u hu hus i hi
      exact (hSb i).2 u hu (fun h => hus (Or.inl (Set.mem_iUnion₂.mpr
        ⟨i, by simp only [Finset.coe_range, Set.mem_Iio]; omega, h⟩)))
    obtain ⟨c, hcB⟩ := htc (GK K) (RatFuncZModGaloisGroup p) (Finset (ValuationSubring K))
      (fun S => {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ (D.Km m).fixingSubgroup ∧
        q.2 ∈ ConstantsFixingSubgroup₂ p D e1 (CkP p D) ∧ ∃ u ∈ D.PL, below u ∉ (S : Set (ValuationSubring K)) ∧
          ∃ n, CPartner p D e1 t (CkP p D) q.1 u n q.2})
      (fun S => {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ GLa l D m' b ∧
        q.2 ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m' b) ∧
          ∃ u ∈ D.PL, below u ∉ (S : Set (ValuationSubring K)) ∧
          ∃ n, CPartner p D e1 t (LevelConstants p l D m' b) q.1 u n q.2})
      g x (by
      intro S S' hSS' q hq
      obtain ⟨h1, h2, u, hu, hus, hP⟩ := hq
      exact ⟨h1, h2, u, hu, fun h => hus (Finset.coe_subset.mpr hSS' h), hP⟩)
      (by
      intro S
      have hx0 : (g, x) ∈ PartnerPairLimitSet p D e1 t (D.Km m).fixingSubgroup (CkP p D) := hx
      unfold PartnerPairLimitSet at hx0
      exact Set.mem_iInter₂.mp hx0 (S : Set (ValuationSubring K)) S.finite_toSet)
      (by
      intro S
      classical
      refine ⟨S ∪ hSbad.toFinset, GLa l D m' b,
        (LevelGroupOpen.gLa_open l hl D m' b (hKfin m').1).mem_nhds hg, ?_⟩
      rintro g' x' ⟨-, -, u, hu, hus, n, hP⟩ hg'
      have hus1 : below u ∉ (S : Set (ValuationSubring K)) := fun h => hus (by simp [h])
      have hus2 : below u ∉ Sbad := fun h => hus (by simp [h])
      have hevt : ∀ i, t ∈ D.R i → D.ev i0 u t = D.ev i u t := by
        intro i hti
        rcases le_total i i0 with h | h
        · exact (hgood u hu hus2 i h).2.2.2.1 i0 h t hti
        · exact ((hgood u hu hus2 i0 le_rfl).2.2.2.1 i h t ht0).symm
      obtain ⟨σ, hσ1, hσ2⟩ := PartnerConjugateToLevel.step l D hc hfe σF hσF e1 he t m' b i0 ht0 hk0 u
        (hgood u hu hus2 i0 le_rfl) hevt
        (fun g'' hg'' hact z hz => hSC u hu (fun h => hus2 (Or.inr h)) g'' hg'' hact z hz)
        g' hg' n x' hP
      exact ⟨σ, hg', hσ1, u, hu, hus1, n, hσ2⟩)
    refine ⟨c, c⁻¹ * x * c, ?_, by group⟩
    show (g, c⁻¹ * x * c) ∈ PartnerPairLimitSet p D e1 t (GLa l D m' b) (LevelConstants p l D m' b)
    unfold PartnerPairLimitSet
    refine Set.mem_iInter₂.mpr (fun S hS => ?_)
    have := hcB hS.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  · rintro ⟨c, y, hy, rfl⟩
    exact ConjugatePartnersLevelZero.conj_mem_levelZero_section l D hc hmonoK e1 he t m m' b hm g y hy c

end LevelZeroConjugation
end G
end PadicSections

end
