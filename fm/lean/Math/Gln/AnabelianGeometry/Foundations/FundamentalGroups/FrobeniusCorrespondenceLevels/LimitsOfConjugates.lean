import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.Lift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeFamily
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.OpenNormalFixingSubgroup
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.CompactAutomorphismGroup

noncomputable section

namespace PadicSections
namespace G
namespace LevelConjugateLimits
open HE Topology

theorem isOpen_levelGroup₂ {K : Type} [Field K] (l : ℕ) (D : Datum K) (hl : 0 < l) (hO : OmAx l D)
    (m b : ℕ) : IsOpen (GLa l D m b : Set (GK K)) := by
  haveI := (hO.2.2.2.2.2.2.2.1 m).1
  haveI := finiteDimensional_adjRoots (K := K) l b hl
  exact IntermediateField.fixingSubgroup_isOpen _

def gen {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (t : D.Om)
    (H : Subgroup (GK K)) (k0 : Set D.Om) (S : Set (ValuationSubring K)) : Set (GK K × RatFuncZModGaloisGroup p) :=
  {q | q.1 ∈ H ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 k0 ∧ ∃ u ∈ D.PL, below u ∉ S ∧
      ∃ n, CPartner p D e1 t k0 q.1 u n q.2}

theorem fwd (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hFE : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius)
    (hFS : LevelZeroConjugationFacts.FrobeniusOnConstantsExists) (hRF : LevelZeroConjugationFacts.DecompositionFixesLevelField)
    (hTC : LevelZeroConjugationFacts.CompactConjugateLimit)
    {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] [CharP K p] (D : Datum K)
    (hl : l.Prime) (hpl : p ≠ l) (hR : DensityEvaluationRootConditions p l D) (hp0 : (p : D.Om) = 0)
    (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (t : D.Om) (m' b m'' b' : ℕ) (hm : m' ≤ m'')
    (hb : b ≤ b') (g : GK K) (hg : g ∈ GLa l D m'' b') (x : RatFuncZModGaloisGroup p)
    (hx : x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g) :
    ∃ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b, ∃ y ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m'' b') g, x = c * y * c⁻¹ := by
  classical
  have hO := hR.2.1
  let Y := ↥(LevelConstantsFixingSubgroup p l D e1 m' b)
  haveI : CompactSpace (RatFuncZModGaloisGroup p) := PadicSections.V.TowCpt_cpt _ _ inferInstance
  have hYc : IsClosed ((LevelConstantsFixingSubgroup p l D e1 m' b : Subgroup (RatFuncZModGaloisGroup p)) : Set (RatFuncZModGaloisGroup p)) :=
    isClosed_fixingSubgroup_of_isAlgebraic _
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp hYc.isCompact
  let ιm : GK K × Y → GK K × RatFuncZModGaloisGroup p := fun q => (q.1, (q.2 : RatFuncZModGaloisGroup p))
  have hemb : IsEmbedding ιm := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let G1 := gen p D e1 t (GLa l D m' b) (LevelConstants p l D m' b)
  let G2 := gen p D e1 t (GLa l D m'' b') (LevelConstants p l D m'' b')
  let A : Finset (ValuationSubring K) → Set (GK K × Y) := fun S => ιm ⁻¹' G1 S
  let B : Finset (ValuationSubring K) → Set (GK K × Y) := fun S => ιm ⁻¹' G2 S
  have hx' : ∀ S : Set (ValuationSubring K), S.Finite → (g, x) ∈ closure (G1 S) := by
    intro S hS
    have := hx
    simp only [CorrespondenceFibre₂, PartnerPairLimitSetOfLevel, PartnerPairLimitSet, Set.mem_setOf_eq, Set.mem_iInter] at this
    exact this S hS
  have hxY : x ∈ LevelConstantsFixingSubgroup p l D e1 m' b := by
    have h1 := hx' ∅ Set.finite_empty
    have h2 : closure (G1 ∅) ⊆ Set.univ ×ˢ (LevelConstantsFixingSubgroup p l D e1 m' b : Set (RatFuncZModGaloisGroup p)) := by
      apply closure_minimal _ (isClosed_univ.prod hYc)
      intro q hq
      exact ⟨trivial, hq.2.1⟩
    exact (h2 h1).2
  let x' : Y := ⟨x, hxY⟩
  have hanti : Antitone B := by
    intro S S' hSS q hq
    obtain ⟨h1, h2, u, hu, hbu, n, hP⟩ := hq
    exact ⟨h1, h2, u, hu, fun h => hbu (hSS h), n, hP⟩
  have hA : ∀ S, ((g, x') : GK K × Y) ∈ closure (A S) := by
    intro S
    rw [hemb.closure_eq_preimage_closure_image]
    refine closure_mono ?_ (hx' S S.finite_toSet)
    intro q hq
    exact ⟨(q.1, ⟨q.2, hq.2.1⟩), hq, rfl⟩
  have hcore : ∀ S, ∃ S', ∃ U ∈ 𝓝 g, ∀ (g' : GK K) (y' : Y), (g', y') ∈ A S' → g' ∈ U →
      ∃ σ : Y, (g', σ⁻¹ * y' * σ) ∈ B S := by
    intro S
    obtain ⟨S'', hS'', hL⟩ := PartnerPairLift.lift hCF hFE hFS hRF p l D hl hpl hR hp0 e1 he1 t m' b m''
      b' hm hb S S.finite_toSet
    refine ⟨hS''.toFinset, GLa l D m'' b', (isOpen_levelGroup₂ l D hl.pos hO m'' b').mem_nhds hg, ?_⟩
    rintro g' y' ⟨-, -, u, hu, hbu, n, hP⟩ hg'
    have hbu' : below u ∉ S'' := by simpa using hbu
    obtain ⟨c, hc, y, hxy, hy, hyP⟩ := hL g' y' hg' ⟨u, hu, hbu', n, hP⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    have hco : (((⟨c, hc⟩ : Y)⁻¹ * y' * ⟨c, hc⟩ : Y) : RatFuncZModGaloisGroup p) = y := by
      change c⁻¹ * (y' : RatFuncZModGaloisGroup p) * c = y
      rw [hxy]
      group
    show ιm (g', _) ∈ G2 S
    simp only [ιm, hco]
    exact ⟨hg', hy, hyP⟩
  obtain ⟨c, hc⟩ := hTC (GK K) Y (Finset (ValuationSubring K)) A B g x' hanti hA hcore
  refine ⟨c, c.2, (c : RatFuncZModGaloisGroup p)⁻¹ * x * c, ?_, by group⟩
  simp only [CorrespondenceFibre₂, PartnerPairLimitSetOfLevel, PartnerPairLimitSet, Set.mem_setOf_eq, Set.mem_iInter]
  intro S hS
  have h1 := hc hS.toFinset
  rw [hemb.closure_eq_preimage_closure_image] at h1
  have h2 : ιm '' B hS.toFinset ⊆ G2 S := by
    rintro _ ⟨q, hq, rfl⟩
    have := hq
    simp only [B, Set.mem_preimage, Set.Finite.coe_toFinset] at this
    exact this
  have h3 := closure_mono h2 h1
  exact h3

end LevelConjugateLimits
end G
end PadicSections

end
