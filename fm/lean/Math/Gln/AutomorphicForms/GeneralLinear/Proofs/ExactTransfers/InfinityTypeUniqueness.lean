import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_inU
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : AdelicAnalysis.AdelesLocallyCompact → LocalZetaFunction.EigenformClassNonempty → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → ExactTransfers.ClassInfinitesimalCharacterUnique₂ := by
  intro adl cl exE pc pcI hm wk kil k _ _ f g τ l l' hs h1 h2
  have := adl k
  have hE : Eigen f := hs.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨φ, hφ⟩ := cl k f hE
  have key : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜), P.Inf → P.InfinitesimalCharacterCompatible τ → l = l' := by
    intro 𝕜 _ P p1 p2
    borelize 𝕜
    obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
    have a1 := (kil k 𝕜 P f ν _ p1 hν).2.1 f φ (hE.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩) ((p2 _ _ _).1 h1) hφ
    have a2 := (kil k 𝕜 P f ν _ p1 hν).2.1 g φ hs ((p2 _ _ _).1 h2) hφ
    exact (((wk 𝕜 f.n ν _ P.j φ _ hν).2 a2).2 fun x => hφ.1.cont.comp (continuous_const.mul (pc k 𝕜 P f.n).cont.1)).2.2.1 l hφ.1.ne a1
  rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
  · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).1 e
    exact key ℝ P p1 p2
  · obtain ⟨P, p1, p2, -⟩ := (pcI k _ τ rfl).2 e e1 e2
    exact key ℂ P p1 p2

end GeneralLinearForms.Proofs₂.ExactTransfers_inU
