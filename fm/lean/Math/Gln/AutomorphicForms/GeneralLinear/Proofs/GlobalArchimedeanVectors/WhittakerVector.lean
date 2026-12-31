import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalWhittakerVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : LocalZetaFunction.ClassNonemptyWithParameters → LocalZetaFunction.ClassFormIsLevelVector → LocalZetaFunction.SatakeParametersUnique → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → GlobalArchimedeanVectors.ArchimedeanVectorProperty := by
  intro cl vec sU exE pc pcI hm wk kil k _ _ _ f T a l hP hI
  obtain ⟨φ, M, hCl, hMd, -, hLev, hSat⟩ := cl k f T a hP
  obtain ⟨g, hV⟩ := vec k f φ T M hCl hMd hLev fun u hu => ⟨_, hSat u hu⟩
  have key : ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (P : AdelicFactorPlace k 𝕜) σ, P.Inf → P.InfinitesimalCharacterCompatible σ → (l σ).card = f.n ∧ DeterminantOperators.WAt P.j φ (l σ) := by
    intro 𝕜 _ _ _ P σ p1 p2
    obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
    obtain ⟨g', h1, h2⟩ := hI σ
    have h := (kil k 𝕜 P f ν _ p1 hν).2.1 g' φ h1 ((p2 _ _ _).1 h2) hCl
    exact ⟨h.1, (((wk 𝕜 f.n ν _ P.j φ _ hν).2 h).2 fun x => hV.bc.1.comp (continuous_const.mul (pc k 𝕜 P f.n).cont.1)).2.2.2⟩
  refine ⟨f.n, M, φ, f.pos, ⟨hV.bc, hV.inv, hV.cen, hV.ne, hV.lev, fun v hv => ?_⟩, fun σ => ⟨?_, fun e => ?_, fun e he hx => ?_⟩⟩
  · rw [← sU k v f.n _ _ _ hV.ne (hV.loc v hv).1 (hSat v hv)]; exact hV.loc v hv
  · rcases (exE k σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ σ rfl).1 e
      exact (key ℝ P σ p1 p2).1
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ σ rfl).2 e e1 e2
      exact (key ℂ P σ p1 p2).1
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k _ σ rfl).1 e
    exact p3 _ ▸ (key ℝ P σ p1 p2).2
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k _ σ rfl).2 e he hx
    exact p3 _ ▸ (key ℂ P σ p1 p2).2

end GeneralLinearForms.Proofs₂.GlobalWhittakerVector
