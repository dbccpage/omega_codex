import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
set_option autoImplicit false
open NumberField

namespace ArtinGaloisProofs.TemperedAlgebraicFormsCM

theorem algAt {K : Type} [Field K] [NumberField K] (f : RamanujanSelberg.Form K) (h : UnitaryTraceFormula.RegAlg f) (τ : K →+* ℂ) :
    CyclicBaseChange.AlgAt τ f.φ := by
  obtain ⟨l, hl, -, hz⟩ := h τ
  refine ⟨l, hl, fun a ha b hb => ?_⟩
  obtain ⟨m, rfl⟩ := hz a ha
  obtain ⟨m', rfl⟩ := hz b hb
  exact ⟨m - m', by simp⟩

theorem temp : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces := by
  intro k _ _ Tw e t ht w z hz
  obtain ⟨f, polarization_condition, -, hsat, -, -⟩ := ht
  have hT : f.Tempered := CyclicBaseChange.ramAlg k (Or.inr inferInstance) f
    ⟨Classical.arbitrary _, algAt f polarization_condition.2.2.2.1 _⟩
  exact hT.2.2.2.1 w.1 (t w) (hsat w) z hz

end ArtinGaloisProofs.TemperedAlgebraicFormsCM

namespace ArtinGalois.ComparisonReductions
theorem temperedness_reduction_holds : ArtinGalois.ComparisonReductions.TemperednessOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.TemperednessOfLocalGlobal ArtinGalois.LocalConstantReductions.TemperednessOfComparison
  exact fun _ _ _ _ => ArtinGaloisProofs.TemperedAlgebraicFormsCM.temp
end ArtinGalois.ComparisonReductions
