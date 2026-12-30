import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
noncomputable section

theorem isGalois_rat_Kb : IsGalois ℚ (Kb ℚ) := by
  have h : ∀ (k : Type) [Field k] [CharZero k], IsGalois k (Kb k) := fun k _ _ => inferInstance
  convert h ℚ
  all_goals exact Subsingleton.elim _ _

theorem isGalois_algClosure_rat_intermediateField (K : IntermediateField ℚ (Kb ℚ)) : IsGalois K (Kb ℚ) :=
  have := isGalois_rat_Kb
  IsGalois.tower_top_intermediateField K

theorem exists_Gk_eq_ringEquiv (φ : Kb ℚ ≃+* Kb ℚ) : ∃ σ : AbsGaloisGroup₂ ℚ, ∀ z : Kb ℚ, σ z = φ z :=
  ⟨AlgEquiv.ofRingEquiv (f := φ) (fun c => by simp only [eq_ratCast, map_ratCast]), fun _ => rfl⟩

theorem placesConjugateOfRestrictEq_holds : PlacesConjugateOfRestrictEq := by
  intro K O O' h
  have : IsGalois K (Kb ℚ) := isGalois_algClosure_rat_intermediateField K
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := K) O O' (fun x => h x x.2)
  obtain ⟨σ, hσ⟩ := exists_Gk_eq_ringEquiv δ.toRingEquiv
  exact ⟨σ, fun z hz => (hσ z).trans (δ.commutes ⟨z, hz⟩), fun z => by rw [hσ]; exact hδ z⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
