import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open ProP.Family IntermediateField

theorem tateModulesAreUnramified {ι : ℂ ≃+* ℂ_[2]} (inertia : InertiaActsTrivially ι) :
    TateModulesAreUnramified ι := by
  intro l g hp Ω hl hΩ good
  have : Algebra.IsAlgebraic ℚ (moduliField Ω) := isAlgebraic_adjoin <| by
    rintro z (h | ⟨β, β', rfl⟩)
    · exact .of_pow (n := 32) (by decide) (h.out ▸ isIntegral_one)
    · exact ((isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)).isAlgebraic_iff.2 (hΩ.2 β β')).isIntegral
  obtain ⟨T, hT⟩ := Varieties.moduliField_fg Ω
  obtain ⟨S, hS, H⟩ := inertia g Ω hΩ.1 good
  refine ⟨adjoin ℚ (S ∪ T), finiteDimensional_adjoin fun z hz => IsAlgebraic.isIntegral <| hz.elim (hS z) fun h =>
    isAlgebraic_iff.1 (this.isAlgebraic ⟨z, hT ▸ subset_adjoin _ _ h⟩), fun σ fixes inertial a m m' eq => ?_⟩
  obtain ⟨-, c, hc⟩ := H σ (fun z h => fixes z (subset_adjoin _ _ (.inl h)))
    ((Varieties.isConjugate_self_iff hΩ.1).2 fun z h => fixes z (adjoin.mono _ _ _ Set.subset_union_right (hT.ge h)))
    fun z h => inertial z (h.restrictScalars ℚ)
  obtain ⟨c', hc'⟩ := Varieties.isTateMatrix_one hΩ.1 a m m' eq
  exact ⟨c * c', by rw [hc _ _ (hp.out.odd_of_ne_two hl).pow, mul_smul, ← hc']; rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
