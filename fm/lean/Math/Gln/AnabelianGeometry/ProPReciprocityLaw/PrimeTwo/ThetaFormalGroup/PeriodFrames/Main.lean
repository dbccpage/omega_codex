import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.CriticalPoint
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.Parameters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open ProP.Family

theorem modelsExist {ι : ℂ ≃+* ℂ_[2]} (immerse : LefschetzImmersionAtOrigin₂) (coordinates : CoordinatesExist ι) :
    ModelsExist ι := fun g Ω hΩ good => by
  have model (F : Subfield ℂ) (hF : ∀ c, IsAlgebraic ℚ c → c ∈ F) (ratio : ∀ β β', null Ω β / null Ω β' ∈ F) :
      ∃ M : Model ι Ω, ∀ j, IsFormOver Ω F (M.r j) := by
    obtain ⟨r, hr, defined⟩ := exists_parameters hΩ (coordinates g Ω hΩ good) hF ratio
    obtain ⟨M, rfl⟩ := parametersGiveModels immerse coordinates g Ω r hΩ good hr
    exact ⟨M, defined⟩
  by_cases ratio : ∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))
  swap
  · exact (model ⊤ (by simp) (by simp)).imp fun _ _ h => (ratio h).elim
  obtain ⟨M, defined⟩ := model ((algebraicClosure ℚ_[2] ℂ_[2]).toSubfield.comap ι.toRingHom)
    (fun c hc => mem_algebraicClosure_iff.2 ((hc.algHom ι.toRingHom.toRatAlgHom).tower_top _))
    fun β β' => mem_algebraicClosure_iff.2 (ratio β β')
  let S : Set ℂ_[2] := ↑(Polynomial.nthRootsFinset 32 (1 : ℂ_[2])) ∪
    Set.range fun i : _ × _ × _ => ι (M.r i.1 i.2.1 * null Ω i.2.2)
  refine ⟨M, fun _ => ⟨.adjoin _ S, IntermediateField.finiteDimensional_adjoin ?_,
    fun ζ hζ => IntermediateField.subset_adjoin _ S (.inl (by simp [← map_pow, hζ])),
    fun j β β' => IntermediateField.subset_adjoin _ S (.inr ⟨(j, β, β'), rfl⟩)⟩⟩
  rintro x (hx | ⟨i, rfl⟩)
  · exact .of_pow (n := 32) (by simp) ((Polynomial.mem_nthRootsFinset (by simp) _).1 hx ▸ isIntegral_one)
  · exact defined _ _ _

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
