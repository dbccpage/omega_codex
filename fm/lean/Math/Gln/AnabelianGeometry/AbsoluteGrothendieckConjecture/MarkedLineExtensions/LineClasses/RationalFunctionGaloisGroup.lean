import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CharacterConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_gal : IsGalois (RatFunc K) Ω := by
  have : Algebra.IsAlgebraic (RatFunc K) Ω := IsAlgClosure.isAlgebraic
  have : Normal (RatFunc K) Ω := IsAlgClosure.normal _ _
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_compact : CompactSpace (Ω ≃ₐ[RatFunc K] Ω) := by
  have := lc_gal (K := K) (Ω := Ω)
  infer_instance

theorem lc_fix_mem (z : Ω) (hz : IsAlgebraic K z) (hf : ∀ τ : Ω ≃ₐ[RatFunc K] Ω, τ z = z) :
    ∃ c : K, algebraMap K Ω c = z := by
  have := lc_gal (K := K) (Ω := Ω)
  obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed z).2 hf)
  have hfa : IsAlgebraic K f := (isAlgebraic_algebraMap_iff (algebraMap (RatFunc K) Ω).injective).1 hz
  by_cases hc : ∃ c, f = RatFunc.C c
  · obtain ⟨c, rfl⟩ := hc
    exact ⟨c, by rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, RatFunc.algebraMap_eq_C]⟩
  · exact absurd hfa (RatFunc.transcendental_of_ne_C f hc)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
