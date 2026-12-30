import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.IntegralGenerator.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem map_mem_of_mem_adjoin_simple {Ω : Type} [Field Ω] (φ : M →+* Ω) (S : Subfield Ω) (a : M)
    (hk : ∀ c : k, φ (algebraMap k M c) ∈ S) (ha : φ a ∈ S) :
    ∀ z ∈ IntermediateField.adjoin k {a}, φ z ∈ S := by
  have h : (IntermediateField.adjoin k {a}).toSubfield ≤ S.comap φ := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨c, rfl⟩
      exact hk c
    · rintro _ rfl
      exact ha
  exact fun z hz => h hz

theorem exists_primitive_element_over_adjoin_simple (a : M) (ha : Transcendental k a) :
    ∃ y : M, IntermediateField.adjoin (IntermediateField.adjoin k {a}) {y} = ⊤ ∧
      IsIntegral (IntermediateField.adjoin k {a}) y := by
  have hfin : FiniteDimensional (IntermediateField.adjoin k {a}) M := ((poleDivisorDegree_holds k M) a ha).1
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin k {a}) M
  exact ⟨y, hy, Algebra.IsIntegral.isIntegral y⟩

theorem isIntegral_map_of_range_subset {K0 Ω : Type} [Field K0] [Field Ω] [Algebra K0 Ω] (φ : M →+* Ω)
    (E : IntermediateField k M) (hE : ∀ z ∈ E, φ z ∈ Set.range (algebraMap K0 Ω)) {y : M}
    (hy : IsIntegral E y) : IsIntegral K0 (φ y) := by
  set q := minpoly E y
  set Q : Polynomial Ω := q.map (φ.comp (algebraMap E M))
  have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hy)
  have hQc : ∀ n, Q.coeff n ∈ Set.range (algebraMap K0 Ω) := fun n => by
    rw [coeff_map]
    exact hE _ (q.coeff n).2
  have hl : Q ∈ Polynomial.lifts (algebraMap K0 Ω) := (lifts_iff_coeff_lifts Q).2 hQc
  obtain ⟨Q', hQ'⟩ := (mem_lifts Q).1 hl
  refine IsAlgebraic.isIntegral ⟨Q', ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hQ'
    exact hQ0 hQ'.symm
  · rw [aeval_def, eval₂_eq_eval_map, hQ', eval_map, ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval,
      map_zero]

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
