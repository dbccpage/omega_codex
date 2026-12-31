import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Completion

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion UniformSpace
noncomputable section

theorem exists_completed_fraction_field {CC K R : Type} [NontriviallyNormedField CC] [NormedField K] [IsUltrametricDist K] [CommRing R]
    (φ : R →+* K) (c : CC →+* R) (hc : ∀ a, ‖φ (c a)‖ = ‖a‖) :
    ∃ (Ψ : Type) (_ : NontriviallyNormedField Ψ) (_ : IsUltrametricDist Ψ) (_ : CompleteSpace Ψ)
      (_ : NormedAlgebra CC Ψ) (ψ : R →+* Ψ), (∀ r, ‖ψ r‖ = ‖φ r‖) ∧ (∀ a, ψ (c a) = algebraMap CC Ψ a) ∧
      ∀ (z : Ψ) (ε : ℝ), 0 < ε → ∃ a b, b ≠ 0 ∧ ‖z - ψ a / ψ b‖ < ε := by
  let F : Subfield K := Subfield.closure (φ.range : Set K)
  let φ' : R →+* F := φ.codRestrict F fun r => Subfield.subset_closure ⟨r, rfl⟩
  have hφ' : ∀ r, ‖φ' r‖ = ‖φ r‖ := fun _ => rfl
  letI iF : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := CC)
        exact ⟨φ' (c a), by rw [hφ', hc]; exact ha⟩ }
  haveI iU : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
      IsUltrametricDist.norm_add_le_max (x : K) (y : K)
  let ψ : R →+* Completion F := (valuedFieldCompletionHom F).comp φ'
  have hψ : ∀ r, ‖ψ r‖ = ‖φ r‖ := fun r => (valuedFieldCompletionHom_norm F _).trans (hφ' r)
  letI iA : Algebra CC (Completion F) := (ψ.comp c).toAlgebra
  letI iN : NormedAlgebra CC (Completion F) :=
    { iA with
      norm_smul_le := fun a w => by
        change ‖ψ (c a) * w‖ ≤ _
        rw [norm_mul, hψ, hc] }
  refine ⟨Completion F, completionNontriviallyNormedField F, compl_ultra F, inferInstance, iN, ψ, hψ, fun _ => rfl, ?_⟩
  intro z ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 (compl_dense F) z ε hε
  rw [dist_eq_norm] at hk
  obtain ⟨y, hy, w, hw, e⟩ := Subfield.mem_closure_iff.1 k.2
  rw [Subring.closure_eq] at hy hw
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hw
  have e' : φ' a / φ' b = k := Subtype.ext e
  have e2 : ψ a / ψ b = (k : Completion F) := by
    rw [← e']
    exact (map_div₀ (valuedFieldCompletionHom F) _ _).symm
  by_cases hb : b = 0
  · haveI : Nontrivial R := φ.domain_nontrivial
    refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [← e2, hb, map_zero, div_zero] at hk
    rw [map_zero, zero_div]
    exact hk
  · exact ⟨a, b, hb, by rw [e2]; exact hk⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
