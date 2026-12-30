import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.FourierTransformRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.CayleyTransposedOperator
open GeneralLinearForms.CayleyRelation GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

theorem transform_foldr_determinant_operators (h1 : DeterminantOperators.DeterminantOperatorFourier) (h2 : DeterminantOperators.DeterminantOperatorSmoothCommute) (k : Type) [Field k] [NumberField k] (n : ℕ)
    (b : (Fin (n * n) → EE k) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : HasCompactSupport b)
    (L : List (k →+* ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (L.foldr (fun σ h => Dsg σ (Dsg σ h)) b) ∧
    tsupport (L.foldr (fun σ h => Dsg σ (Dsg σ h)) b) ⊆ tsupport b ∧
    ∀ u, tE (L.foldr (fun σ h => Dsg σ (Dsg σ h)) b) u
      = (((2 * Real.pi * I) ^ n) ^ 2) ^ L.length * (L.map fun σ => sS σ (coordinateDet u) ^ 2).prod * tE b u := by
  induction L with
  | nil => exact ⟨hb, subset_rfl, fun u => by simp⟩
  | cons σ L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    set g := L.foldr (fun σ h => Dsg σ (Dsg σ h)) b with hg
    have gc : HasCompactSupport g := IsCompact.of_isClosed_subset hc (isClosed_tsupport _) i2
    obtain ⟨a1, a2, -⟩ := h2 k n σ g i1
    have ac : HasCompactSupport (Dsg σ g) := IsCompact.of_isClosed_subset gc (isClosed_tsupport _) a2
    obtain ⟨c1, c2, -⟩ := h2 k n σ (Dsg σ g) a1
    rw [List.foldr_cons, ← hg]
    refine ⟨c1, (c2.trans a2).trans i2, fun u => ?_⟩
    rw [h1 k n σ _ u a1 ac, h1 k n σ _ u i1 gc, i3 u, List.map_cons, List.prod_cons, List.length_cons]
    ring

theorem main : DeterminantOperators.DeterminantOperatorFourier → DeterminantOperators.DeterminantOperatorSmoothCommute → GeneralLinearForms.CayleyRelation.St_tDe := by
  intro h1 h2 k _ _ n b hb hc
  obtain ⟨i1, i2, i3⟩ := transform_foldr_determinant_operators h1 h2 k n b hb hc (Finset.univ : Finset (k →+* ℂ)).toList
  have dc : HasCompactSupport (ProductSquaredCayleyOperator b) := IsCompact.of_isClosed_subset hc (isClosed_tsupport _) i2
  refine ⟨i1, dc, fun ht => ⟨i1, dc, i2.trans ht.2.2⟩, fun u => ?_⟩
  have e := i3 u
  rw [Finset.length_toList, Finset.prod_map_toList, ← pow_mul] at e
  exact e

end GeneralLinearForms.Proofs₂.CayleyTransposedOperator
