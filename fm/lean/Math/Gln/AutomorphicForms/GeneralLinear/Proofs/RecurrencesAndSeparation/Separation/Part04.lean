import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFourthPart
open GeneralLinearForms.RecurrencesAndSeparation

def cf {X : Type} (U : Multiset X) : X →₀ ℂ := (Multiset.toFinsupp U).mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero

theorem multisetSum_eq_linearCombination {X P : Type} (φ : X → P → ℂ) (U : Multiset X) : EisensteinSums.sm φ U = Finsupp.linearCombination ℂ φ (cf U) := by
  induction U using Multiset.induction_on with
  | empty => simp [EisensteinSums.sm, cf]
  | cons a s ih =>
    have e : cf (a ::ₘ s) = Finsupp.single a 1 + cf s := by
      unfold cf
      rw [← Multiset.singleton_add, map_add, Finsupp.mapRange_add Nat.cast_add, Multiset.toFinsupp_singleton,
        Finsupp.mapRange_single, Nat.cast_one]
    rw [e, map_add, ← ih, Finsupp.linearCombination_single, one_smul]
    simp [EisensteinSums.sm]

theorem multisetSum_mem_span {X P : Type} (φ : X → P → ℂ) (U : Multiset X) : EisensteinSums.sm φ U ∈ Submodule.span ℂ (Set.range φ) := by
  rw [multisetSum_eq_linearCombination, ← Finsupp.range_linearCombination]
  exact LinearMap.mem_range_self _ _

theorem main : MultisetSolutionUnique := by
  intro X P φ A A' ψ U U' hli hA hA' h h'
  have hf : EisensteinSums.sm φ U - EisensteinSums.sm φ U' ∈ Submodule.span ℂ (Set.range φ) := Submodule.sub_mem _ (multisetSum_mem_span φ U) (multisetSum_mem_span φ U')
  have h0 : A * (A' * (EisensteinSums.sm φ U - EisensteinSums.sm φ U')) = 0 := by
    have : A * (A' * (EisensteinSums.sm φ U - EisensteinSums.sm φ U')) = A' * (A * EisensteinSums.sm φ U) - A * (A' * EisensteinSums.sm φ U') := by ring
    rw [this, h, h']; ring
  have h1 := (hA' _ hf).2 ((hA _ (hA' _ hf).1).2 h0)
  have h2 : EisensteinSums.sm φ U = EisensteinSums.sm φ U' := sub_eq_zero.1 h1
  rw [multisetSum_eq_linearCombination, multisetSum_eq_linearCombination] at h2
  have h3 : cf U = cf U' := hli h2
  exact Multiset.toFinsupp.injective (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective h3)

end GeneralLinearForms.Proofs₂.SeparationFourthPart
