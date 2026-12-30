import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart05
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem co (hT : IsUnramifiedNormalTower p H H₁ Z f F n) [Fintype (GeometricCosets p H H₁)] {z} (hz : z ∈ GeometricCocycles₂ p H₁ Z f) : ∃ z' ∈ GeometricCocycles₂ p H Z f, ∀ g ∈ GeometricGaloisSubgroup₇ p H₁,
    z' g = ∑ q : GeometricCosets p H H₁, du f q.out *ᵥ z (q.out.1⁻¹ * g * q.out) := by
  obtain ⟨C, hC⟩ := cor hT
  refine ⟨_, (C ⟨z, hz⟩).2, fun g hg => (hC _ ⟨g, ge_mono hT.2.1 hg⟩).trans (Finset.sum_congr rfl fun q _ => ?_)⟩
  rw [sm1 hT _ hg.1]; rfl
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f5_holds₂ : F5 := by
  intro l p _ ka K _ _ _ hB H H₁ Z d f F n hT z hz
  have := geometricSubgroup_quotient_finite hT
  have := Fintype.ofFinite (GeometricCosets p H H₁)
  obtain ⟨z', a, b⟩ := co hT hz
  exact ⟨z', a, 0, fun g hg => by rw [b g hg, finsum_eq_sum_of_fintype, mulVec_zero, sub_zero, add_zero]⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart05
