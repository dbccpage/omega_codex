import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Scalars
import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Classes

open Finset Real

namespace Tensor

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K} {h h' : ℝ}

variable (μ h) in
def LogMassLE : Prop := ∑ s, height (μ s) ≤ exp h

protected theorem LogMassLE.kron (hμ : LogMassLE μ h) (hν : LogMassLE ν h') :
    LogMassLE (μ ⊠ ν) (h + h') :=
  calc ∑ z, height ((μ ⊠ ν) z) ≤ (∑ s, height (μ s)) * ∑ t, height (ν t) := by
        rw [sum_mul_sum, ← Fintype.sum_prod_type']
        exact sum_le_sum fun _ _ => map_mul_le_mul ..
    _ ≤ exp h * exp h' := mul_le_mul hμ hν (sum_nonneg fun _ _ => apply_nonneg ..) (exp_nonneg h)
    _ = _ := (exp_add ..).symm

variable (K V) in
def Classes.logMassBounds : AddSubmonoid (Classes K V × ℝ) where
  carrier := {p | ∃ T : WeightedSamples K V,
    classOf T.partitions T.weight = p.1 ∧ LogMassLE T.weight p.2}
  zero_mem' := ⟨⟨⊤, (1 : Unit → K)⟩, rfl, by simp [LogMassLE, ValuedDomainWithHeight.height_one]⟩
  add_mem' := fun ⟨S, eq, hS⟩ ⟨T, eq', hT⟩ => ⟨S.kron T, congrArg₂ (· + ·) eq eq', hS.kron hT⟩

variable {a : Classes K V}

theorem push_mem_logMassBounds (ha : (a, h) ∈ Classes.logMassBounds K V) (f : V → W) :
    (.push f a, h) ∈ Classes.logMassBounds K W := by
  obtain ⟨T, rfl : _ = a, mass⟩ := ha
  exact ⟨⟨T.partitions.push f, T.weight⟩, rfl, mass⟩

theorem Classes.eventually_mem_logMassBounds (a : Classes K V) :
    ∀ᶠ h in .atTop, (a, h) ∈ logMassBounds K V :=
  a.exists_classOf_eq.elim fun T eq =>
    (tendsto_exp_atTop.eventually_ge_atTop _).mono fun _ => (⟨T, eq, ·⟩)

theorem Classes.exists_mem_logMassBounds (a : Classes K V) : ∃ h, (a, h) ∈ logMassBounds K V :=
  a.eventually_mem_logMassBounds.exists

theorem LogMassLE.height_dotProduct_le (hμ : LogMassLE μ h)
    (ha : (a, h') ∈ Classes.logMassBounds K V)
    {g : V → W} {κ R} (hR : R ∈ a.images g κ) : height (μ ⬝ᵥ R) ≤ exp (h + h') := by
  classical
  obtain ⟨T, rfl : _ = a, mass⟩ := ha
  obtain ⟨E, -, rfl⟩ := hR
  calc _ = height (∑ z with z ∈ E, (μ ⊠ T.weight) z) := by
        simp [dotProduct, sum_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ ∑ z with z ∈ E, height ((μ ⊠ T.weight) z) :=
        le_sum_of_subadditive _ (by simp) (map_add_le_add _) ..
    _ ≤ ∑ z, height ((μ ⊠ T.weight) z) := by grw [filter_subset]
    _ ≤ _ := hμ.kron mass

end Tensor
