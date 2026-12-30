import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusElement.ConjugateRootOfUnity
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem exists_aut_rootOfUnity_eq_pow (hG0 : PadicSections.G.SectionDatumSenTheory.G0) {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (e : ℕ)
    (hk : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖c ^ l ^ e - c‖ < 1) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (θ : ℂ_[l])
    (hθ : IsPrimitiveRoot θ N) : ∃ g : Au l, IsIsometryFixingField k g ∧ ∀ ζ : ℂ_[l], ζ ^ N = 1 → g ζ = ζ ^ l ^ e := by
  have hXm : (X ^ N - 1 : k.1[X]).Monic := by simpa using monic_X_pow_sub_C (1 : k.1) hN.ne'
  have hint : IsIntegral k.1 θ := ⟨X ^ N - 1, hXm, by simp [hθ.pow_eq_one]⟩
  have hroot : θ ^ l ^ e ∈ (minpoly k.1 θ).aroots ℂ_[l] :=
    mem_aroots.mpr ⟨minpoly.ne_zero hint, aeval_pow_minpoly_rootOfUnity_eq_zero k.1 e hk N hN hlN θ hθ.pow_eq_one⟩
  let f0 : IntermediateField.adjoin k.1 {θ} →ₐ[k.1] ℂ_[l] := (algHomAdjoinIntegralEquiv k.1 hint).symm ⟨_, hroot⟩
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have h1 : FiniteDimensional k.1 (IntermediateField.adjoin k.1 {θ}) := adjoin.finiteDimensional hint
  have h2 : FiniteDimensional ℚ_[l] (IntermediateField.adjoin k.1 {θ}) := FiniteDimensional.trans ℚ_[l] k.1 _
  have halg : Algebra.IsAlgebraic ℚ_[l] ((IntermediateField.adjoin k.1 {θ}).restrictScalars ℚ_[l]) :=
    by
      have : FiniteDimensional ℚ_[l] ((IntermediateField.adjoin k.1 {θ}).restrictScalars ℚ_[l]) := h2
      exact Algebra.IsAlgebraic.of_finite ℚ_[l] _
  obtain ⟨g, hgi, hg⟩ := (hG0 l).2.1 ((IntermediateField.adjoin k.1 {θ}).restrictScalars ℚ_[l]) (f0.restrictScalars ℚ_[l]) halg
  have hgθ : g θ = θ ^ l ^ e := by
    have := hg ⟨θ, mem_adjoin_simple_self k.1 θ⟩
    rw [this]
    show f0 (AdjoinSimple.gen k.1 θ) = _
    rw [algHomAdjoinIntegralEquiv_symm_apply_gen]
  have hgk : ∀ c ∈ k.1, g c = c := by
    intro c hc
    have hmem : c ∈ IntermediateField.adjoin k.1 {θ} := IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : k.1)
    have := hg ⟨c, hmem⟩
    rw [this]
    show f0 ⟨c, hmem⟩ = c
    have e1 : (⟨c, hmem⟩ : IntermediateField.adjoin k.1 {θ}) = algebraMap k.1 (IntermediateField.adjoin k.1 {θ}) ⟨c, hc⟩ := rfl
    rw [e1, AlgHom.commutes]
    rfl
  refine ⟨g, ⟨hgi, hgk⟩, fun ζ hζ => ?_⟩
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a, -, rfl⟩ := hθ.eq_pow_of_pow_eq_one hζ
  rw [map_pow, hgθ, ← pow_mul, ← pow_mul, mul_comm]
end PadicSections.G.LocalCurveModels
