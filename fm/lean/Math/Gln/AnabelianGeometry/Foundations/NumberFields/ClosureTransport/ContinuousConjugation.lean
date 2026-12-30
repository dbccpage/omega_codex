import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.RationalClosureTransport

theorem vlt {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · have h0 : A.valuation x ≠ 0 := by simpa using hx
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr h0)]
    simp [hx, not_le]

theorem vlt_comap {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K ≃+* L) (x : K) :
    (A.comap (f : K →+* L)).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [vlt, vlt, ValuationSubring.mem_comap]
  simp

theorem autCongr_cont {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) : Continuous (AlgEquiv.autCongr e) := by
  apply continuous_of_continuousAt_one (AlgEquiv.autCongr e).toMonoidHom
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs ⊢
  obtain ⟨E, hE, hs⟩ := hs
  refine ⟨E.map e.symm.toAlgHom, ?_, ?_⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap E e.symm.toAlgHom).toLinearEquiv
  · intro σ hσ
    apply hs
    intro x
    have := hσ ⟨e.symm x.1, ⟨x.1, x.2, rfl⟩⟩
    change σ (e.symm x.1) = e.symm x.1 at this
    show e (σ (e.symm x.1)) = x.1
    rw [this, AlgEquiv.apply_symm_apply]

end PadicSections.G.RationalClosureTransport
