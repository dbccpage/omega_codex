import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.SecondCohomologyVanishing.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem secondCohomologyAnnihilation_holds : ST.secondCohomologyAnnihilation (p := p) := by
  intro 𝒦 _ E _ e he ψ hψ g c _ hg a σ hσ ha
  open scoped ArtinAllFields.EF.MC.Annihilation in
  by_cases h0 : a = 0
  · subst h0
    have z : ∀ x y, σ x y = 0 := fun x y => by simpa using ha x y
    exact ⟨fun _ => 0, .const 0, fun _ => Submodule.zero_mem _, fun x y => by simp [z]⟩
  · choose σ' hσ' using fun x y => Ideal.mem_span_singleton'.1 (ha x y)
    have hc : ArtinSoluble.IsCont (IntegralPowerSeries₄ E) fun q : 𝒦.fixingSubgroup × 𝒦.fixingSubgroup => σ' q.1 q.2 :=
      .of_injective (LinearMap.mulLeft (IntegralPowerSeries₄ E) a) (mul_right_injective₀ h0)
        (by simpa [mul_comm a, hσ'] using hσ.1)
    have hz : ∀ x y z, (ψ x : IntegralPowerSeries₄ E) * σ' y z - σ' (x * y) z + σ' x (y * z) - σ' x y = 0 := fun x y z => by
      have := hσ.2 x y z
      rw [← hσ', ← hσ', ← hσ', ← hσ'] at this
      exact mul_right_cancel₀ h0 (show _ * a = 0 * a by linear_combination this)
    obtain ⟨τ, cτ, hτ⟩ := FiniteModuleSecondCohomology.kills_one 𝒦 E e he ψ hψ g c hg σ' ⟨hc, hz⟩
    refine ⟨fun x => a * τ x, cτ.const_smul a, fun x => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a),
      fun x y => ?_⟩
    rw [← hσ']
    linear_combination a * hτ x y

end ArtinAllFieldsProofs.CrystallinePath
