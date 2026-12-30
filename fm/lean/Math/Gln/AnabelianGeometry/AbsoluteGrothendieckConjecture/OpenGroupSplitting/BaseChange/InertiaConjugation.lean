import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ps_K0_map (τ : padicAbsGaloisGroup p) {a : PadicAlgCl p} (ha : a ∈ maxUnramified p) : τ a ∈ maxUnramified p := by
  have h : (maxUnramified p).map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) ≤ maxUnramified p := by
    unfold maxUnramified
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, ⟨m, hm, hpm, hb⟩, rfl⟩
    exact ⟨m, hm, hpm, by rw [← map_pow, hb, map_one]⟩
  exact h ⟨a, ha, rfl⟩

theorem ps_H_conj (g : padicAbsGaloisGroup p) {σ : padicAbsGaloisGroup p} (hσ : σ ∈ padicInertiaSubgroup p) :
    g * σ * g⁻¹ ∈ padicInertiaSubgroup p := by
  rw [padicInertiaSubgroup, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  have h1 := hσ (g⁻¹ x) (ps_K0_map p g⁻¹ hx)
  show g (σ (g⁻¹ x)) = x
  rw [h1, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

instance ps_H_normal : (padicInertiaSubgroup p).Normal := ⟨fun n hn g => ps_H_conj p g hn⟩

theorem conjugationExists_inertia : ConjugationExists p := by
  intro σ0
  refine ⟨MulAut.conjNormal σ0, fun τ => ?_⟩
  rw [MulAut.conjNormal_apply]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
