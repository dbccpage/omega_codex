import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.MaximalProPExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lineGroup_puncturedLineGroupQuotient : PuncturedLineGroupQuotient p := by
  intro G1 F _ _ _ _ _ _ F' _ _ _ _ _ _ ρ1 ρ1' n n' x x' d d' π π' ε ε' hG hρ hρ' hL hL' hd
  obtain ⟨⟨-, c1, s1, k1, -⟩, l1⟩ := hL
  obtain ⟨⟨-, c2, s2, k2, -⟩, l2⟩ := hL'
  have hker : π'.ker ≤ π.ker := fun γ hγ => (k1 γ).2 (inM_of_subset hd ((k2 γ).1 hγ))
  let q : F' →* F := π'.liftOfSurjective s2 ⟨π, hker⟩
  have hq : ∀ γ, q (π' γ) = π γ := fun γ => π'.liftOfRightInverse_comp_apply _ _ _ γ
  have hqc : Continuous q := by
    rw [(c2.isClosedMap.isQuotientMap c2 s2).continuous_iff]
    exact (funext hq : q ∘ π' = π) ▸ c1
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨γ, rfl⟩ := s1 y
    exact ⟨π' γ, hq γ⟩
  have hu : ∀ σ : G1, ∃ u : F, ∀ y : F', q (ρ1' σ y) = u * ρ1 σ (q y) * u⁻¹ := fun σ => by
    obtain ⟨T, t1, t2, t3⟩ := (l1 σ).2
    obtain ⟨T', t1', t2', t3'⟩ := (l2 σ).2
    have hT : isConstantsLift T σ := ⟨t1, t2⟩
    have hT' : isConstantsLift T' σ := ⟨t1', t2'⟩
    have h1 : isConstantsLift (T.symm.trans T') 1 := by simpa using Lift_trans (isConstantsLift_symm hT) hT'
    refine ⟨π (geometricElementOfIdentityLift h1), fun y => ?_⟩
    obtain ⟨γ, rfl⟩ := s2 y
    rw [← t3' γ _ (conj_spec hT' γ), hq, hq, ← t3 γ _ (conj_spec hT γ), eq_mul_inv_iff_mul_eq, ← map_mul,
      ← map_mul]
    refine congrArg π (AlgEquiv.ext fun z => ?_)
    change T' (γ (T'.symm (T' (T.symm z)))) = T' (T.symm (T (γ (T.symm z))))
    rw [T'.symm_apply_apply, T.symm_apply_apply]
  exact ⟨q, hqc, hqs, hq, hu, fun U hU => exists_open_subgroup_eq_conj_by_small_of_eq_conj G1 ρ1 ρ1' q hG hρ hρ' hqc hqs hu U hU⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
