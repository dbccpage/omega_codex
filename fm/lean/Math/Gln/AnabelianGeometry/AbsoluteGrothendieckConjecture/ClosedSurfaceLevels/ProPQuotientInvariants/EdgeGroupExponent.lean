import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.CyclotomicCharacter

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nu_chi (hE : FirstAuxiliaryStatement p) : CyclotomicCharacterLaws p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA
  obtain ⟨hΓ, hπ, hs, -, -, -, ⟨U, hU, hH⟩, -⟩ := id hA
  obtain ⟨σ, hσ⟩ := JacobiSumWeightsMetabelianRigidity.B.exists_cyclotomic_eq_one_add_p (p := p)
  have : Finite (padicAbsGaloisGroup p ⧸ (U ⊓ Γ)) := (U ⊓ Γ).quotient_finite_of_isOpen (hU.inter hΓ)
  obtain ⟨i, i1, -, i2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (U ⊓ Γ).index_ne_zero_of_finite (σ : padicAbsGaloisGroup p)
  obtain ⟨s0, h0⟩ := hs ⟨_, i2.2⟩
  have h1 : (π s0 : padicAbsGaloisGroup p) = (σ : padicAbsGaloisGroup p) ^ i := congrArg Subtype.val h0
  refine ⟨U.comap (Γ.subtype.comp π), s0, hU.preimage (continuous_subtype_val.comp hπ), fun e he => ?_, ?_,
    fun j hj h => ?_, fun e he => hE hp Γ E π g n α β x hA e _ (hH e he)⟩
  · change (π e : padicAbsGaloisGroup p) ∈ U
    rw [show π e = 1 from he]; exact U.one_mem
  · change (π s0 : padicAbsGaloisGroup p) ∈ U
    rw [h1]; exact i2.1
  · rw [chE, h1, map_pow, Units.val_pow_eq_pow_val,
      show ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) = 1 + p from hσ, ← pow_mul] at h
    have h' : (((1 + p) ^ (i * j) : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by push_cast; exact h
    have h2 := (Fact.out : p.Prime).two_le
    have h3 := Nat.one_lt_pow (Nat.mul_pos i1 hj).ne' (show 1 < 1 + p by omega)
    exact h3.ne' (Nat.cast_injective h')

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
