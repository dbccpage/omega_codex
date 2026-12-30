import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem isChr_inv_mul_self {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ)
    {v : F} (hv : v ∈ V) : ψ v⁻¹ * ψ v = 1 := by
  rw [← hψ.2.2 _ (V.inv_mem hv) _ hv, inv_mul_cancel, hψ.2.1]

def characterToUnitsHom (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ) : V →* ℂ_[p]ˣ where
  toFun v := ⟨ψ v, ψ (v : F)⁻¹, by rw [mul_comm]; exact isChr_inv_mul_self hψ v.2,
    isChr_inv_mul_self hψ v.2⟩
  map_one' := Units.ext (by simpa using hψ.2.1)
  map_mul' x y := Units.ext (by simpa using hψ.2.2 _ x.2 _ y.2)

theorem characterToUnitsHom_val {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ) (v : V) :
    ((characterToUnitsHom V ψ hψ v : ℂ_[p]ˣ) : ℂ_[p]) = ψ v := rfl

theorem characterToUnitsHom_lc {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ) :
    IsLocallyConstant (characterToUnitsHom V ψ hψ) :=
  IsLocallyConstant.desc _ (Units.val : ℂ_[p]ˣ → ℂ_[p])
    (ψ.isLocallyConstant.comp_continuous continuous_subtype_val) Units.val_injective

theorem characterToUnitsHom_pow {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ) (n : ℕ)
    (hn : ∀ x ∈ V, ψ x ^ p ^ n = 1) (v : V) : characterToUnitsHom V ψ hψ v ^ (p ^ n) = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, characterToUnitsHom_val, Units.val_one]; exact hn _ v.2)

theorem characterToUnitsHom_isChar {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ) (n : ℕ)
    (hn : ∀ x ∈ V, ψ x ^ p ^ n = 1) : IsPPowerOrderChar p V (characterToUnitsHom V ψ hψ) :=
  ⟨characterToUnitsHom_lc hψ, n, characterToUnitsHom_pow hψ n hn⟩

theorem inv_isChr {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ)
    (ψ' : LocallyConstant F ℂ_[p]) (h : ∀ x, ψ' x = ψ x⁻¹) : IsChr p V ψ' := by
  refine ⟨fun x hx => ?_, ?_, fun x hx y hy => ?_⟩
  · rw [h]
    exact hψ.1 _ fun h' => hx (by simpa using V.inv_mem h')
  · rw [h, inv_one, hψ.2.1]
  · rw [h, h, h, mul_inv_rev, hψ.2.2 _ (V.inv_mem hy) _ (V.inv_mem hx), mul_comm]

theorem apply_eq_characterToUnitsHom_inv {V : Subgroup F} {ψ : LocallyConstant F ℂ_[p]} (hψ : IsChr p V ψ)
    (ψ' : LocallyConstant F ℂ_[p]) (h : ∀ x, ψ' x = ψ x⁻¹) (v : V) :
    ψ' v = (((characterToUnitsHom V ψ hψ v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) := by
  rw [h]
  rfl

end
end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
