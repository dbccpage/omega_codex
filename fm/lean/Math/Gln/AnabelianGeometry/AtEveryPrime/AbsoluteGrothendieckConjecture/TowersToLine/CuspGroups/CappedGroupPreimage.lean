import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.CappedGroupPreimage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

theorem cap_map_one_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) : π 1 = 1 := by
  have := hc.2.2.2.1 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem cap_map_inv_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {u : X.F} (hu : u ∈ U) : π u⁻¹ = (π u)⁻¹ := by
  have := hc.2.2.2.1 u hu u⁻¹ (U.inv_mem hu)
  rw [mul_inv_cancel, cap_map_one_atEveryPrime hc] at this
  exact eq_inv_of_mul_eq_one_right this.symm

def capPreimageAtEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (V' : Subgroup Y.F) : Subgroup X.F where
  carrier := {v | v ∈ U ∧ π v ∈ V'}
  mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by
    show π (a * b) ∈ V'
    rw [hc.2.2.2.1 _ ha.1 _ hb.1]; exact V'.mul_mem ha.2 hb.2⟩
  one_mem' := ⟨U.one_mem, by show π 1 ∈ V'; rw [cap_map_one_atEveryPrime hc]; exact V'.one_mem⟩
  inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
    show π a⁻¹ ∈ V'
    rw [cap_map_inv_atEveryPrime hc ha.1]; exact V'.inv_mem ha.2⟩

theorem mem_capPreimage_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (V' : Subgroup Y.F) (v : X.F) :
    v ∈ capPreimageAtEveryPrime hc V' ↔ v ∈ U ∧ π v ∈ V' := Iff.rfl

theorem cap_map_action_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (σ : X.H0) (σ' : Y.H0) (he : (σ : padicInertiaSubgroup p) = σ')
    {u : X.F} (hu : u ∈ U) : X.ρ σ u ∈ U ∧ π (X.ρ σ u) = Y.ρ σ' (π u) := by
  let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
  let g' : A'.G1 := ⟨((σ' : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A'.mem σ').1 σ'.2⟩
  have h1 : A.ρ1 g = X.ρ σ := A.res σ g rfl
  have h2 : A'.ρ1 g' = Y.ρ σ' := A'.res σ' g' rfl
  have := hc.2.2.2.2.2.2.2.2.2 g g' (by simp [g, g', he]) u hu
  rw [h1, h2] at this
  exact this

theorem action_inv_apply_action₂_atEveryPrime (X : CtxAtEveryPrime p) (σ : X.H0) (u : X.F) : X.ρ σ⁻¹ (X.ρ σ u) = u := by
  rw [map_inv]
  exact (X.ρ σ).symm_apply_apply u

end

end

end AbsoluteGrothendieck.TowerFormsPoints.CU
