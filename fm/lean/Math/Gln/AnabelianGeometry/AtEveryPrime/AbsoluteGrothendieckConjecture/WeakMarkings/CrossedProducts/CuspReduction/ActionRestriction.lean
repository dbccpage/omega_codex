import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.ActionRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.WeakMarkings.U.CuspReduction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X) (V : Subgroup X.F) {G3 : Subgroup (padicAbsGaloisGroup p)} (hG : G3 ≤ A.G1)
  (hk : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G3 → ∀ v ∈ V, A.ρ1 σ v ∈ V)
  (hc : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ G3 → (t : padicAbsGaloisGroup p) ∈ G3 → A.co s t ∈ V)

include hk hc in
theorem rho1_symm_mem_atEveryPrime (s : A.G1) (hs : (s : padicAbsGaloisGroup p) ∈ G3) (v : X.F) (hv : v ∈ V) : (A.ρ1 s).symm v ∈ V := by
  have hs' : ((s⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ G3 := G3.inv_mem hs
  have h1 : (A.ρ1 s).symm v = A.ρ1 s⁻¹ ((A.co s s⁻¹)⁻¹ * v * A.co s s⁻¹) := by
    rw [MulEquiv.symm_apply_eq, A.ρ_ρ_inv]
    group
  rw [h1]
  exact hk _ hs' _ (V.mul_mem (V.mul_mem (V.inv_mem (hc _ _ hs hs')) hv) (hc _ _ hs hs'))

def restrictedAction₂AtEveryPrime (σ : G3) : MulAut V where
  toFun v := ⟨A.ρ1 (Subgroup.inclusion hG σ) v, hk _ σ.2 _ v.2⟩
  invFun v := ⟨(A.ρ1 (Subgroup.inclusion hG σ)).symm v, rho1_symm_mem_atEveryPrime A V hk hc _ σ.2 _ v.2⟩
  left_inv _ := Subtype.ext (MulEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (MulEquiv.apply_symm_apply _ _)
  map_mul' v w := Subtype.ext (map_mul (A.ρ1 (Subgroup.inclusion hG σ)) (v : X.F) (w : X.F))

theorem coe_restrictedAction_atEveryPrime (σ : G3) (v : V) :
    ((restrictedAction₂AtEveryPrime A V hG hk hc σ v : V) : X.F) = A.ρ1 (Subgroup.inclusion hG σ) v := rfl

def restrictedFactorSystemAtEveryPrime (s t : G3) : V := ⟨A.co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t), hc _ _ s.2 t.2⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CuspReduction
