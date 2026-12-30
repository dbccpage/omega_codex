import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}

theorem exists_radTr (κ : X.KroneckerData R) (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) (b : Bool) : ∃ tr, IsRadTr b tr ∧ Htpy R (-(deg K * (n + 2) * n : ℕ))
    (Sys.cap _ _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) ∘ facePushforward χ O b H (kernel κ _ _))
    (leviPushforward χ O H (kernel κ n n) ∘ trace X S O b tr _) := FaceKernel.main b κ h ch sm

end ArtinAllFields.Zeta.ZetaThetaLift
