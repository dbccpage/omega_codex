import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


theorem smoothCharacter_shift (χ θ' : Kˣ →ₜ* ℂ_[p]ˣ) (hθ' : IsLocallyConstant θ') (Φ : GL (Fin N) K → (triv N).End K ℂ_[p]) :
    tf F (triv N) s (χ * θ') Φ = tf F (triv N) s χ (fun k => ((θ' k.det)⁻¹ : ℂ_[p]ˣ).val • Φ k) := by
  have hw : integerWeights (χ * θ') = integerWeights χ := by
    funext σ
    unfold integerWeights
    congr 1
    refine ArtinSoluble.L.wt_congr ?_ σ
    filter_upwards [hθ'.eventually_eq 1] with u hu
    rw [ContinuousMonoidHom.mul_apply, hu, map_one, mul_one]
  have hsm : sm (χ * θ') = sm χ * θ' := by
    unfold sm
    rw [hw, mul_div_right_comm]
  unfold tf Model.tM
  rw [hw, hsm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  funext g
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
  field_simp

end ArtinAllFieldsProofs.CentralActionTwist
