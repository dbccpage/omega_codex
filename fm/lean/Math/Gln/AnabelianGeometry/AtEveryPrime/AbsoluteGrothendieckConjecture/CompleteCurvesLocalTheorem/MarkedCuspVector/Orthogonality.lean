import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.Orthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_orthogonal_weight_one_atEveryPrime (X : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {g : ℕ} {a b : Fin g → V}
    (hS : SurfSys p V g a b) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p X.ρ V 0)
    (h1 : ∀ ψ ∈ HomsOfWeight₂ p X.ρ V 1, intersectionFormCp p a b ψ φ = 0) : φ = 0 := by
  classical
  have hG := X.hyp.1
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p X.H0 X.F X.ρ X.g X.α X.β hG.2.1 hG.2.2.1 X.hyp.2.1 hG.2.2.2.2.1 X.hyp.2.2
  obtain ⟨H1, hH1, h10, hK1, hom⟩ := u0_h2_h2g_atEveryPrime p X.H0 X.F X.ρ hG Ph X.g gen pr ρt e hLS V hV g a b hS
  obtain ⟨H, hH, hH0, -, hsp⟩ := hG.2.2.2.2.2 V hV
  obtain ⟨H2, hH2, -, hE⟩ := hφ
  have h2 : ∀ ψ, isContinuousHomToCp p V ψ → intersectionFormCp p a b ψ φ = 0 := fun ψ hψ => by
    obtain ⟨n, c, χ, k, h3, h4⟩ := hsp ψ hψ
    rw [intersectionFormCp_sum_left p a b ψ φ c χ (congrFun h4)]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    by_cases hk : k i = 1
    · exact h1 _ ⟨H, hH, hH0, hk ▸ h3 i⟩
    · exact u0_h2_eigOrth p (diffQuotientLimitZero_holds_atEveryPrime hG.1) X.ρ hV hS hH1 h10 hK1 hom (H1 := H ⊓ H2) (hH.inter hH2)
        (UniformWeights.DemushkinWeights.eig_mono (h3 i) inf_le_left) (UniformWeights.DemushkinWeights.eig_mono hE inf_le_right) (by omega)
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  have ha : ∀ j i, π j (a i) = if Sum.inl i = j then 1 else 0 := fun j i => hπe j (.inl i)
  have hb : ∀ j i, π j (b i) = if Sum.inr i = j then 1 else 0 := fun j i => hπe j (.inr i)
  refine AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf V hV a b hS φ hE.1 (fun i => ?_) fun i => ?_
  · simpa [intersectionFormCp, ha, hb, apply_ite (rankOneBaseCp p).ι] using h2 _ (u0_h2_isHomC p (hπ (.inr i)))
  · simpa [intersectionFormCp, ha, hb, apply_ite (rankOneBaseCp p).ι] using h2 _ (u0_h2_isHomC p (hπ (.inl i)))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.MarkedCuspVector
