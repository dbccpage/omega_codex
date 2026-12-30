import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.KernelStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem weight_one_hom_eq_sum_basis_atEveryPrime (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)}
    {m : ℕ} {x : Fin m → V → ℂ_[p]} {w : Fin m → ℤ} (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (hx : ∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i))
    (hsp : ∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x))
    (hli : LinearIndependent ℂ_[p] x) (φ : V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p ρ V 1) :
    ∃ c : Fin m → ℂ_[p], (∀ i, w i = 0 → c i = 0) ∧ φ = ∑ i, c i • x i := by
  obtain ⟨H', hH'o, -, hφe⟩ := hφ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp φ hφe.1)
  have hle : H ⊓ H' ≤ H := inf_le_left
  have hK2 := cl_keeps_mono p ρ hle hK
  have hH2o : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hH'o
  have hxw : ∀ j, WtA p (acW p ρ V) (H ⊓ H') (w j) (x j) := fun j =>
    weightVector_of_eigenvector p ρ (hle.trans hH0) hK2 (cl_eig_mono p ρ hle (hx j).2)
  have hφw : WtA p (acW p ρ V) (H ⊓ H') 1 (∑ i, c i • x i) := by
    rw [hc]; exact weightVector_of_eigenvector p ρ (hle.trans hH0) hK2 (cl_eig_mono p ρ inf_le_right hφe)
  exact ⟨c, fun i hi => weight_zero_coeff_eq_zero_of_weight_one_atEveryPrime p hT hp (acW p ρ V) hH2o x w hxw hli c hφw i hi, hc.symm⟩
variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem weightOne_commonKernel_stable_atEveryPrime (hF : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hAct : isJointlyContinuousAction p H0 F ρ) (hT : TateTwistNoInvariantsAtEveryPrime p) (hp : 2 ≤ p) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    {H : Subgroup (padicInertiaSubgroup p)} {m : ℕ} {x : Fin m → V → ℂ_[p]} {w : Fin m → ℤ}
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (hx : ∀ i, (w i = 0 ∨ w i = 1) ∧ isCyclotomicEigenHom p ρ V H (w i) (x i))
    (hsp : ∀ φ, isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x))
    (hli : LinearIndependent ℂ_[p] x) {G : Subgroup (padicInertiaSubgroup p)} (hGH : G ≤ H)
    (hKG : actionPreservesSubgroup p ρ G V) (σ : padicInertiaSubgroup p) (hσ : σ ∈ G) (a : Fin R → ℤ_[p])
    (ha : a ∈ cl_A p ρ b) : a ᵥ* abelianizationMatrix hb hKG σ ∈ cl_A p ρ b := by
  obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a
  have h0 : σ ∈ H0 := hH0 (hGH hσ)
  have e : padicAbelianization hb v ᵥ* abelianizationMatrix hb hKG σ = padicAbelianization hb (restrictedAutomorphism hKG ⟨σ, h0⟩ hσ v) := by
    funext j
    rw [padicAbelianization_restrictedAutomorphism hb hKG hAct ⟨σ, h0⟩ hσ v j]
    rfl
  rw [e, cl_A_ab p ρ hF hV hb]
  rw [cl_A_ab p ρ hF hV hb] at ha
  intro φ hφ
  obtain ⟨c, hc0, rfl⟩ := weight_one_hom_eq_sum_basis_atEveryPrime p ρ hT hp hHo hH0 hK hx hsp hli φ hφ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (hx i).1 with hw | hw
  · rw [hc0 i hw, zero_mul]
  · have hxi : x i ∈ HomsOfWeight₂ p ρ V 1 := ⟨H, hHo, hH0, by rw [← hw]; exact (hx i).2⟩
    have hm : ρ ⟨σ, h0⟩ (v : F) ∈ V := (hKG ⟨σ, h0⟩ hσ v).2 v.2
    have h3 := (hx i).2.2 ⟨σ, h0⟩ (hGH hσ) v hm
    rw [show restrictedAutomorphism hKG ⟨σ, h0⟩ hσ v = ⟨ρ ⟨σ, h0⟩ (v : F), hm⟩ from rfl, h3, ha _ hxi,
      cl_smul_zero, mul_zero, mul_zero]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
