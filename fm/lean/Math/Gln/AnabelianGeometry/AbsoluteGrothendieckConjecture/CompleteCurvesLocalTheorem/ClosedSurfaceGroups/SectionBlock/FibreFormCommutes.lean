import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.PureWeightJet
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.SaturationKernel

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch
  AbsoluteGrothendieck.W71.Js PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantCoeffForm_semilinear_action {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} (a : Fin R → CC)
    (W : Fin R → Fin R → PowerSeries CC) (σ : CC →+* CC) (χ : CC)
    (h : ∀ l, constantCoeffForm₂ a (fun r => W r l) = χ * σ (a l)) (v : Fin R → PowerSeries CC) :
    constantCoeffForm₂ a (semilinearMatrixAction₃ W σ χ v) = χ * σ (constantCoeffForm₂ a v) := by
  rw [show semilinearMatrixAction₃ W σ χ v = ∑ i, rescaleMapHom σ χ (v i) • fun r => W r i from funext fun r => by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _, map_sum, constantCoeffForm_apply₂ a v, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [constantCoeffForm_smul₂, h, map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, A_coeff]
  ring

theorem constantCoeffForm_theta_of_weight_one (hp3 : 3 ≤ p) {d e R : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    (G : GaussField₂ p (d + 1)) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hio : A.io = G.io) (hres : GaussFieldAbelConverse.IsRes A res)
    (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) {β} (hβ : beta p G.io G.θ c = β)
    (hth : ∀ a, onZ G.io β (th p a) = es (β a)) (Z : Submodule (PowerSeries G.CC) (Fin R → PowerSeries G.CC))
    (hS : ∀ m ∈ S, (fun r => onZ G.io β (m r)) ∈ Z) (hZ1 : ∀ f ∈ Z, ThetaConnection (T.map (onS G.io β)) f ∈ Z)
    (a : Fin R → G.CC) (ha : ∀ f ∈ Z, constantCoeffForm₂ a f = 0)
    (hU : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → ∀ l, constantCoeffForm₂ a (fun r => onZ G.io β (U (res σ) r l)) =
      G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 (a l)) (v : Fin R → PowerSeries G.CC) :
    constantCoeffForm₂ a (ThetaConnection (T.map (onS G.io β)) v) = constantCoeffForm₂ a v := by
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨t, u, hLI⟩ := hSen.2.2.2.2.1
  obtain ⟨y, hy⟩ := galois_action_corrected_eigenvectors hHT hLI G.io G.θ (gaussField_theta_ne_zero₂ 0) hGal.2.2.2.2 hβ hth hS
  obtain ⟨Hz, m, L', x, wt, hHzo, hsp, hN, hE, hact⟩ := hy 0
  have hY : ∀ f ∈ supJetKernel 0 Z, constantCoeffForm₂ a f = 0 := fun f hf => by
    obtain ⟨z, hz, e⟩ := mem_supJetKernel_iff.1 hf
    rw [← ha z hz, ← sub_eq_zero, ← map_sub, constantCoeffForm_apply₂]
    exact Finset.sum_eq_zero fun r _ => by
      rw [← coeff_zero_eq_constantCoeff_apply, Pi.sub_apply, e r 0 le_rfl, zero_mul]
  have hN0 : ∀ f, constantCoeffForm₂ a (rankOneBoundaryEnd β δ y f) = 0 := fun f => by
    change constantCoeffForm₂ a (dd β δ f • y) = 0
    simp [constantCoeffForm_smul₂, dd, eigensection_constantCoeff_es]
  have hx : ∀ l, wt l ≠ 1 → constantCoeffForm₂ a (x l) = 0 := fun l hl => by
    rcases L' with _ | L'
    · exact hY _ (hN l)
    have hO : IsOpen ((V ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]; exact hV.inter hHzo
    refine ((GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ p G.CC (G.ext hL) A res hp3 hres).2.2 _ hO).1 (1 - (wt l : ℤ)) _
      (sub_ne_zero.mpr (by exact_mod_cast hl.symm)) fun σ hσ => ?_
    rw [ringHom_padicInt_units_zpow]
    obtain ⟨b, b0, hb⟩ := hact _ hσ.2
    have e4 := hY _ (hb (σ.1 : G.CC →+* G.CC) (fun a => by
      have := hres σ a
      rwa [hio] at this) (fun j => σ.2.2 _ (y_mem_arithmeticForm_H A j)) l)
    have h0 : G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
      rw [← norm_ne_zero_iff, G.io_norm, norm_chi_eq_one]; exact one_ne_zero
    have e5 := hU σ hσ.1
    change G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ (1 - (wt l : ℤ)) * σ.1 (constantCoeffForm₂ a (x l)) = constantCoeffForm₂ a (x l)
    set χ := G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    have e6 := constantCoeffForm_semilinear_action a (fun r l => onZ G.io β (U (res σ) r l)) (σ.1 : G.CC →+* G.CC) χ e5 (x l)
    rw [map_sub, e6, Finset.sum_range_succ', b0] at e4
    simp only [map_smul, map_add, map_sum, pow_succ', Module.End.mul_apply, hN0, mul_zero, Finset.sum_const_zero,
      zero_add, pow_zero, one_smul, Module.End.one_apply, smul_eq_mul, sub_eq_zero, RingHom.coe_coe] at e4
    rw [zpow_sub₀ h0, zpow_natCast, zpow_one, div_mul_eq_mul_div, e4, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  have h1 : supJetKernel 0 Z ⊔ Submodule.span G.CC (Set.range x) ≤
      LinearMap.eqLocus (constantCoeffForm₂ a ∘ₗ thetaLinearEnd (T.map (onS G.io β))) (constantCoeffForm₂ a) := by
    refine sup_le (fun f hf => ?_) (Submodule.span_le.2 ?_)
    · exact (hY _ (map_mem_supJetKernel _ (Th_apply_sub_Th_apply _) (fun _ => Th_Z _) hZ1 hf)).trans (hY f hf).symm
    rintro _ ⟨l, rfl⟩
    have h2 := hY _ (hE l)
    rw [map_sub, map_sub, hN0, sub_zero, map_smul, sub_eq_zero] at h2
    refine h2.trans ?_
    by_cases hl : wt l = 1
    · rw [hl, Nat.cast_one, one_smul]
    · rw [hx l hl, smul_zero]
  exact h1 (hsp.ge Submodule.mem_top)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
