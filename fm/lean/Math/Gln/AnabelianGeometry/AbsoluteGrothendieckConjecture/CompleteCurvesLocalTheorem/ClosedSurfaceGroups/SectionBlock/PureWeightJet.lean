import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.CorrectedOperatorEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch
  AbsoluteGrothendieck.W71.Js
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def thetaLinearEnd {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) : Module.End CC (Fin R → PowerSeries CC) where
  toFun := ThetaConnection T
  map_add' v w := funext fun r => by
    simp only [ThetaConnection, Pi.add_apply, map_add, Matrix.mulVec_add]
    ring
  map_smul' a v := funext fun r => by
    simp only [ThetaConnection, Pi.smul_apply, Derivation.map_smul, Matrix.mulVec_smul, smul_add, mul_smul_comm, RingHom.id_apply]

theorem semilinear_matrix_action_sub_sum {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} {ι : Type} [Fintype ι]
    (W : Matrix (Fin R) (Fin R) (PowerSeries CC)) (σ : CC →+* CC) (χ : CC) (lam : ι → CC)
    (x : ι → Fin R → PowerSeries CC) (n : Fin R → PowerSeries CC) :
    semilinearMatrixAction₃ W σ χ (n - ∑ t, lam t • x t) = semilinearMatrixAction₃ W σ χ n - ∑ t, σ (lam t) • semilinearMatrixAction₃ W σ χ (x t) := by
  funext r
  rw [← semilinearMatrixAction_sub, show ∑ t, lam t • x t = fun r => ∑ t, PowerSeries.C (lam t) * x t r from funext fun r => by
    simp only [Finset.sum_apply, Pi.smul_apply, PowerSeries.smul_eq_C_mul], semilinearMatrixAction_sum_C_mul]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, PowerSeries.smul_eq_C_mul]

theorem theta_eq_weight_smul_mod_stable_submodule (hp3 : 3 ≤ p) {d e R : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    (G : GaussField₂ p (d + 1)) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hio : A.io = G.io) (hres : GaussFieldAbelConverse.IsRes A res)
    (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) {β} (hβ : beta p G.io G.θ c = β)
    (hth : ∀ a, onZ G.io β (th p a) = es (β a)) (Z : Submodule (PowerSeries G.CC) (Fin R → PowerSeries G.CC))
    (hS : ∀ m ∈ S, (fun r => onZ G.io β (m r)) ∈ Z)
    (Φ : isometricAutFixing A.H → (Fin R → PowerSeries G.CC) → Fin R → PowerSeries G.CC)
    (hΦ : ∀ σ, Φ σ = semilinearMatrixAction₃ (fun r l => onZ G.io β (U (res σ) r l)) (σ.1 : G.CC →+* G.CC)
      (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))))
    (hZ0 : ∀ f ∈ Z, dd β δ f = 0) (hZ1 : ∀ f ∈ Z, ThetaConnection (T.map (onS G.io β)) f ∈ Z)
    (hZ2 : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → ∀ f ∈ Z, Φ σ f ∈ Z) (n : Fin R → PowerSeries G.CC) (hd : dd β δ n = 0)
    (w : ℕ) (hn : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → Φ σ n - G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w • n ∈ Z)
    (k : ℕ) : ThetaConnection (T.map (onS G.io β)) n - (w : G.CC) • n ∈ supJetKernel k Z := by
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨t, u, hLI⟩ := hSen.2.2.2.2.1
  obtain ⟨y, hy⟩ := galois_action_corrected_eigenvectors hHT hLI G.io G.θ (gaussField_theta_ne_zero₂ 0) hGal.2.2.2.2 hβ hth hS
  obtain ⟨Hz, m, L', x, wt, hHzo, hsp, hN, hE, hact⟩ := hy k
  have hNY : ∀ f ∈ supJetKernel k Z, rankOneBoundaryEnd β δ y f ∈ supJetKernel k Z := fun f hf =>
    map_mem_supJetKernel (rankOneBoundaryEnd β δ y) (fun f g r => by rw [map_sub]; rfl) (fun f hf r => by
      change seriesVanishesToOrder k (dd β δ f * y r)
      rw [mul_comm]
      exact vanishingCoeffs_mul_left _ (vanishingCoeffs_sum k _ _ fun l => mul_comm (f l) _ ▸ vanishingCoeffs_mul_left _ (hf l))) (fun f hf => by
      change dd β δ f • y ∈ Z
      rw [hZ0 f hf, zero_smul]
      exact Z.zero_mem) hf
  have hN0 : rankOneBoundaryEnd β δ y n = 0 := by
    change dd β δ n • y = 0
    rw [hd, zero_smul]
  obtain ⟨κ, _, b, la, hla, huniq⟩ := coeff_eq_mul_of_nilpotent_twist_mem _ _ hNY x hN hsp n (hN0 ▸ Submodule.zero_mem _)
  have hrel : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V ⊓ Hz → ∀ s,
      σ.1 (la s) * G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ wt (b s) =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w * la s := by
    intro σ hσ
    obtain ⟨a, a0, ha⟩ := hact _ hσ.2
    refine huniq _ _ a a0 ?_
    have e4 := ha (σ.1 : G.CC →+* G.CC) (fun a => by
      have := hres σ a
      rwa [hio] at this) fun j => σ.2.2 _ (y_mem_arithmeticForm_H A j)
    have e0 : _ ∈ supJetKernel k Z := Submodule.mem_sup_left (hn σ hσ.1)
    have z2 := hZ2 σ hσ.1
    rw [hΦ] at e0 z2
    have e2 := (congrArg (· ∈ supJetKernel k Z) (semilinear_matrix_action_sub_sum _ _ _ la (fun t => x (b t)) n)).mp
      (map_mem_supJetKernel _ (semilinearMatrixAction_sub _ _ _) (fun _ => seriesVanishesToOrder_semilinearMatrixAction _ _ _) z2 hla)
    convert sub_mem (sub_mem e0 e2) (Submodule.sum_mem _ fun s (_ : s ∈ Finset.univ) =>
      Submodule.smul_mem _ (σ.1 (la s)) (e4 (b s))) using 1
    simp only [smul_sub, Finset.sum_sub_distrib, mul_smul, RingHom.coe_coe]
    abel
  have hkill : ∀ s, wt (b s) ≠ w → la s = 0 := by
    intro s hs
    have hO : IsOpen ((V ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]; exact hV.inter hHzo
    refine ((GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ p G.CC (G.ext hL) A res hp3 hres).2.2 _ hO).1 ((wt (b s) : ℤ) - w) (la s)
      (sub_ne_zero.mpr (by exact_mod_cast hs)) fun σ hσ => ?_
    rw [ringHom_padicInt_units_zpow]
    have h1 := hrel σ hσ s
    have h0 : G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
      rw [← norm_ne_zero_iff, G.io_norm, norm_chi_eq_one]; exact one_ne_zero
    change G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ ((wt (b s) : ℤ) - w) * σ.1 (la s) = la s
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, mul_comm, h1,
      mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  have f1 : thetaLinearEnd (T.map (onS G.io β)) _ ∈ _ := map_mem_supJetKernel _ (Th_apply_sub_Th_apply _) (fun _ => Th_Z _) hZ1 hla
  have f2 : ∀ s, la s • (wt (b s) : G.CC) • x (b s) = (w : G.CC) • la s • x (b s) := fun s => by
    by_cases hs : wt (b s) = w
    · rw [hs, smul_comm]
    · rw [hkill s hs, zero_smul, zero_smul, smul_zero]
  convert sub_mem (add_mem (sub_mem f1 (hNY _ hla)) (Submodule.sum_mem _ fun s (_ : s ∈ Finset.univ) =>
    Submodule.smul_mem _ (la s) (hE (b s)))) (Submodule.smul_mem _ (w : G.CC) hla) using 1
  simp only [map_sub, map_sum, map_smul, hN0, smul_sub, Finset.sum_sub_distrib, f2, Finset.smul_sum]
  simp only [thetaLinearEnd, LinearMap.coe_mk, AddHom.coe_mk]
  abel

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
