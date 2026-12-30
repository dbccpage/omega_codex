import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.Truncations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.IndependentSubfamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisSpanningFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ClassStabiliser

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vectorJetTruncation_sum_C_mul {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} {ι : Type} [Fintype ι] (k : ℕ)
    (lam : ι → CC) (Y : ι → Fin R → PowerSeries CC) :
    vectorJetTruncation k (fun r => ∑ t, PowerSeries.C (lam t) * Y t r) = ∑ t, lam t • vectorJetTruncation k (Y t) := by
  have e : (fun r => ∑ t, PowerSeries.C (lam t) * Y t r) = ∑ t, lam t • Y t := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, PowerSeries.smul_eq_C_mul]
  rw [e, map_sum]
  simp only [map_smul]

theorem Th_sum_C_mul {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} {ι : Type} [Fintype ι]
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (lam : ι → CC) (Y : ι → Fin R → PowerSeries CC) :
    ThetaConnection T (fun r => ∑ t, PowerSeries.C (lam t) * Y t r) = fun r => ∑ t, PowerSeries.C (lam t) * ThetaConnection T (Y t) r := by
  have e : (fun r => ∑ t, PowerSeries.C (lam t) * Y t r) =
      ∑ t, (PowerSeries.C (lam t) : PowerSeries CC) • Y t := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, thetaOperator_sum]
  funext r
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [thetaOperator_smul₂, PowerSeries.derivative_C, mul_zero, zero_mul, zero_add]

theorem ringHom_padicInt_units_zpow {CC : Type} [Field CC] (f : ℤ_[p] →+* CC) (a : ℤ_[p]ˣ) (m : ℤ) :
    f ((a ^ m : ℤ_[p]ˣ) : ℤ_[p]) = f (a : ℤ_[p]) ^ m := by
  have e := congrArg (Units.val : CCˣ → CC) (map_zpow (Units.map (f : ℤ_[p] →* CC)) a m)
  rw [Units.val_zpow_eq_zpow_val] at e
  exact e

theorem y_mem_arithmeticForm_H {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
    [IsAlgClosed CC] {S : gaussFieldSetting p CC} (A : GaussFieldAbelConverse.GaussFieldArithmeticForm S) (j : Fin S.g) : S.y j ∈ A.H := by
  rw [A.H_eq]
  refine Subfield.subset_closure (Or.inl ?_)
  rw [A.H0_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem pure_weight_jets_on_sigma_of_axFixedFields (hAx : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) : ThetaEigenvaluePureWeightOnSigma p := by
  intro hp3 d e R act c up U T hB G L x0 F hL A res hio hres V n w hV hn r
  ext k
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := id hB
  obtain ⟨t, u, hLI⟩ := hSen.2.2.2.2.1
  obtain ⟨Hz, N, M, wt, hHzo, hHzG, hact, hE, hsp⟩ := galois_exists_pure_weight_family_spanning_jets hp3 hB k
  obtain ⟨κ, _, b, lam, hlam, huniq⟩ := exists_subfamily_unique_coefficients _ _
    (mem_span_vectorJetTruncation_onS hHT hLI G.io G.θ (gaussField_theta_ne_zero₂ 0) M hsp (vectorJetTruncation k n))
  have hn' : vectorJetTruncation k n =
      vectorJetTruncation k (fun r => ∑ s, PowerSeries.C (lam s) * onS G.io (beta p G.io G.θ c) (M (b s) r)) := by
    rw [vectorJetTruncation_sum_C_mul k lam (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)), hlam]
  have hrel : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V ⊓ Hz → ∀ s,
      σ.1 (lam s) * G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ wt (b s) =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w * lam s := by
    intro σ hσ
    refine huniq _ _ ?_
    have hσio : ∀ a, (σ.1 : G.CC →+* G.CC) (G.io a) = G.io ((res σ : padicInertiaSubgroup p) • a) := fun a => by
      have := hres σ a
      rwa [hio] at this
    have hσθ : ∀ j, (σ.1 : G.CC →+* G.CC) (G.θ j) = G.θ j := fun j => σ.2.2 _ (y_mem_arithmeticForm_H A j)
    set W : Matrix (Fin R) (Fin R) (PowerSeries G.CC) :=
      fun r l => onZ G.io (beta p G.io G.θ c) (U (res σ) r l) with hW
    set χ := G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) with hχ
    have e1 : semilinearMatrixAction₃ W (σ.1 : G.CC →+* G.CC) χ n = χ ^ w • n := by
      funext r
      rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul]
      exact hn σ hσ.1 r
    have e2 : vectorJetTruncation k (semilinearMatrixAction₃ W (σ.1 : G.CC →+* G.CC) χ n) = vectorJetTruncation k (semilinearMatrixAction₃ W (σ.1 : G.CC →+* G.CC) χ
        (fun r => ∑ s, PowerSeries.C (lam s) * onS G.io (beta p G.io G.θ c) (M (b s) r))) :=
      vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by
        rw [semilinearMatrixAction_sub]
        exact seriesVanishesToOrder_semilinearMatrixAction _ _ _ (fun r => vanishingCoeffs_sub_of_truncation_eq hn' r) r
    have e3 := funext (semilinearMatrixAction_sum_C_mul W (σ.1 : G.CC →+* G.CC) χ lam
      (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)))
    rw [e1, map_smul] at e2
    rw [e2]
    refine Eq.trans ?_ (congrArg (vectorJetTruncation k) e3).symm
    rw [vectorJetTruncation_sum_C_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e4 := Phi_eig hHT U G.io G.θ (σ.1 : G.CC →+* G.CC) (res σ) (hHzG hσ.2) hσio hσθ (M (b s)) _
      (hact _ hσ.2 (b s))
    rw [map_pow] at e4
    rw [mul_smul]
    exact congrArg (fun z => σ.1 (lam s) • z) e4.symm
  have hkill : ∀ s, (wt (b s) : ℤ) ≠ w → lam s = 0 := by
    intro s hs
    have hO : IsOpen ((V ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]; exact hV.inter hHzo
    refine ((hAx p G.CC (G.ext hL) A res hp3 hres).2.2 _ hO).1 ((wt (b s) : ℤ) - w) (lam s)
      (sub_ne_zero.mpr hs) fun σ hσ => ?_
    rw [ringHom_padicInt_units_zpow]
    have h1 := hrel σ hσ s
    have h0 : G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
      rw [← norm_ne_zero_iff, G.io_norm, norm_chi_eq_one]; exact one_ne_zero
    change G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ ((wt (b s) : ℤ) - w) * σ.1 (lam s) = lam s
    rw [zpow_sub₀ h0, zpow_natCast, div_mul_eq_mul_div, mul_comm, h1, mul_div_cancel_left₀ _ (zpow_ne_zero _ h0)]
  have f1 : vectorJetTruncation k (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n) =
      vectorJetTruncation k (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c)))
        (fun r => ∑ s, PowerSeries.C (lam s) * onS G.io (beta p G.io G.θ c) (M (b s) r))) :=
    vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by
      rw [Th_apply_sub_Th_apply]
      exact Th_Z _ (fun r => vanishingCoeffs_sub_of_truncation_eq hn' r) r
  have f2 : vectorJetTruncation k (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n) = (w : G.CC) • vectorJetTruncation k n := by
    rw [f1, Th_sum_C_mul _ lam (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)), vectorJetTruncation_sum_C_mul, ← hlam,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Th_eig hHT hLI T G.io G.θ (M (b s)) _ (hE t u hLI (b s)), smul_smul, smul_smul, map_natCast]
    by_cases hs : (wt (b s) : ℤ) = w
    · rw [← hs, Int.cast_natCast, mul_comm]
    · rw [hkill s hs, mul_zero, zero_mul]
  have f3 := congrFun f2 (r, Fin.last k)
  rw [← map_intCast (PowerSeries.C (R := G.CC)) w, PowerSeries.coeff_C_mul]
  exact f3

end
end AbsoluteGrothendieck.W71.Js
