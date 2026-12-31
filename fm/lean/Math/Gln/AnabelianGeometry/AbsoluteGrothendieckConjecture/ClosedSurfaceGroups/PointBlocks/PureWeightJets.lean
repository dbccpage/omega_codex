import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.SaturationKernelMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mkQ_truncation_map_congr {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} (k : ℕ)
    (Z : Submodule CC (Fin R → PowerSeries CC)) (F : (Fin R → PowerSeries CC) → Fin R → PowerSeries CC)
    (h1 : ∀ f g r, F f r - F g r = F (f - g) r) (h2 : ∀ f, (∀ r, seriesVanishesToOrder k (f r)) → ∀ r, seriesVanishesToOrder k (F f r))
    (h3 : ∀ f ∈ Z, F f ∈ Z) {f g : Fin R → PowerSeries CC}
    (e : (Z.map (vectorJetTruncation k)).mkQ (vectorJetTruncation k f) = (Z.map (vectorJetTruncation k)).mkQ (vectorJetTruncation k g)) :
    (Z.map (vectorJetTruncation k)).mkQ (vectorJetTruncation k (F f)) = (Z.map (vectorJetTruncation k)).mkQ (vectorJetTruncation k (F g)) := by
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub] at e ⊢
  obtain ⟨z, hz, e⟩ := e
  refine ⟨F z, h3 z hz, ?_⟩
  rw [show F f - F g = F (f - g) from funext (h1 f g)]
  exact vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by
    rw [h1]
    exact h2 _ (fun r => vanishingCoeffs_sub_of_truncation_eq e r) r

theorem theta_sub_weight_smul_mem_of_pure_weight (hp3 : 3 ≤ p) {d e R : ℕ} {act c up U T} (hB : Bare p d e R act c up U T)
    (G : GaussField₂ p (d + 1)) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hio : A.io = G.io) (hres : GaussFieldAbelConverse.IsRes A res)
    (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) (Z : Submodule G.CC (Fin R → PowerSeries G.CC))
    (Φ : isometricAutFixing A.H → (Fin R → PowerSeries G.CC) → Fin R → PowerSeries G.CC)
    (hΦ : ∀ σ, Φ σ = semilinearMatrixAction₃ (fun r l => onZ G.io (beta p G.io G.θ c) (U (res σ) r l)) (σ.1 : G.CC →+* G.CC)
      (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))))
    (hZ1 : ∀ f ∈ Z, ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) f ∈ Z)
    (hZ2 : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → ∀ f ∈ Z, Φ σ f ∈ Z) (n : Fin R → PowerSeries G.CC) (w : ℕ)
    (hn : ∀ σ, (res σ : padicInertiaSubgroup p) ∈ V → Φ σ n - G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w • n ∈ Z)
    (k : ℕ) : ∃ z ∈ Z, vectorJetTruncation k z = vectorJetTruncation k (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n - (w : G.CC) • n) := by
  obtain ⟨hHT, H0, H1, n1, c', -, hSen⟩ := id hB
  obtain ⟨t, u, hLI⟩ := hSen.2.2.2.2.1
  obtain ⟨Hz, N, M, wt, hHzo, hHzG, hact, hE, hsp⟩ := galois_exists_pure_weight_family_spanning_jets hp3 hB k
  set π := (Z.map (vectorJetTruncation k)).mkQ with hπ
  obtain ⟨κ, _, b, lam, hlam, huniq⟩ := exists_subfamily_unique_coefficients
    (fun l => π (vectorJetTruncation k fun r => onS G.io (beta p G.io G.θ c) (M l r))) (π (vectorJetTruncation k n)) (by
      have h1 := Submodule.mem_map_of_mem (f := π) (mem_span_vectorJetTruncation_onS hHT hLI G.io G.θ (gaussField_theta_ne_zero₂ 0) M hsp (vectorJetTruncation k n))
      rwa [Submodule.map_span, ← Set.range_comp] at h1)
  have hn' : π (vectorJetTruncation k n) =
      π (vectorJetTruncation k (fun r => ∑ s, PowerSeries.C (lam s) * onS G.io (beta p G.io G.θ c) (M (b s) r))) := by
    rw [vectorJetTruncation_sum_C_mul k lam (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)), ← hlam]
    simp only [map_sum, map_smul]
  have hrel : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V ⊓ Hz → ∀ s,
      σ.1 (lam s) * G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ wt (b s) =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w * lam s := by
    intro σ hσ
    refine huniq _ _ ?_
    have hσio : ∀ a, (σ.1 : G.CC →+* G.CC) (G.io a) = G.io ((res σ : padicInertiaSubgroup p) • a) := fun a => by
      have := hres σ a
      rwa [hio] at this
    have hσθ : ∀ j, (σ.1 : G.CC →+* G.CC) (G.θ j) = G.θ j := fun j => σ.2.2 _ (y_mem_arithmeticForm_H A j)
    have e0 := hn σ hσ.1
    have z2 := hZ2 σ hσ.1
    rw [hΦ] at e0 z2
    set W : Matrix (Fin R) (Fin R) (PowerSeries G.CC) :=
      fun r l => onZ G.io (beta p G.io G.θ c) (U (res σ) r l) with hW
    set χ := G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) with hχ
    have e1 : π (vectorJetTruncation k (semilinearMatrixAction₃ W (σ.1 : G.CC →+* G.CC) χ n)) = χ ^ w • π (vectorJetTruncation k n) := by
      rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem e0)
    have e2 := mkQ_truncation_map_congr k Z _ (semilinearMatrixAction_sub W (σ.1 : G.CC →+* G.CC) χ) (fun _ => seriesVanishesToOrder_semilinearMatrixAction _ _ _) z2 hn'
    have e3 := funext (semilinearMatrixAction_sum_C_mul W (σ.1 : G.CC →+* G.CC) χ lam
      (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)))
    rw [← e1, e2]
    refine Eq.trans ?_ (congrArg (fun v => π (vectorJetTruncation k v)) e3).symm
    rw [vectorJetTruncation_sum_C_mul, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e4 := Phi_eig hHT U G.io G.θ (σ.1 : G.CC →+* G.CC) (res σ) (hHzG hσ.2) hσio hσθ (M (b s)) _
      (hact _ hσ.2 (b s))
    rw [map_pow] at e4
    rw [mul_smul, ← map_smul, ← map_smul]
    exact congrArg (fun z => π (σ.1 (lam s) • z)) e4.symm
  have hkill : ∀ s, wt (b s) ≠ w → lam s = 0 := by
    intro s hs
    have hO : IsOpen ((V ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]; exact hV.inter hHzo
    refine ((GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ p G.CC (G.ext hL) A res hp3 hres).2.2 _ hO).1 ((wt (b s) : ℤ) - w) (lam s)
      (sub_ne_zero.mpr (by exact_mod_cast hs)) fun σ hσ => ?_
    rw [ringHom_padicInt_units_zpow]
    have h1 := hrel σ hσ s
    have h0 : G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 := by
      rw [← norm_ne_zero_iff, G.io_norm, norm_chi_eq_one]; exact one_ne_zero
    change G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ ((wt (b s) : ℤ) - w) * σ.1 (lam s) = lam s
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, mul_comm, h1,
      mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  have f1 := mkQ_truncation_map_congr k Z _ (Th_apply_sub_Th_apply _) (fun _ => Th_Z _) hZ1 hn'
  have f2 : π (vectorJetTruncation k (ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n)) = (w : G.CC) • π (vectorJetTruncation k n) := by
    rw [f1, Th_sum_C_mul _ lam (fun s r => onS G.io (beta p G.io G.θ c) (M (b s) r)), vectorJetTruncation_sum_C_mul, ← hlam,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Th_eig hHT hLI T G.io G.θ (M (b s)) _ (hE t u hLI (b s)), smul_smul, smul_smul, map_natCast, map_smul]
    by_cases hs : wt (b s) = w
    · rw [← hs, mul_comm]
    · rw [hkill s hs, mul_zero, zero_mul]
  rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub] at f2
  exact (Submodule.Quotient.mk_eq_zero _).1 f2

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
