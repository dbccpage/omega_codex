import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SenOperatorsModuloCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.TwistedPureWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SemilinearMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisSpanningFamily

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.TransportRankOne.Tra MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem senOperator_defect_on_koszul_cycles_and_order_zero_jets_atEveryPrime (hp3 : 2 ≤ p) {d e R d1 e1 R1 n : ℕ} {act c up U T act1 c1 up1 U1 T1}
    (hB : Bare p d e R act c up U T) (hB1 : Bare p d1 e1 R1 act1 c1 up1 U1 T1) (σ0 : padicAbsGaloisGroup p)
    (M : Fin (d + 1 + e) → Fin (d1 + 1 + e1) → ℤ_[p]) {H H1 : Subgroup (padicInertiaSubgroup p)}
    (hI : IntertwinesAlong₂ p act act1 (inertiaConjEquiv σ0) M H) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (Φ : Matrix (Fin R1) (Fin R) (padicIntMvPowerSeries p (d1 + 1 + e1)))
    (y : padicInertiaSubgroup p → Fin (d1 + 1 + e1) → ℤ_[p]) (a : Fin (d1 + 1) → ℂ_[p])
    (nn : padicInertiaSubgroup p → Fin R1 → padicIntMvPowerSeries p (d1 + 1 + e1)) (W : Fin n → Fin R1 → padicIntMvPowerSeries p (d1 + 1 + e1))
    (yf : Fin n → padicInertiaSubgroup p → Fin (d1 + 1 + e1) → ℤ_[p]) (af : Fin n → Fin (d1 + 1) → ℂ_[p])
    (h1 : ∀ τ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U τ m) = openActionSubst p act τ (dZ p δ m))
    (h2 : ∀ τ ∈ H, ∀ r, auxiliaryActionDatum p act1 U1 (inertiaConjEquiv σ0 τ) (fun i => Φ i r) - (th p (y τ) • Φ *ᵥ (fun j => psh p M (U τ j r)) -
      psh p M (dZ p δ fun j => U τ j r) • nn τ) ∈ Submodule.span (padicIntMvPowerSeries p (d1 + 1 + e1)) (Set.range W))
    (h3 : ∀ τ ∈ H, ∀ j, c1 j (toV p (y τ)) =
      chi p (inertiaConjEquiv σ0 τ : padicAbsGaloisGroup p) * (inertiaConjEquiv σ0 τ : padicAbsGaloisGroup p) • a j - a j)
    (h4 : ∀ f, ∀ σ ∈ H1, auxiliaryActionDatum p act1 U1 σ (W f) = (C (inertiaCyclotomicCharVal p σ) * th p (yf f σ)) • W f ∧
      ∀ j, c1 j (toV p (yf f σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • af f j - af f j)
    {t1 u1} (hL1 : isLogHodgeTateDecomposition p d1 e1 c1 up1 t1 u1) (Ω : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p (d1 + 1 + e1)))
    (hΩ : Ω = (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))).map (senDerivation₂ p d1 e1 c1 t1) +
      T1 * Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) - Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) * T.map (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) -
      (∑ j, C (a j) * t1 j) • Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) :
    (∀ k r l, tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Ω (koszulContraction (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1))
      (Pi.single r 1) (Pi.single l 1)) ∈ tr_Z W k) ∧ ∀ r, (fun i => Ω i r) ∈ tr_Z W 0 := by
  obtain ⟨t, u, hL⟩ : ∃ t u, isLogHodgeTateDecomposition p d e c up t u := by
    obtain ⟨_, _, _, _, -, hSen⟩ := hB.2
    exact hSen.2.2.2.2.1
  set P := SenEquivariantTransport.semilinearPushforwardRingHom σ0 M with hPd
  set D : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1) with hD
  set Φ' := Φ.map (MvPowerSeries.map (σ := Fin (d1 + 1 + e1)) (GaussFieldAbelConverse.zc p)) with hΦ'
  have hP : ∀ τ ∈ H, ∀ f, jetInertiaActionRingHom act1 (inertiaConjEquiv σ0 τ) (P f) = P (jetInertiaActionRingHom act τ f) := fun τ hτ f => by
    simp only [hPd, SenEquivariantTransport.semilinearPushforwardRingHom_apply, jetInertiaActionRingHom_apply]
    exact SenEquivariantTransport.act_th hB.1.1 hB1.1.1 (isCj_kappa σ0) hI hτ f
  have hE : ∀ f, P (senDerivation₂ p d e c t f) = senDerivation₂ p d1 e1 c1 t1 (P f) := fun f => by
    simp only [hPd, SenEquivariantTransport.semilinearPushforwardRingHom_apply]
    exact SenConjugationTransport.ps_E_atEveryPrime hp3 d e d1 e1 act act1 c up c1 up1 hB.1 hB1.1 σ0 _ M H (isCj_kappa σ0) hI t u t1 u1 hL hL1 f
  have key : ∀ (k : ℕ) (H' : Subgroup (padicInertiaSubgroup p)) (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℕ),
      IsOpen (H' : Set (padicInertiaSubgroup p)) → (∀ τ ∈ H ⊓ H', mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U τ x ⬝ᵥ D) ∧
        ∀ r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U τ x r - C (chi p (τ : padicAbsGaloisGroup p) ^ w) * x r)) →
      tr_G P Ω x ∈ tr_Z W k := by
    intro k H' x w hH' hx
    have hHH : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hI.1.inter hH'
    have hK : IsOpen (((H ⊓ H').map (inertiaConjEquiv σ0).toMonoidHom ⊓ H1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
      (isOpen_image_inertiaConjEquiv σ0 hHH).inter hH1
    obtain ⟨s1, s2⟩ := span_twisted_weight_one_and_high_order_stable_atEveryPrime hp3 hB1 hL1 hH1 W yf af h4 k
    have g1 := senOperator_eigen_mod_of_twisted_pure_weight_atEveryPrime hp3 hB1 hL1 k hK (tr_Z W k) (fun x hx => tr_Z_ord W k hx) (fun σ hσ => s1 σ hσ.2) s2
      (fun σ => y ((inertiaConjEquiv σ0).symm σ)) a (by
        rintro _ ⟨⟨τ, hτ, rfl⟩, -⟩ j
        rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
        exact h3 τ hτ.1 j) w (tr_G P Φ' x) (by
        rintro _ ⟨⟨τ, hτ, rfl⟩, -⟩
        rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, SenEquivariantTransport.cyclotomicChar_conj (isCj_kappa σ0), rankOneBaseCp_iota_eq_zc]
        have g2 := semilinearMatrix_equivariant_mod_weight_one σ0 M τ _ (hP τ hτ.1) δ Φ _ _ W (h2 τ hτ.1) k x
        have g3 := (tr_Z W k).smul_mem (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (y τ))) (tr_Z_ord W k (tr_G_Z σ0 M k Φ'
          (x := semilinearVectorAction₂ p act U τ x - (C (chi p (τ : padicAbsGaloisGroup p) ^ w) : padicComplexPowerSeries p (d + 1 + e)) • x)
          fun r => (hx τ hτ).2 r))
        have g4 : (P (semilinearVectorAction₂ p act U τ x ⬝ᵥ D) • fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (nn τ i)) ∈ tr_Z W k :=
          tr_Z_ord W k fun r => by
            rw [Pi.smul_apply, smul_eq_mul, mul_comm]
            exact mvSeriesVanishesToOrder_mul_left k _ _ (tr_P_Z σ0 M k (hx τ hτ).1)
        have g5 : P (C (chi p (τ : padicAbsGaloisGroup p) ^ w)) = C (GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p τ) ^ (w : ℤ)) := by
          rw [hPd, SenEquivariantTransport.semilinearPushforwardRingHom_apply, SenEquivariantTransport.semilinear_pushforward_C, zpow_natCast, smul_eq_toRingHom_apply, map_pow, ← smul_eq_toRingHom_apply, chi_inertia_eq_iota_chi, SenEquivariantTransport.iota_fix, rankOneBaseCp_iota_eq_zc]
        rw [map_sub, LinearMap.map_smulₛₗ, g5] at g3
        convert (tr_Z W k).sub_mem ((tr_Z W k).add_mem g2 g3) g4 using 1
        rw [mul_comm, mul_smul, smul_sub]
        abel)
    have g6 : ∀ r, mvSeriesVanishesToOrder k ((senThetaOperator c t T x - (C ((w : ℤ) : ℂ_[p]) : padicComplexPowerSeries p (d + 1 + e)) • x) r) := fun r I hJ => by
      have := thetaEigenvalueOnJets_at_one_atEveryPrime hp3 d e R act c up U T hB (H ⊓ H') x w k hHH (fun σ hσ r I hJ => by
        rw [Z_coeff_eq k ((hx σ hσ).2 r) hJ, coeff_C_mul, zpow_natCast]) t u hL r I hJ
      rw [Pi.sub_apply, map_sub, Pi.smul_apply, smul_eq_mul, coeff_C_mul, sub_eq_zero]
      exact this
    have g7 := tr_Z_ord W k (tr_G_Z σ0 M k Φ' g6)
    rw [map_sub, LinearMap.map_smulₛₗ, map_intCast, map_intCast] at g7
    rw [map_intCast] at g1
    rw [hΩ, semilinearMatrix_senOperator_commutator (c := c) (t := t) T T1 P hE]
    convert (tr_Z W k).sub_mem g1 g7 using 1
    rw [add_smul]
    abel
  have lin : ∀ (k N : ℕ) (x : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e)) (μ : Fin N → padicComplexPowerSeries p (d + 1 + e))
      (v : Fin R → padicComplexPowerSeries p (d + 1 + e)), (∀ l, tr_G P Ω (x l) ∈ tr_Z W k) →
      (∀ r, mvSeriesVanishesToOrder k ((v - ∑ l, μ l • x l) r)) → tr_G P Ω v ∈ tr_Z W k := fun k N x μ v hx hv => by
    rw [← sub_add_cancel v (∑ l, μ l • x l), map_add, map_sum]
    refine Submodule.add_mem _ (tr_Z_ord W k (tr_G_Z σ0 M k Ω hv)) (Submodule.sum_mem _ fun l _ => ?_)
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (hx l)
  refine ⟨fun k r l => ?_, fun r => ?_⟩
  · obtain ⟨Hz, N, X, w, hHz, -, g1, -, g3⟩ := galois_exists_pure_weight_family_spanning_jets_atEveryPrime hp3 hB k
    obtain ⟨μ, hμ⟩ := g3 (Pi.single r 1)
    obtain ⟨ν, hν⟩ := g3 (Pi.single l 1)
    have g4 : ∀ l l', tr_G P Ω (koszulContraction D (X l) (X l')) ∈ tr_Z W k := fun l l' =>
      key k Hz _ (w l + w l') hHz fun τ hτ => by
      have e3 : semilinearVectorAction₂ p act U τ (koszulContraction D (X l) (X l')) =
          koszulContraction D (semilinearVectorAction₂ p act U τ (X l)) (semilinearVectorAction₂ p act U τ (X l')) := by
        rw [koszulContraction, koszulContraction, ← tr_act_d (h1 τ hτ.1), ← tr_act_d (h1 τ hτ.1)]
        simp only [vectorAction_eq_semilinearMatrix, map_sub, LinearMap.map_smulₛₗ, hD]
      refine ⟨?_, fun r => ?_⟩
      · rw [e3, show ∀ a b, koszulContraction D a b ⬝ᵥ D = 0 from fun a b => by simp [koszulContraction, mul_comm]]
        exact fun _ _ => map_zero _
      · have h5 := fun l r => (Ideal.Quotient.eq (I := orderGtIdeal _ k)).mpr (g1 τ hτ.2 l r)
        show _ ∈ orderGtIdeal _ k
        rw [← Ideal.Quotient.eq, e3, pow_add]
        simp only [koszulContraction, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, h5,
          mul_assoc, ← Finset.mul_sum]
        ring
    rw [← sub_add_cancel (koszulContraction D _ _) (koszulContraction D (∑ l, (C (μ l) : padicComplexPowerSeries p (d + 1 + e)) • X l)
      (∑ l, (C (ν l) : padicComplexPowerSeries p (d + 1 + e)) • X l)), map_add]
    refine Submodule.add_mem _ (tr_Z_ord W k (tr_G_Z σ0 M k Ω fun i => ?_)) ?_
    · have h5 := fun r => (Ideal.Quotient.eq (I := orderGtIdeal _ k)).mpr (hμ r)
      have h6 := fun r => (Ideal.Quotient.eq (I := orderGtIdeal _ k)).mpr (hν r)
      show _ ∈ orderGtIdeal _ k
      rw [Pi.sub_apply, ← Ideal.Quotient.eq]
      simp only [koszulContraction, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, h5, h6,
        Finset.sum_apply]
    · rw [kos_bil]
      simp only [map_sum, LinearMap.map_smulₛₗ]
      exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (g4 l l')
  · obtain ⟨Hz, N, X, w, hHz, -, g1, -, g3⟩ := galois_exists_pure_weight_family_spanning_jets_atEveryPrime hp3 hB 0
    obtain ⟨μ, hμ⟩ := g3 (Pi.single r 1)
    rw [← tr_G_single P]
    refine lin 0 N X (fun l => C (μ l)) _ (fun l => key 0 Hz _ (w l) hHz fun τ hτ => ⟨?_, g1 τ hτ.2 l⟩) fun i => ?_
    · refine mvSeriesVanishesToOrder_sum 0 _ _ fun i => mvSeriesVanishesToOrder_mul_left 0 _ _ ((mvSeriesVanishesToOrder_iff_le_order 0 _).2 (one_le_order_of_constantCoeff_eq_zero₃ ?_))
      rw [hD, constantCoeff_map, map_sub, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, map_one, sub_self, map_zero]
    · simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hμ i

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
