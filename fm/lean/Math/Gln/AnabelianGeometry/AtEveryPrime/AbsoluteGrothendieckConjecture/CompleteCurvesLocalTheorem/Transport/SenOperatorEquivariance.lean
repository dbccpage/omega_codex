import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SenOperatorEquivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.DifferentiableVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.TransportRankOne.Tra MvPowerSeries Matrix
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv hasCyclotomicDeriv_smul hasCyclotomicDeriv_const hasCyclotomicDeriv_congr exists_hasCyclotomicDeriv_koszul koszulBilinear)
open AbsoluteGrothendieck.ClosedSurfaceClasses (IsFreeSenModule)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sen_intertwining_defect_on_koszul_cycles_and_jets_atEveryPrime (hp3 : 2 ≤ p) {d e R d1 e1 R1 n : ℕ} {act c up U T act1 c1 up1 U1 T1}
    (hB : IsFreeSenModule p d e R act c up U T) (hB1 : IsFreeSenModule p d1 e1 R1 act1 c1 up1 U1 T1) (σ0 : padicAbsGaloisGroup p)
    (M : Fin (d + 1 + e) → Fin (d1 + 1 + e1) → ℤ_[p]) {H H1 : Subgroup (padicInertiaSubgroup p)}
    (hI : IntertwinesAlong₂ p act act1 (inertiaConjEquiv σ0) M H) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (Φ : Matrix (Fin R1) (Fin R) (padicIntMvPowerSeries p (d1 + 1 + e1)))
    (y : padicInertiaSubgroup p → Fin (d1 + 1 + e1) → ℤ_[p]) (a : Fin (d1 + 1) → ℂ_[p])
    (nn : padicInertiaSubgroup p → Fin R1 → padicIntMvPowerSeries p (d1 + 1 + e1)) (W : Fin n → Fin R1 → padicIntMvPowerSeries p (d1 + 1 + e1))
    (h1 : ∀ τ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U τ m) = openActionSubst p act τ (dZ p δ m))
    (h2 : ∀ τ ∈ H, ∀ r, auxiliaryActionDatum p act1 U1 (inertiaConjEquiv σ0 τ) (fun i => Φ i r) - (th p (y τ) • Φ *ᵥ (fun j => psh p M (U τ j r)) -
      psh p M (dZ p δ fun j => U τ j r) • nn τ) ∈ Submodule.span (padicIntMvPowerSeries p (d1 + 1 + e1)) (Set.range W))
    (h3 : ∀ τ ∈ H, ∀ j, c1 j (toV p (y τ)) =
      chi p (inertiaConjEquiv σ0 τ : padicAbsGaloisGroup p) * (inertiaConjEquiv σ0 τ : padicAbsGaloisGroup p) • a j - a j)
    (h4 : ∀ σ ∈ H1, ∀ f, ∃ g : padicIntMvPowerSeries p (d1 + 1 + e1), auxiliaryActionDatum p act1 U1 σ (W f) = g • W f)
    {t1 u1} (hL1 : isLogHodgeTateDecomposition p d1 e1 c1 up1 t1 u1) (Ω : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p (d1 + 1 + e1)))
    (hΩ : Ω = (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))).map (senDerivation₂ p d1 e1 c1 t1) +
      T1 * Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) - Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) * T.map (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) -
      (∑ j, C (a j) * t1 j) • Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) :
    (∀ k r l, tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Ω (koszulContraction (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r) - 1))
      (Pi.single r 1) (Pi.single l 1)) ∈ tr_Y W u1 k) ∧ ∀ r, (fun i => Ω i r) ∈ tr_Y W u1 0 := by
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
  have hord : ∀ k x, (∀ r, mvSeriesVanishesToOrder k (x r)) → x ∈ tr_Y W u1 k := fun k x hx => tr_Y_Z u1 (tr_Z_ord W k hx)
  have hB0 : constantCoeff (∑ j, C (-a j) * t1 j) = 0 := constantCoeff_sum_C_mul_eq_zero _ (constantCoeff_th_coordinate hB1.1 hL1)
  obtain ⟨g, hg⟩ : ∃ g, g = formalSeriesExp (∑ j, C (-a j) * t1 j) := ⟨_, rfl⟩
  have key : ∀ (k : ℕ) (x w : Fin R → padicComplexPowerSeries p (d + 1 + e)), hasCyclotomicDeriv (fun τ => semilinearVectorAction₂ p act U τ x) x w →
      (∀ τ ∈ H, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U τ x ⬝ᵥ D)) → tr_G P Ω x ∈ tr_Y W u1 k := by
    intro k x w hw hx
    have hK : IsOpen ((H.map (inertiaConjEquiv σ0).toMonoidHom ⊓ (H1 ⊓ act1.G) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
      (isOpen_image_inertiaConjEquiv σ0 hI.1).inter (hH1.inter act1.G_open)
    have g0 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_const (p := p) g) (derivative_semilinear_transport σ0 M Φ' hw)
    rw [zero_smul, zero_add] at g0
    have g1 := senOperator_sub_mem_of_hasCyclotomicDeriv_atEveryPrime hp3 hB1 hL1 k hK (tr_Y W u1 k) (hord k)
      (fun σ hσ x hx => tr_Y_act (h4 σ hσ.2.1)
        (fun l => by simpa using (monomial_invariant_and_length_le_order hB1.1 hL1 [l]).2.1 σ hσ.2.2) k hx) g0 (by
        rintro _ ⟨⟨τ, hτ, rfl⟩, -, hτ1⟩
        rw [MulEquiv.coe_toMonoidHom] at hτ1 ⊢
        rw [MulEquiv.symm_apply_apply, vectorAction_smul]
        have g2 := semilinear_equivariant_mod_twisted_span σ0 M τ _ (hP τ hτ) δ Φ _ _ W (h2 τ hτ) k x
        have g4 : (P (semilinearVectorAction₂ p act U τ x ⬝ᵥ D) • fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (nn τ i)) ∈ tr_Z W k :=
          tr_Z_ord W k fun r => by
            rw [Pi.smul_apply, smul_eq_mul, mul_comm]
            exact mvSeriesVanishesToOrder_mul_left k _ _ (tr_P_Z σ0 M k (hx τ hτ))
        have hκ := exp_factor_mul_map_th_eq hB1.1 hL1 _ hτ1 (y τ) a (by rw [rankOneBaseCp_iota_eq_zc]; exact h3 τ hτ)
        obtain ⟨G, hG⟩ := exists_formalSeriesExp_eq_one_add_mul (constantCoeff_sum_C_mul_eq_zero (fun l => up1 l (toV p (y τ))) (u_const hB1.1 hL1))
        rw [← hg, hG, rankOneBaseCp_iota_eq_zc] at hκ
        have g5 := tr_Y_u W k (u := u1) (f := g * ((∑ l, C (up1 l (toV p (y τ))) * u1 l) * G))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun l _ =>
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)))) (tr_G P Φ' (semilinearVectorAction₂ p act U τ x))
        convert (tr_Y W u1 k).add_mem ((tr_Y W u1 k).smul_mem (semilinearSeriesAction₂ p act1 (inertiaConjEquiv σ0 τ) g)
          (tr_Y_Z u1 ((tr_Z W k).sub_mem g2 g4))) g5 using 1
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (tr_G P Φ' (semilinearVectorAction₂ p act U τ x) r) * hκ)
    have g6 := senOperator_sub_mem_of_hasCyclotomicDeriv_atEveryPrime hp3 hB hL k (K := ⊤) isOpen_univ (Submodule.pi Set.univ fun _ => orderGtIdeal _ k)
      (fun x hx r _ => hx r) (fun σ _ x hx r _ => Z_actV k act U σ x (fun r => hx r trivial) r) hw
      fun σ _ => by rw [sub_self]; exact zero_mem _
    have g7 := hord k _ (tr_G_Z σ0 M k Φ' fun r => g6 r trivial)
    have hinv := formalSeriesExp_mul_formalSeriesExp_neg hB0
    have hEg := senDerivation_formalSeriesExp c1 t1 hB0
    rw [E_lin_t hB1.1 hL1, ← hg] at hEg
    rw [← hg] at hinv
    have hneg : ∑ j, C (-a j) * t1 j = -∑ j, C (a j) * t1 j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_neg, neg_mul]
    generalize formalSeriesExp (-∑ j, C (-a j) * t1 j) = g' at hinv
    rw [hneg] at hEg
    rw [map_sub] at g7
    rw [hΩ, semilinear_theta_commutator (c := c) (t := t) T T1 P hE]
    convert (tr_Y W u1 k).sub_mem ((tr_Y W u1 k).smul_mem g' g1) g7 using 1
    funext r
    simp only [Pi.sub_apply, senThetaOperator_smul c1 t1 T1 g, hEg, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(senThetaOperator c1 t1 T1 (tr_G P Φ' x) r - (∑ j, C (a j) * t1 j) * tr_G P Φ' x r -
      tr_G P Φ' w r)) * hinv
  have hN : ∀ k x, (∀ r, mvSeriesVanishesToOrder k (x r)) → x ∈ (tr_Y W u1 k).comap (tr_G P Ω) := fun k x hx =>
    hord k _ (tr_G_Z σ0 M k Ω hx)
  refine ⟨fun k r l => ?_, fun r => ?_⟩
  · refine tr_dense hB hL k _ (hN k) (koszulBilinear D (Pi.single r 1)) (fun v' hv' =>
      tr_dense hB hL k _ (hN k) ((koszulBilinear D).flip v') (fun v hv => ?_) _) _
    have e3 : ∀ τ ∈ H, koszulContraction D (semilinearVectorAction₂ p act U τ v) (semilinearVectorAction₂ p act U τ v') =
        semilinearVectorAction₂ p act U τ (koszulContraction D v v') := fun τ hτ => by
      rw [koszulContraction, koszulContraction, ← tr_act_d (h1 τ hτ), ← tr_act_d (h1 τ hτ)]
      simp only [actV_eq_semilinear_matrix, map_sub, LinearMap.map_smulₛₗ, hD]
    obtain ⟨w, hw⟩ := exists_hasCyclotomicDeriv_koszul D hv hv'
    refine key k (koszulContraction D v v') w (hasCyclotomicDeriv_congr hI.1 e3 hw) fun τ hτ => ?_
    rw [← e3 τ hτ, show ∀ a b, koszulContraction D a b ⬝ᵥ D = 0 from fun a b => by simp [koszulContraction, mul_comm]]
    exact fun _ _ => map_zero _
  · rw [← tr_G_single P]
    refine tr_dense hB hL 0 _ (hN 0) LinearMap.id (fun v hv => key 0 v _ hv fun τ _ => ?_) _
    refine mvSeriesVanishesToOrder_sum 0 _ _ fun i => mvSeriesVanishesToOrder_mul_left 0 _ _ ((mvSeriesVanishesToOrder_iff_le_order 0 _).2 (one_le_order_of_constantCoeff_eq_zero₃ ?_))
    rw [hD, constantCoeff_map, map_sub, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, map_one, sub_self, map_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
