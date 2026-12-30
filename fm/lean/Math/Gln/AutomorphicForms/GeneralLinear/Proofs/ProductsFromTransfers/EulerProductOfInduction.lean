import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.PartialEulerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferEulerProductInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.LargePlaceSets GeneralLinearForms.ProductsFromTransfers

theorem eul_ne {a : Multiset ℂ} {Q : ℝ} (hQ : 1 < Q) (ha : ∀ y ∈ a, ‖y‖ ^ 2 < Q) {z : ℂ}
    (hz : 1 / 2 < z.re) : eulerFactorPolynomial a ((Q : ℂ) ^ (-z)) ≠ 0 := by
  unfold eulerFactorPolynomial
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h0
  have hQ0 : 0 < Q := by linarith
  have hX : ‖(Q : ℂ) ^ (-z)‖ = Q ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0, Complex.neg_re]
  have hyQ : ‖y‖ < Q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.lt_sqrt (norm_nonneg _)).2 (ha y hy)
  have hXl : Q ^ (-z.re) < Q ^ (-(1 / 2 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hQ (by linarith)
  have h1 : ‖y * (Q : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul, hX]
    calc ‖y‖ * Q ^ (-z.re) ≤ ‖y‖ * Q ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hXl.le (norm_nonneg _)
      _ < Q ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right hyQ (Real.rpow_pos_of_pos hQ0 _)
      _ = 1 := by rw [← Real.rpow_add hQ0]; norm_num
  have h2 : y * (Q : ℂ) ^ (-z) = 1 := by linear_combination -hy0
  rw [h2, norm_one] at h1
  exact lt_irrefl _ h1

theorem main : RankinSelbergIntegrals.St_ok0 → RecurrencesAndSeparation.PlacesOverLevelProperties → NumberFieldPlaces.St_q1 → EulerProductPoles.AllFieldsEulerProductRules → WeakTransferTowers.EulerProductLiftInduction → WhittakerExponentBound.St_cIv → WhittakerExponentBound.St_cL → CuspidalInductionHasNoShift → PartialLFunctionOverExtension := by
  intro hok hov hq1 hapi _ _ hcL hyi0 k L _ _ _ _ _ S' c G hF hc hE
  obtain ⟨ho1, ho2, ho3, -, -⟩ := hov
  have api := hok.api L
  set N : ℕ := 6 * (discr L).natAbs * ∏ w ∈ S', Ideal.absNorm w.asIdeal with hN
  have hN0 : N ≠ 0 := by
    rw [hN]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.2 (discr_ne_zero L))) ?_
    refine Finset.prod_ne_zero_iff.2 fun w _ h => ?_
    exact w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hdL : 6 * discr L ∣ (N : ℤ) := by
    rw [hN]; push_cast
    exact Dvd.dvd.mul_right (mul_dvd_mul_left _ (by rw [dvd_abs])) _
  obtain ⟨S'', hS''⟩ := ho1 L N hN0 hdL
  obtain ⟨S, hS⟩ := ho1 k N hN0 (ho2 k L N hdL)
  have hO : Over S S'' := ho3 k L N S S'' hS hS''
  have hsub : S' ⊆ S'' := by
    intro w hw
    rw [hS''.2.2 w, hN, ← Finset.mul_prod_erase S' _ hw]
    push_cast
    rw [← mul_assoc, mul_comm, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)
  have hc'' := api.mono S' S'' c hsub hc
  obtain ⟨m, hm, hind⟩ := hyi0 k L S S'' c (hF N S S'' hS hS'') hO hc''
  have hE'' := GeneralLinearForms.Proofs₂.PartialEulerProductLargerSet.euler_more hsub hE (fun w hw z hz =>
    eul_ne (by linarith [(hq1 L).1 w]) (api.uni S' c hc w (Finset.mem_sdiff.1 hw).2).2 (by linarith))
  refine ⟨S, m, S'' \ S', hm, ?_⟩
  refine (hapi k).congr S (fun v => eulerFactorPolynomial (ind L c v)) _ _ _ (fun v hv => by rw [hind v hv]) (fun _ _ => rfl) ?_
  intro s hs
  have h1 := hcL k L S S'' c (fun _ => 1) s _ hO (by
    have := hE'' s hs
    simpa [GammaMultiplicativity.LR, characterBaseChange] using this)
  simpa [GammaMultiplicativity.LR] using h1

end GeneralLinearForms.Proofs₂.TransferEulerProductInduction
