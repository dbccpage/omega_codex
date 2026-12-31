import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.ConstantTrace.LogarithmicDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightMinusOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}

attribute [local irreducible] evZ

theorem tr_fix (hS : TorsionTranslationRingHom p) {δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ H, ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f := by
  obtain ⟨-, H0, H1, n1, c1, hG, hSA⟩ := hB
  obtain ⟨t, u, hL⟩ := hSA.2.2.2.2.1
  have hε := isCompatibleRootsOfUnity_eps₂ (p := p)
  obtain ⟨n, hn⟩ := id hζ
  have hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hn, one_pow]
  obtain ⟨y, hy⟩ := hG.2.2.2.2.2 t u hL (n + 1) ζ hn1
  obtain ⟨H, h1, -, h3, -⟩ := hy 0
  refine ⟨H, h1, fun σ hσ => (evZ_inertiaAction_eq_smul_evZ hS hζ σ ζ fun i => ?_).2⟩
  haveI : NeZero (p ^ (n + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have h4 : ∀ i, ∃ l : ℕ, eps p (n + 1) ^ l = ζ i := fun i => by
    obtain ⟨l, -, hl⟩ := (isCompatibleRootsOfUnity_isPrimitiveRoot hε (n + 1)).eq_pow_of_pow_eq_one (hn1 i)
    exact ⟨l, hl⟩
  choose l hl using h4
  have he := isCompatibleRootsOfUnity_pow_eq_one hε (n + 1)
  have hψ : ∀ a, sz_chr (p := p) (n + 1) _ he l a ^ p ^ (n + 1) = 1 := fun a => by
    rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]
  rw [((hS _).2.2.2.2.2 ζ hζ).2.2.2.2.1 (sz_chr (n + 1) _ he l) ⟨_, hψ⟩ fun i => by rw [sz_chr_single, hl]]
  choose b hb using (h3 σ hσ).2 i
  have e1 : openActionMatrixEntry p act σ i = Pi.single i 1 + (p ^ (n + 1)) • b := by
    funext j
    have := hb j
    rw [sub_eq_iff_eq_add'] at this
    rw [this, Pi.add_apply, Pi.single_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    simp only [eq_comm]
  rw [e1, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hψ, mul_one, sz_chr_single, hl]
  exact AbsoluteGrothendieck.MultivariableSenOperator.J.smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one (S := rankOneBaseCp p) (by omega) (hn1 i) σ (h3 σ hσ).1

theorem tr_cform (hS : TorsionTranslationRingHom p) (hD : TransportRankOne.PowerSeriesDivisionStep p) (hp : 3 ≤ p) {δ S lam}
    (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    (hL : isLogHodgeTateDecomposition p d e c up t u) {w : ℂ_[p]} (hw : ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ T.trace = w) :
    ∃ (a : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a' : Fin e → padicComplexPowerSeries p (d + 1 + e)), (∀ j, ConvergesOnOpenPolydisc₂ p (a j)) ∧
      T.trace = C w + (∑ j, t j * a j + ∑ l, u l * a' l) ∧ ∀ j k, auxiliaryDerivationDatum p (c k) (a j) = auxiliaryDerivationDatum p (c j) (a k) := by
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  have hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _ := fun i j r hr => hSA.2.2.1 r hr i j
  have hU := (hSA.2.2.2.2.2 t u hL).1
  have hTH : T.trace ∈ polydiscFunctionSubring p _ := sum_mem fun i _ => hT i i
  have o1 : HasGrowthOrderLeOne p T.trace := O_sum hD hp _ fun i => ⟨hT i i, n1, c1, fun n hn => hSA.2.2.2.1 n hn i i⟩
  have o2 : HasGrowthOrderLeOne p (C (-w) : padicComplexPowerSeries p (d + 1 + e)) := by
    obtain ⟨b, hb⟩ := Div.bounded_iff_exists_hasWeightedCoeffBound.1 (bounded_C₂ (p := p) (h := d + 1 + e) (-w))
    refine Div.hasGrowthOrderLeOne_iff.2 ⟨C_mem_polydiscFunctionSubring _, 0, |b|, fun n _ => Div.hasWeightedCoeffBound_of_le (Div.W_rho n hb) ((le_abs_self b).trans
      (le_mul_of_one_le_left (abs_nonneg b) (one_le_pow₀ ?_)))⟩
    exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨a, a', ha, ha', he⟩ := exists_eq_sum_coordinates_mul_bounded hD hp hL ((hD hp _).2.1 _ _ o1 o2) fun ζ hζ => by
    rw [evZ_add hS hζ hTH (C_mem_polydiscFunctionSubring _), hw ζ hζ, evZ_C₂ hS hζ, add_neg_cancel]
  have he' : T.trace = C w + (∑ j, t j * a j + ∑ l, u l * a' l) := by rw [← he, map_neg]; ring
  refine ⟨a, a', fun j => B_H hD hp (ha j), he', fun j k => ?_⟩
  have hs : ∀ σ {f}, f ∈ boundedFunctionSubring₂ hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂ hD hp _ := fun σ _ hf => bounded_twisted_substitution _ _ hf
  have key : ∀ σ ∈ H1, C (chi p (σ : padicAbsGaloisGroup p)) * (C (chi p (σ : padicAbsGaloisGroup p)) *
      inertiaActionPowerSeriesHom act σ (auxiliaryDerivationDatum p (c k) (a j) - auxiliaryDerivationDatum p (c j) (a k))) = auxiliaryDerivationDatum p (c k) (a j) - auxiliaryDerivationDatum p (c j) (a k) := by
    intro σ hσ
    have hσ0 := hSA.2.1 hσ
    have hσG := hG.1.2 hσ0
    let V := ((U σ⁻¹).map (openActionSubst p act σ)).map (padicIntSeriesInclusion p _)
    have hUV : cocycleOverPadicComplex p U σ * V = 1 := by
      have := hG.2.2.1 σ hσ0 σ⁻¹ (inv_mem hσ0)
      rw [mul_inv_cancel, hG.2.1] at this
      rw [cocycleOverPadicComplex, ← Matrix.map_mul, ← this, Matrix.map_one _ (map_zero _) (map_one _)]
    have hLB : ∀ j, (V * (cocycleOverPadicComplex p U σ).map (auxiliaryDerivationDatum p (c j))).trace ∈ boundedFunctionSubring₂ hD hp _ := fun j =>
      sum_mem fun i _ => matrix_mul_apply_mem (fun _ _ => Bd_iA _) (fun _ _ => dth_mem_B_of_mem hD hp _ (Bd_iA _)) i i
    have h0 := tr_s_tr (t := t) (c := c) (inertiaActionPowerSeriesHom act σ) hUV (by
      rw [← hU σ hσ]; congr 1; exact Matrix.ext fun _ _ => (actA_eq_inertiaActionPowerSeriesHom _ _).symm)
    have hsym := dth_trace_logDeriv_symm (c j) (c k) hUV
    generalize hLL : (fun j => (V * (cocycleOverPadicComplex p U σ).map (auxiliaryDerivationDatum p (c j))).trace) = LL at h0
    have hL' : ∀ j, (V * (cocycleOverPadicComplex p U σ).map (auxiliaryDerivationDatum p (c j))).trace = LL j := fun j => congrFun hLL j
    simp only [hL'] at hLB h0 hsym
    have hw' : (σ : padicAbsGaloisGroup p) • w = w := by
      have h1 : IsPrimePowerTorsionPoint p (fun _ : Fin (d + 1 + e) => (1 : ℂ_[p])) := ⟨0, fun _ => one_pow _⟩
      obtain ⟨ζ0, h2, h3⟩ := ev_s_ex (act := act) hS h1 σ
      have h4 := h3 _ hTH
      have h5 := fun j => mul_mem (tr_ev_t hS hHT hL h1 j).1 (B_H hD hp (hLB j))
      have h6 : ∀ j, evZ p (fun _ => 1) (t j * LL j) = 0 := fun j => by
        rw [evZ_mul hS h1 (tr_ev_t hS hHT hL h1 j).1 (B_H hD hp (hLB j)), (tr_ev_t hS hHT hL h1 j).2, zero_mul]
      rw [h0, evZ_add hS h1 hTH (sum_mem fun j _ => h5 j), evZ_sum hS h1 _ h5, hw _ h1, hw _ h2,
        Finset.sum_eq_zero fun j _ => h6 j, add_zero] at h4
      exact h4.symm
    obtain ⟨h1, h2⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσG
    simp only [actA_eq_inertiaActionPowerSeriesHom] at h1 h2
    have h1' : ∀ j, inertiaActionPowerSeriesHom act σ (t j) = C (chi p (σ : padicAbsGaloisGroup p)) * t j := h1
    have h3 : ∀ j, C (chi p (σ : padicAbsGaloisGroup p)) * inertiaActionPowerSeriesHom act σ (a j) - a j - LL j = 0 :=
      eq_zero_of_sum_coordinates_mul_eq_zero hD hp hHT hL _ (fun l => inertiaActionPowerSeriesHom act σ (a' l) - a' l)
        (fun j => sub_mem (sub_mem (mul_mem (bounded_C₂ _) (hs σ (ha j))) (ha j)) (hLB j))
        (fun l => sub_mem (hs σ (ha' l)) (ha' l)) (by
          rw [he'] at h0
          simp only [map_add, map_sum, map_mul, ps_R_C, hw', h1', h2] at h0
          simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (t _), ← mul_assoc]
          simp only [mul_assoc] at h0 ⊢
          linear_combination h0)
    have h4 := congrArg (auxiliaryDerivationDatum p (c k)) (h3 j)
    have h5 := congrArg (auxiliaryDerivationDatum p (c j)) (h3 k)
    have h6 : ∀ i, auxiliaryDerivationDatum p (c i) (0 : padicComplexPowerSeries p (d + 1 + e)) = 0 := fun i => by simpa using dth_C_eq_zero (c i) 0
    simp only [dth_map_sub, dth_mul_leibniz, dth_C_eq_zero, dth_polydiscAction hHT σ hσG, h6] at h4 h5
    rw [map_sub]
    linear_combination h4 - h5 + hsym
  have hΩ : auxiliaryDerivationDatum p (c k) (a j) - auxiliaryDerivationDatum p (c j) (a k) ∈ boundedFunctionSubring₂ hD hp _ :=
    sub_mem (dth_mem_B_of_mem hD hp _ (ha j)) (dth_mem_B_of_mem hD hp _ (ha k))
  rw [← sub_eq_zero]
  generalize auxiliaryDerivationDatum p (c k) (a j) - auxiliaryDerivationDatum p (c j) (a k) = Ω at key hΩ
  refine ((hD hp _).1 _ hΩ).2.2.2.2 fun ζ hζ => ?_
  obtain ⟨Hz, h1, h3⟩ := tr_fix hS hB hζ
  have hΩH := B_H hD hp hΩ
  refine TorsionPointFibre₂.tate_eq_zero_of_weight_ne_zero (H := H1 ⊓ Hz) p hp (hSA.1.inter h1) (k := 2) (by norm_num) fun σ hσ => ?_
  have h4 := congrArg (evZ p ζ) (key σ hσ.1)
  rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (mul_mem (C_mem_polydiscFunctionSubring _) (inertiaAction_mem_polydiscFunctionSubring hS σ hΩH)), evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (inertiaAction_mem_polydiscFunctionSubring hS σ hΩH),
    evZ_C₂ hS hζ, h3 σ hσ.2 _ hΩH] at h4
  rw [TorsionPointFibre₂.cyclotomicCharPow_two, sq, mul_assoc, h4]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Tr
