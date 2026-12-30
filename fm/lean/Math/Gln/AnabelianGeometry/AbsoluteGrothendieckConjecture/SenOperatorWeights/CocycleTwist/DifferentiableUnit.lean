import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ExponentialTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermRepresentation

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
open AbsoluteGrothendieck.W71.Sn (formalSeriesExp_add seriesAction_formalSeriesExp senJet_ex_const exists_formalSeriesExp_eq_one_add_mul Z_actA)

theorem hasCyclotomicDeriv_pow {z : padicInertiaSubgroup p → padicComplexPowerSeries p h} {x w : padicComplexPowerSeries p h} (hz : hasCyclotomicDeriv z x w) (n : ℕ) :
    hasCyclotomicDeriv (fun σ => z σ ^ (n + 1)) (x ^ (n + 1)) (((n : padicComplexPowerSeries p h) + 1) * x ^ n * w) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have h1 := hasCyclotomicDeriv_smul hz ih
    simp only [smul_eq_mul, ← pow_succ'] at h1
    convert h1 using 1
    push_cast
    ring

theorem hasCyclotomicDeriv_exp {z : padicInertiaSubgroup p → padicComplexPowerSeries p h} {w : padicComplexPowerSeries p h} (hz : hasCyclotomicDeriv z 0 w)
    (h0 : ∀ σ, constantCoeff (z σ) = 0) : hasCyclotomicDeriv (fun σ => formalSeriesExp (z σ)) 1 w := by
  refine ⟨?_, (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun I => ?_⟩
  · obtain ⟨K, hK, hf⟩ := hz.1
    refine ⟨K, hK, fun σ hσ h1 => ?_⟩
    obtain ⟨G, hG⟩ := exists_formalSeriesExp_eq_one_add_mul (p := p) (h := h) (a := 0) (map_zero _)
    beta_reduce
    rw [hf σ hσ h1, hG, zero_mul, add_zero]
  · let c : ℕ → ℂ_[p] := fun n => PowerSeries.coeff n (PowerSeries.exp ℂ_[p])
    have h1 := hasCyclotomicDeriv_sum (Finset.range (I.degree + 1)) fun n _ =>
      hasCyclotomicDeriv_smul (hasCyclotomicDeriv_const (p := p) (c (n + 1))) (hasCyclotomicDeriv_pow hz n)
    have e1 : ∑ n ∈ Finset.range (I.degree + 1), c (n + 1) • (0 : padicComplexPowerSeries p h) ^ (n + 1) = 0 := by simp
    have e2 : ∑ n ∈ Finset.range (I.degree + 1), ((0 : ℂ_[p]) • (0 : padicComplexPowerSeries p h) ^ (n + 1) +
        c (n + 1) • (((n : padicComplexPowerSeries p h) + 1) * 0 ^ n * w)) = w := by
      rw [Finset.sum_range_succ']
      simp [c]
    rw [e1, e2] at h1
    refine (((WithPiTopology.continuous_coeff ℂ_[p] I).tendsto w).comp h1.2).congr fun σ => ?_
    have e3 : coeff I (formalSeriesExp (z σ)) = ∑ n ∈ Finset.range (I.degree + 2), c n • coeff I (z σ ^ n) := by
      rw [formalSeriesExp, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (h0 σ))]
      refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
      by_contra hlt
      refine hn ?_
      have h2 : coeff I (z σ ^ n) = 0 := coeff_of_lt_order (lt_of_lt_of_le
        (by simp only [Finset.coe_range, Set.mem_Iio] at hlt; exact_mod_cast (by omega : I.degree < n))
        (le_order_pow_of_constantCoeff_eq_zero n (h0 σ)))
      simp only [h2, smul_zero]
    simp only [Function.comp, map_smul, map_sub, sub_zero, map_sum, e3]
    rw [Finset.sum_range_succ' _ (I.degree + 1)]
    simp [c]

def sc_b (act : OpenInertiaAction p h) (y : padicInertiaSubgroup p → Fin h → ℤ_[p]) (b : Fin h → ℂ_[p]) (σ : padicInertiaSubgroup p) : Fin h → ℂ_[p] :=
  (fun i => (rankOneBaseCp p).ι (y σ i)) + Matrix.vecMul (fun i => σ • b i) (latticeMapMatrix (openActionMatrixEntry p act σ))

theorem sc_tw (y : padicInertiaSubgroup p → Fin h → ℤ_[p]) (b : Fin h → ℂ_[p]) (σ : padicInertiaSubgroup p) :
    MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ (formalSeriesExp (lg p b)) =
      formalSeriesExp (lg p (sc_b act y b σ)) := by
  rw [sc_th_ex, seriesAction_formalSeriesExp _ _ (constantCoeff_logForm _), act_logForm, ← formalSeriesExp_add (constantCoeff_logForm _) (constantCoeff_logForm _), ← logForm_add]
  rfl

theorem hasCyclotomicDeriv_twisted_exp_logForm {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} {b a : Fin h → ℂ_[p]} (hb : hasCyclotomicDeriv (sc_b act y b) b a) :
    hasCyclotomicDeriv (fun σ => MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ (formalSeriesExp (lg p b)))
      (formalSeriesExp (lg p b)) (lg p a * formalSeriesExp (lg p b)) := by
  have h1 := hasCyclotomicDeriv_add (hasCyclotomicDeriv_map (logFormLinear p h) continuous_logFormLinear hb) (hasCyclotomicDeriv_const (p := p) (-lg p b))
  rw [show logFormLinear p h b + -lg p b = 0 from add_neg_cancel _, add_zero] at h1
  have h0 : ∀ σ, constantCoeff (logFormLinear p h (sc_b act y b σ) + -lg p b) = 0 := fun σ => by
    rw [map_add, map_neg, constantCoeff_logForm, neg_zero, add_zero]
    exact constantCoeff_logForm _
  have h2 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_exp h1 h0) (hasCyclotomicDeriv_const (p := p) (formalSeriesExp (lg p b)))
  rw [one_smul, smul_zero, add_zero] at h2
  refine hasCyclotomicDeriv_congr (K := ⊤) isOpen_univ (fun σ _ => ?_) h2
  rw [sc_tw, smul_eq_mul, ← formalSeriesExp_add (h0 σ) (constantCoeff_logForm b), neg_add_cancel_right]
  rfl

theorem sc_exists_b {H : Subgroup (padicInertiaSubgroup p)} {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} (hL : Lat p act N)
    (hy : Coc p act H y) : ∃ b a : Fin h → ℂ_[p], hasCyclotomicDeriv (sc_b act y b) b a := by
  obtain ⟨T, hS⟩ := exists_sen_matrix p h 1 _ N _ (lat_restrictToOpenSubgroup hL) (rankOne_module_of_cocycle hL hy)
  obtain ⟨u, hu, h0⟩ := sc_unit hS
  have h1 := hasCyclotomicDeriv_congr (a' := fun σ => MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ (u 0))
    hy.1 (fun σ hσ => by
      rw [res_actV hσ]
      simp [semilinearVectorAction₂, cocycleOverPadicComplex, Matrix.mulVec, dotProduct])
    (hasCyclotomicDeriv_map (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : Fin 1 => padicComplexPowerSeries p h) 0) (continuous_apply 0) hu)
  simp only [LinearMap.proj_apply] at h1
  generalize u 0 = f at h0 h1
  generalize SenOperatorOnVectors p N T u 0 = g at h1
  let b : Fin h → ℂ_[p] := fun j => (coeff 0 f)⁻¹ • coeff (Finsupp.single j 1) f
  have hc0 : ∀ x : Fin h → ℂ_[p], coeff 0 (formalSeriesExp (lg p x)) = 1 := fun x => senJet_ex_const (constantCoeff_logForm x)
  have hZ : mvSeriesVanishesToOrder 1 (f - C (coeff 0 f) * formalSeriesExp (lg p b)) := fun I hI => by
    rw [map_sub, coeff_C_mul, sub_eq_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI with h2 | h2
    · rw [AbsoluteGrothendieck.W71.Sn.multiIndexTotalDegree_eq_degree₅, Finsupp.degree_eq_zero_iff] at h2
      rw [h2, hc0, mul_one]
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff I).1 h2
      rw [sc_ex_lin]
      exact (mul_inv_cancel_left₀ h0 _).symm
  have hG : ∀ σ I, multiIndexTotalDegree I ≤ 1 → coeff I (MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * semilinearSeriesAction₂ p act σ f) =
      σ • coeff 0 f * coeff I (formalSeriesExp (lg p (sc_b act y b σ))) := fun σ I hI => by
    have h2 := mvSeriesVanishesToOrder_mul_left 1 (MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ))) _ (Z_actA 1 act σ _ hZ)
    rw [action_eq_powerSeriesActionRingHom, map_sub, map_mul, powerSeriesActionRingHom_C, ← action_eq_powerSeriesActionRingHom, ← action_eq_powerSeriesActionRingHom, mul_sub,
      mul_left_comm, sc_tw] at h2
    rw [Z_coeff_eq 1 h2 hI, coeff_C_mul]
  have hc := fun I => hasCyclotomicDeriv_map (coeff I) (WithPiTopology.continuous_coeff ℂ_[p] I) h1
  refine ⟨b, _, hasCyclotomicDeriv_pi fun j => hasCyclotomicDeriv_congr (K := ⊤) isOpen_univ (fun σ _ => ?_)
    (hasCyclotomicDeriv_smul (hasCyclotomicDeriv_inv h0 (hc 0)) (hc (Finsupp.single j 1)))⟩
  have h3 : σ • coeff 0 f ≠ 0 := (map_ne_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).2 h0
  rw [hG σ 0 (by simp [multiIndexTotalDegree]), hG σ _ (by simp [multiIndexTotalDegree]), hc0, sc_ex_lin, mul_one, smul_eq_mul,
    inv_mul_cancel_left₀ h3]

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
