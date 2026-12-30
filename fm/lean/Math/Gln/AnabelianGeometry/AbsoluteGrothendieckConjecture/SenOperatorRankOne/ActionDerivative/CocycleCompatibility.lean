import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.FunctionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.CoefficientwiseLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

namespace AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

open MvPowerSeries Finsupp Filter Topology AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem padicInt_nhdsNE_one_neBot₂ : (𝓝[≠] (1 : ℤ_[p])).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨1 + (p : ℤ_[p]) ^ n, ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have h' : (p : ℤ_[p]) ^ n = 0 := by linear_combination h
    exact pow_ne_zero _ hp0 h'
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_pow, PadicInt.norm_p]
    exact hn

theorem eventually_isOneModPow_and_ne_one (m : ℕ) : ∀ᶠ b in 𝓝[≠] (1 : ℤ_[p]), isOneModPow p m b ∧ b ≠ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ᶠ b in 𝓝[≠] (1 : ℤ_[p]), isOneModPow p m b := by
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (Metric.closedBall_mem_nhds (1 : ℤ_[p]) (zpow_pos hp (-(m : ℤ)))) fun b hb => ?_)
    exact (AbsoluteGrothendieck.SenOperatorRankOne.A.isOneModPow_iff_mem_closedBall p m b).2 hb
  filter_upwards [h1, self_mem_nhdsWithin] with b hb hb1
  exact ⟨hb, hb1⟩

theorem iota_sub_tendsto :
    Tendsto (fun b : ℤ_[p] => (rankOneBaseCp p).ι (b - 1)) (𝓝[≠] 1) (𝓝 0) := by
  have h := (((rankOneBaseCp p).ι_cont.comp (continuous_sub_right (1 : ℤ_[p]))).tendsto 1)
  simp only [Function.comp_apply, sub_self, map_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_coeff_subst_binomial_sub_one (f : MvPowerSeries (Fin 1) ℂ_[p]) (I : Fin 1 →₀ ℕ) :
    Tendsto (fun b : ℤ_[p] => coeff I (subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1) f))
      (𝓝[≠] 1) (𝓝 (coeff I f)) := by
  have h := tendsto_const_nhds (x := coeff I f) |>.add
    ((iota_sub_tendsto p).mul (tendsto_coeff_binomialSubst_diffQuot p f I))
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : (rankOneBaseCp p).ι (b - 1) ≠ 0 := by
    intro h0
    apply hb
    have : b - 1 = 0 := rankOneBaseCp_iota_injective p (by rw [h0, map_zero])
    exact sub_eq_zero.mp this
  rw [mul_inv_cancel_left₀ hb', map_sub, add_sub_cancel]

theorem map_binomialSubstPadicInt_eq_subst (a : ℤ_[p]) (f : padicIntSeries p) :
    MvPowerSeries.map (rankOneBaseCp p).ι (binomialSubstPadicInt p a f) =
      subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1) (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  refine (map_subst (AbsoluteGrothendieck.SenOperatorRankOne.A.hasSubst_padicInt_binomial_sub_one p a) (h := (rankOneBaseCp p).ι) f).trans ?_
  congr 1
  funext i
  rw [map_sub, map_one]
  congr 1

theorem map_cocycle_mul_eq_mul_subst {R m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) (a b : ℤ_[p]) (ha : isOneModPow p m0 a) (hb : isOneModPow p m0 b) :
    (U (a * b)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      (U a).map (MvPowerSeries.map (rankOneBaseCp p).ι) *
        ((U b).map (MvPowerSeries.map (rankOneBaseCp p).ι)).map
          (fun f => subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1) f) := by
  rw [hG.2.2.1 _ _ ha hb, Matrix.map_mul, Matrix.map_map]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Function.comp_apply]
  exact map_binomialSubstPadicInt_eq_subst p a _

theorem cocycle_mul_subst_deriv_eq {R m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) (T : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p]))
    (hS : ∀ i j I, Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ *
      (rankOneBaseCp p).ι (coeff I (U a i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)))
      (𝓝[≠] 1) (𝓝 (coeff I (T i j))))
    (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (hσ : isOneModPow p m0 (cyclotomicCharPadicInt p σ)) :
    (U (cyclotomicCharPadicInt p σ)).map (MvPowerSeries.map (rankOneBaseCp p).ι) *
        T.map (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ) =
      ((U (cyclotomicCharPadicInt p σ)).map (MvPowerSeries.map (rankOneBaseCp p).ι)).map
          (fun f => mulFormalLog * mulInvariantDerivation f) +
        T * (U (cyclotomicCharPadicInt p σ)).map (MvPowerSeries.map (rankOneBaseCp p).ι) := by
  have := padicInt_nhdsNE_one_neBot₂ p
  set a := cyclotomicCharPadicInt p σ with ha
  set Uc : ℤ_[p] → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) ℂ_[p]) :=
    fun b => (U b).map (MvPowerSeries.map (rankOneBaseCp p).ι) with hUc
  set S : ℤ_[p] → MvPowerSeries (Fin 1) ℂ_[p] → MvPowerSeries (Fin 1) ℂ_[p] :=
    fun b f => subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1) f with hSdef
  have hfix : ∀ i j I, σ • coeff I (T i j) = coeff I (T i j) := by
    intro i j I
    have hc : Continuous fun y : ℂ_[p] => σ • y :=
      (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ ℂ_[p] σ)
        fun y => (rankOneBaseCp p).isom σ y).continuous
    have hq : ∀ x y : ℤ_[p], σ • (((rankOneBaseCp p).ι x)⁻¹ * (rankOneBaseCp p).ι y) =
        ((rankOneBaseCp p).ι x)⁻¹ * (rankOneBaseCp p).ι y := fun x y => by
      show MulSemiringAction.toRingHom _ ℂ_[p] σ (((rankOneBaseCp p).ι x)⁻¹ * (rankOneBaseCp p).ι y) = _
      rw [map_mul, map_inv₀, MulSemiringAction.toRingHom_apply,
        MulSemiringAction.toRingHom_apply, ι_fix, ι_fix]
    exact tendsto_nhds_unique ((hc.tendsto _).comp (hS i j I))
      ((hS i j I).congr fun b => (hq _ _).symm)
  have hact : T.map (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ) = T.map (S a) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply]
    rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_apply]
    have h : MvPowerSeries.map (MulSemiringAction.toRingHom _ ℂ_[p] σ) (T i j) = T i j := by
      ext I
      rw [coeff_map, MulSemiringAction.toRingHom_apply]
      exact hfix i j I
    rw [h]
    rfl
  rw [hact]
  have hg : ∀ b, constantCoeff (padicBinomialSeries₂ (rankOneBaseCp p).ι b - 1) = 0 := fun b => by
    rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]
  have hid : ∀ b, isOneModPow p m0 b →
      Uc a * (((rankOneBaseCp p).ι (b - 1))⁻¹ • (Uc b - 1)).map (S a) =
        (((rankOneBaseCp p).ι (b - 1))⁻¹ • (Uc b - 1)) * (Uc a).map (S b) +
          ((rankOneBaseCp p).ι (b - 1))⁻¹ • ((Uc a).map (S b) - Uc a) := by
    intro b hb
    rw [hSdef, map_subst_smul_sub_one (hasSubst_padicBinomialSeries_sub_one (rankOneBaseCp p).ι a), Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add, mul_sub, mul_one, sub_mul, one_mul]
    congr 1
    have h1 := map_cocycle_mul_eq_mul_subst p hG a b hσ hb
    have h2 := map_cocycle_mul_eq_mul_subst p hG b a hb hσ
    rw [mul_comm b a] at h2
    rw [hUc]
    simp only at h1 h2 ⊢
    rw [← h1, ← h2]
    abel
  have L1 : matrixCoeffwiseTendsto (𝓝[≠] 1) (fun b => ((rankOneBaseCp p).ι (b - 1))⁻¹ • (Uc b - 1)) T := by
    intro i j I
    refine (hS i j I).congr fun b => ?_
    have e : Uc b - 1 = (U b - 1).map (MvPowerSeries.map (rankOneBaseCp p).ι) := by
      rw [hUc]
      simp only
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
    simp only [e, Matrix.smul_apply, Matrix.map_apply, coeff_smul, coeff_map,
      Matrix.sub_apply]
  have L2 : matrixCoeffwiseTendsto (𝓝[≠] 1) (fun b => Uc a * (((rankOneBaseCp p).ι (b - 1))⁻¹ • (Uc b - 1)).map (S a))
      (Uc a * T.map (S a)) :=
    matrixCoeffwiseTendsto_mul (matrixCoeffwiseTendsto_const _) (matrixCoeffwiseTendsto_subst (hg a) L1)
  have L3 : matrixCoeffwiseTendsto (𝓝[≠] 1) (fun b => (Uc a).map (S b)) (Uc a) := by
    intro i j I
    simp only [Matrix.map_apply]
    exact tendsto_coeff_subst_binomial_sub_one p _ I
  have L4 : matrixCoeffwiseTendsto (𝓝[≠] 1) (fun b => ((rankOneBaseCp p).ι (b - 1))⁻¹ • ((Uc a).map (S b) - Uc a))
      ((Uc a).map fun f => mulFormalLog * mulInvariantDerivation f) := by
    intro i j I
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, coeff_smul]
    exact tendsto_coeff_binomialSubst_diffQuot p _ I
  have L5 := matrixCoeffwiseTendsto_add (matrixCoeffwiseTendsto_mul L1 L3) L4
  refine Matrix.ext fun i j => MvPowerSeries.ext fun I => ?_
  refine tendsto_nhds_unique (L2 i j I) ?_
  rw [add_comm]
  refine (L5 i j I).congr' ?_
  filter_upwards [eventually_isOneModPow_and_ne_one p m0] with b hb
  rw [hid b hb.1]

theorem cocycle_deriv_commutes_with_action : cocycleDerivCommutes := by
  intro p _ _ R m0 U hG T _ hS σ hσ
  exact cocycle_mul_subst_deriv_eq p hG T hS σ hσ

end

end AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative
