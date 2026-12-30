import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Substitution

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Stmt Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Act

variable {r : ℝ}

theorem cyclotomicCharPadicInt_eq_inertiaCyclotomicCharVal (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) : cyclotomicCharPadicInt p σ = inertiaCyclotomicCharVal p σ := rfl

theorem seriesGaloisAction_eq (hp3 : 3 ≤ p) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    (multFormalGroupFunctions p hp3).act σ f = subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1)
      (map (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) f) := by
  show AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ f = _
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_apply]
  rfl

theorem seriesGaloisAction_mem (hp3 : 3 ≤ p) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : MvPowerSeries (Fin 1) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    (multFormalGroupFunctions p hp3).act σ f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  (gaussNorm_formalActionOnSeries_le (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ r hr0 hr1 f hf).1

theorem smul_eq_of_pow_eq_one_of_isOneModPow {ζ : ℂ_[p]} {n : ℕ} (hζ : ζ ^ (p ^ n) = 1) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) : σ • ζ = ζ := by
  refine ((rankOneBaseCp p).chi_cyc n ζ hζ σ).trans ?_
  have h1 : PadicInt.toZModPow n ((((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
    have hk : (((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hσ
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
    exact hk
  rw [h1, ZMod.val_one_eq_one_mod]
  have hd := Nat.mod_add_div 1 (p ^ n)
  conv_rhs => rw [← pow_one ζ, ← hd, pow_add, pow_mul, hζ, one_pow, mul_one]

theorem seriesEvalCp_multFormalGroupFunctions_act (hp3 : 3 ≤ p) (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ_[p]} {n : ℕ}
    (hζ : ζ ^ (p ^ n) = 1) (hx : ‖ζ - 1‖ ≤ r) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp (ζ - 1) ((multFormalGroupFunctions p hp3).act σ f) = σ • seriesEvalCp (ζ - 1) f := by
  have hσx : σ • (ζ - 1) = ζ - 1 := by
    show MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ (ζ - 1) = ζ - 1
    rw [map_sub, map_one]
    exact congrArg (· - 1) (smul_eq_of_pow_eq_one_of_isOneModPow hζ σ hσ)
  have hιle := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one (p := p)
  have hm := (map_isom (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ)
    (fun a => (rankOneBaseCp p).isom σ a) r f hf).1
  have e0 : seriesEvalCp (ζ - 1) ((multFormalGroupFunctions p hp3).act σ f) =
      seriesEvalCp (ζ - 1) (subst (fun _ : Fin 1 =>
        (padicBinomialSeries₂ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 : MvPowerSeries (Fin 1) ℂ_[p]))
        (map (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) f :
          MvPowerSeries (Fin 1) ℂ_[p])) :=
    congrArg _ (seriesGaloisAction_eq hp3 σ f)
  rw [e0, seriesEvalCp_subst hr0 hr1 _ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.constantCoeff_binomial_sub_one _) (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_coeff_binomial_sub_one_le _) hx hm,
    seriesEvalCp_sub hx (binomialSeries_mem_tateAlgebra _ hιle _ r hr0 hr1) (one_mem _), seriesEvalCp_one,
    ev_bin hr0 hr1 hζ hx hσ, seriesEvalCp_map_toRingHom_eq_smul hx σ hσx hf]

theorem padicInertia_smul_mul_padicComplex (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b :=
  map_mul (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) a b

theorem multFormalGroupFunctions_ds_eq (hp3 : 3 ≤ p) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    (multFormalGroupFunctions p hp3).ds f = ((1 + X 0) * pderiv (R := ℂ_[p]) 0 f : MvPowerSeries (Fin 1) ℂ_[p]) :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply f

theorem one_add_X_mul_pderiv_mem_tateAlgebra (hr0 : 0 < r) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    (1 + X 0) * pderiv (R := ℂ_[p]) 0 f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  Subring.mul_mem _ (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r)) (hodgeTateJet_pderiv_mem hr0 hf).1

def seriesGaloisAction (hp3 : 3 ≤ p) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    MvPowerSeries (Fin 1) ℂ_[p] :=
  (multFormalGroupFunctions p hp3).act σ f

theorem ev_act_d (hp3 : 3 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) {ζ : ℂ_[p]} {n : ℕ}
    (hζ : ζ ^ (p ^ n) = 1) (hx : ‖ζ - 1‖ ≤ r) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ f)) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f) := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hζ
    exact zero_ne_one hζ
  have h1X : (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r)
  have hev1X : seriesEvalCp (ζ - 1) (1 + X 0 : MvPowerSeries (Fin 1) ℂ_[p]) = ζ := by
    rw [seriesEvalCp_add hx (one_mem _) (X_mem_tateAlgebraEqualRadius₄ r), seriesEvalCp_one, seriesEvalCp_X, add_sub_cancel]
  have hA : seriesGaloisAction hp3 σ f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := seriesGaloisAction_mem hp3 σ hr0.le hr1 hf
  set c : ℂ_[p] := (rankOneBaseCp p).ι ((((rankOneBaseCp p).chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) with hc
  have heq : seriesGaloisAction hp3 σ ((1 + X 0) * pderiv (R := ℂ_[p]) 0 f) =
      C c * ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ f)) := by
    have h1 := (multFormalGroupFunctions p hp3).leafDeriv_equivariant σ f
    have h2 := multFormalGroupFunctions_ds_eq hp3 f
    have h3 := multFormalGroupFunctions_ds_eq hp3 (seriesGaloisAction hp3 σ f)
    unfold seriesGaloisAction
    rw [← h2]
    exact h1.trans (congrArg _ h3)
  have e := congrArg (seriesEvalCp (ζ - 1)) heq
  have eL : seriesEvalCp (ζ - 1) (seriesGaloisAction hp3 σ ((1 + X 0) * pderiv (R := ℂ_[p]) 0 f)) =
      ζ * σ • seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 f) := by
    unfold seriesGaloisAction
    rw [seriesEvalCp_multFormalGroupFunctions_act hp3 hr0.le hr1 hζ hx σ hσ (one_add_X_mul_pderiv_mem_tateAlgebra hr0 hf),
      seriesEvalCp_mul hx h1X (hodgeTateJet_pderiv_mem hr0 hf).1, hev1X, padicInertia_smul_mul_padicComplex, smul_eq_of_pow_eq_one_of_isOneModPow hζ σ hσ]
  have eR : seriesEvalCp (ζ - 1) (C c * ((1 + X 0) * pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ f))) =
      c * (ζ * seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ f))) := by
    rw [seriesEvalCp_C_mul, seriesEvalCp_mul hx h1X (hodgeTateJet_pderiv_mem hr0 hA).1, hev1X]
  have e3 := eL.symm.trans (e.trans eR)
  have hu : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * c = 1 := by
    rw [hc, ← map_mul]
    show (rankOneBaseCp p).ι (((rankOneBaseCp p).chi σ : ℤ_[p]) * (((rankOneBaseCp p).chi σ)⁻¹ : ℤ_[p]ˣ)) = 1
    rw [Units.mul_inv, map_one]
  apply mul_left_cancel₀ hζ0
  linear_combination (-(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * e3 -
    (ζ * seriesEvalCp (ζ - 1) (pderiv (R := ℂ_[p]) 0 (seriesGaloisAction hp3 σ f))) * hu

end Act

end

end AbsoluteGrothendieck.SenDataFromTilt.J
