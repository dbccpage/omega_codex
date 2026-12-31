import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Quotient

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finsupp

noncomputable section

theorem choose_neg_one {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Ring.choose (-1 : ℤ_[p]) m = (-1) ^ m := by
  induction m with
  | zero => rw [Ring.choose_zero_right, pow_zero]
  | succ m ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ_[p]) m
    rw [neg_add_cancel, Ring.choose_zero_succ, ih] at h
    rw [pow_succ]
    linear_combination -h

theorem norm_rankOneBaseCp_coe {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ = ‖x‖ :=
  ((AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq_norm _).trans PadicInt.norm_def.symm

theorem kummerCocycleDerivEqLog_holds : KummerCocycleDerivEqNegSmulLog := by
  intro p _ hp3 k hk T hT i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have := padicInt_nhdsNE_one_neBot (p := p)
  set lam : ℂ_[p] := -((p : ℂ_[p]) ^ k)⁻¹ with hlam
  have hs : (multFormalGroupFunctions p hp3).sF = AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog := rfl
  have hone : (1 : Matrix (Fin 1) (Fin 1) (padicIntSeries p)) 0 0 = 1 := Matrix.one_apply_eq 0
  rw [hs]
  change @Eq (MvPowerSeries (Fin 1) ℂ_[p]) (T 0 0)
    ((MvPowerSeries.C lam : MvPowerSeries (Fin 1) ℂ_[p]) * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog)
  refine finOne_ext_coeff_single (R := ℂ_[p]) fun n => ?_
  have hT' := hT 0 0 (single 0 n)
  simp only [hone, kummerCocycle] at hT'
  have hval : coeff (single (0 : Fin 1) n)
      ((MvPowerSeries.C lam : MvPowerSeries (Fin 1) ℂ_[p]) * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog) =
        lam * (if n = 0 then 0 else (-1) ^ (n + 1) / (n : ℂ_[p])) := by
    rw [coeff_C_mul, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog_coeff_single]
  refine Eq.trans ?_ hval.symm
  refine tendsto_nhds_unique hT' ?_
  rcases n with _ | m
  · have hz : ∀ a : ℤ_[p], ((rankOneBaseCp p).ι (a - 1))⁻¹ * (rankOneBaseCp p).ι (coeff (single (0 : Fin 1) 0)
        (padicBinomialSeries₂ (RingHom.id ℤ_[p]) (oneSubDivPow p k a) - 1)) = 0 := by
      intro a
      have hc0 : coeff (single (0 : Fin 1) 0) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) (oneSubDivPow p k a) - 1) = 0 := by
        rw [single_zero, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]
      rw [hc0, map_zero, mul_zero]
    simp only [hz, ↓reduceIte, mul_zero]
    exact tendsto_const_nhds
  · have hev : ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), lam * ((m : ℂ_[p]) + 1)⁻¹ *
          (rankOneBaseCp p).ι (Ring.choose (oneSubDivPow p k a - 1) m) =
        ((rankOneBaseCp p).ι (a - 1))⁻¹ * (rankOneBaseCp p).ι (coeff (single (0 : Fin 1) (m + 1))
          (padicBinomialSeries₂ (RingHom.id ℤ_[p]) (oneSubDivPow p k a) - 1)) := by
      filter_upwards [(eventually_pow_dvd_one_sub (p := p) k).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with a ha ha1
      have ha1' : a ≠ 1 := ha1
      have hspec := pow_mul_oneSubDivPow k a ha
      generalize oneSubDivPow p k a = c at hspec ⊢
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hspec
        exact ha1' (sub_eq_zero.1 hspec.symm).symm
      have hsm := Ring.choose_smul_choose c (show 1 ≤ m + 1 by omega)
      rw [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, Nat.cast_one,
        nsmul_eq_mul] at hsm
      have hcoef : coeff (single (0 : Fin 1) (m + 1)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c - 1) =
          Ring.choose c (m + 1) := by
        rw [map_sub, coeff_single_padicBinomialSeries, coeff_one, if_neg (by simp), sub_zero, RingHom.id_apply]
      rw [hcoef]
      have hι1 := congrArg (rankOneBaseCp p).ι hsm
      have hι2 := congrArg (rankOneBaseCp p).ι hspec
      simp only [map_mul, map_natCast, map_pow, map_sub, map_one] at hι1 hι2
      have hx : (rankOneBaseCp p).ι c ≠ 0 := by
        intro h0
        have := norm_rankOneBaseCp_coe c
        rw [h0, norm_zero] at this
        exact hc0 (norm_eq_zero.1 this.symm)
      have hP : ((p : ℂ_[p]) ^ k) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      have hN : ((m : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have ha_eq : (rankOneBaseCp p).ι (a - 1) = -((p : ℂ_[p]) ^ k * (rankOneBaseCp p).ι c) := by
        rw [map_sub, map_one, hι2]
        ring
      rw [ha_eq, hlam]
      push_cast at hι1
      field_simp
      linear_combination hι1
    have hcont : Continuous fun y : ℤ_[p] => (rankOneBaseCp p).ι (Ring.choose y m) := by
      have he : (fun y : ℤ_[p] => (rankOneBaseCp p).ι (Ring.choose y m)) =
          fun y => (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.binomialPolynomial ℂ_[p] m).eval ((rankOneBaseCp p).ι y) :=
        funext fun y => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.map_choose_eq_eval_binomialPolynomial _ y m
      rw [he]
      exact (Polynomial.continuous _).comp (rankOneBaseCp p).ι_cont
    have hkq : Tendsto (fun a => oneSubDivPow p k a - 1) (𝓝[≠] (1 : ℤ_[p])) (𝓝 (0 - 1)) :=
      ((tendsto_oneSubDivPow_nhds_one k).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    have hlim := (tendsto_const_nhds (x := lam * ((m : ℂ_[p]) + 1)⁻¹)).mul
      ((hcont.tendsto _).comp hkq)
    have hval : lam * ((m : ℂ_[p]) + 1)⁻¹ * (rankOneBaseCp p).ι (Ring.choose ((0 : ℤ_[p]) - 1) m) =
        lam * (if m + 1 = 0 then 0 else (-1) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℂ_[p])) := by
      rw [zero_sub, choose_neg_one, if_neg (Nat.succ_ne_zero m), map_pow, map_neg, map_one]
      have hN : ((m : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      push_cast
      field_simp
      ring
    rw [← hval]
    exact hlim.congr' hev

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
