import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DensePowers

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicIntBinomialPow_eq_binomialSeriesEval (u a : ℤ_[p]) : padicIntBinomialPow p u a = binomialSeriesEval (RingHom.id ℤ_[p]) (u - 1) a :=
  rfl

theorem add_two_le_three_pow (v : ℕ) (hv : 1 ≤ v) : v + 2 ≤ 3 ^ v := by
  induction v with
  | zero => omega
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; norm_num
    · have := ih h; rw [pow_succ]; omega

theorem zpow_le_padicInt_norm_natCast (hp3 : 3 ≤ p) (n : ℕ) (hn : 2 ≤ n) :
    (p : ℝ) ^ (-((n : ℤ) - 2)) ≤ ‖(n : ℤ_[p])‖ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have e1 : ‖(n : ℤ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← PadicInt.padic_norm_e_of_padicInt]; push_cast; rfl
  rw [e1, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast (show n ≠ 0 by omega)),
    Padic.valuation_natCast]
  have hvn : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hv : padicValNat p n + 2 ≤ n := by
    set v := padicValNat p n
    rcases Nat.eq_zero_or_pos v with h | h
    · omega
    · have h3 : 3 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp3 v
      have := add_two_le_three_pow v h
      omega
  exact zpow_le_zpow_right₀ hp1 (by omega)

theorem padicIntPowLogProps_holds : padicIntPowLogProps p := by
  intro hp3 u L hL hu
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht0 : 0 < ‖u - 1‖ := by rw [hu]; positivity
  have htp : ‖u - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hu, zpow_neg, zpow_natCast]
    exact inv_anti₀ hp0 (by simpa using pow_le_pow_right₀ hp1.le hL)
  have hT1 : ‖u - 1‖ < 1 := lt_of_le_of_lt htp (inv_lt_one_of_one_lt₀ hp1)
  have hι : ∀ x : ℤ_[p], ‖(RingHom.id ℤ_[p]) x‖ ≤ 1 := fun x => PadicInt.norm_le_one x
  have hιc : Continuous (RingHom.id ℤ_[p]) := continuous_id
  have hfun : padicIntBinomialPow p u = binomialSeriesEval (RingHom.id ℤ_[p]) (u - 1) := rfl
  have hnat : ∀ n : ℕ, padicIntBinomialPow p u (n : ℤ_[p]) = u ^ n := fun n => by
    rw [hfun, binomialSeriesEval_nat, add_sub_cancel]
  have hadd : ∀ a b : ℤ_[p], padicIntBinomialPow p u (a + b) = padicIntBinomialPow p u a * padicIntBinomialPow p u b :=
    fun a b => by rw [hfun]; exact binomialSeriesEval_add _ hι hιc hT1 a b
  have hnorm : ∀ a : ℤ_[p], ‖padicIntBinomialPow p u a - 1‖ = ‖a‖ * ‖u - 1‖ := by
    intro a
    rw [hfun, binomialSeriesEval_sub_one _ hι hT1]
    have hS : Summable (fun k : ℕ => (RingHom.id ℤ_[p]) (Ring.choose a (k + 1)) * (u - 1) ^ (k + 1)) :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg _) hT1).comp_injective (add_left_injective 1))
        (fun k => norm_ringChoose_mul_pow_le _ hι (u - 1) a (k + 1))
    rw [hS.tsum_eq_zero_add]
    simp only [RingHom.id_apply, zero_add, pow_one, Ring.choose_one_right]
    have htail : ‖∑' k : ℕ, Ring.choose a (k + 1 + 1) * (u - 1) ^ (k + 1 + 1)‖ ≤
        ‖a‖ * ‖u - 1‖ * (p : ℝ)⁻¹ := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun k => ?_)
      have hid := choose_id a (k + 1)
      have hk := zpow_le_padicInt_norm_natCast hp3 (k + 2) (by omega)
      have hkpos : 0 < ‖((k + 2 : ℕ) : ℤ_[p])‖ := lt_of_lt_of_le (by positivity) hk
      have hch : ‖Ring.choose a (k + 1 + 1)‖ ≤ ‖a‖ / ‖((k + 2 : ℕ) : ℤ_[p])‖ := by
        rw [le_div_iff₀ hkpos, mul_comm, ← norm_mul]
        have e : ((k + 2 : ℕ) : ℤ_[p]) = ((k + 1 + 1 : ℕ) : ℤ_[p]) := rfl
        rw [e, hid, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
      rw [norm_mul, norm_pow]
      have e2 : (p : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) - 2)) = ((p : ℝ)⁻¹) ^ k := by
        rw [show -(((k + 2 : ℕ) : ℤ) - 2) = -(k : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          inv_pow]
      calc ‖Ring.choose a (k + 1 + 1)‖ * ‖u - 1‖ ^ (k + 1 + 1)
          ≤ ‖a‖ / ‖((k + 2 : ℕ) : ℤ_[p])‖ * ‖u - 1‖ ^ (k + 1 + 1) := by gcongr
        _ = ‖a‖ * ‖u - 1‖ * (‖u - 1‖ ^ (k + 1) / ‖((k + 2 : ℕ) : ℤ_[p])‖) := by ring
        _ ≤ ‖a‖ * ‖u - 1‖ * (p : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hkpos]
          calc ‖u - 1‖ ^ (k + 1) ≤ ((p : ℝ)⁻¹) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) htp _
            _ = (p : ℝ)⁻¹ * (p : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) - 2)) := by rw [e2, pow_succ']
            _ ≤ (p : ℝ)⁻¹ * ‖((k + 2 : ℕ) : ℤ_[p])‖ := by gcongr
    by_cases ha : a = 0
    · subst ha
      simp only [norm_zero, zero_mul] at htail ⊢
      rw [zero_add]
      exact le_antisymm htail (norm_nonneg _)
    · have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hlt : ‖∑' k : ℕ, Ring.choose a (k + 1 + 1) * (u - 1) ^ (k + 1 + 1)‖ < ‖a * (u - 1)‖ := by
        rw [norm_mul]
        refine lt_of_le_of_lt htail ?_
        have : ‖a‖ * ‖u - 1‖ * (p : ℝ)⁻¹ < ‖a‖ * ‖u - 1‖ * 1 :=
          mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hp1) (by positivity)
        simpa using this
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_mul]
  refine ⟨hnat, hadd, hnorm, ?_⟩
  set B : Set ℤ_[p] := {x | ‖x - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ))} with hB
  have hfc : Continuous (padicIntBinomialPow p u) := by rw [hfun]; exact binomialSeriesEval_cont _ hι hιc hT1
  have hf0 : padicIntBinomialPow p u 0 = 1 := by
    have := hnat 0; rw [Nat.cast_zero, pow_zero] at this; exact this
  have hinj : Function.Injective (padicIntBinomialPow p u) := by
    intro a b hab
    have h1 : padicIntBinomialPow p u (b - a) = 1 := by
      have e1 : padicIntBinomialPow p u (b - a) * padicIntBinomialPow p u a = padicIntBinomialPow p u b := by
        rw [← hadd]; congr 1; ring
      have e2 : padicIntBinomialPow p u (-a) * padicIntBinomialPow p u a = 1 := by rw [← hadd, neg_add_cancel, hf0]
      calc padicIntBinomialPow p u (b - a) = padicIntBinomialPow p u (b - a) * (padicIntBinomialPow p u a * padicIntBinomialPow p u (-a)) := by
            rw [mul_comm (padicIntBinomialPow p u a), e2, mul_one]
        _ = padicIntBinomialPow p u b * padicIntBinomialPow p u (-a) := by rw [← mul_assoc, e1]
        _ = 1 := by rw [← hab, mul_comm, e2]
    have h2 := hnorm (b - a)
    rw [h1, sub_self, norm_zero] at h2
    have : ‖b - a‖ = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact h
      · exact absurd h ht0.ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  have hmemB : ∀ a, padicIntBinomialPow p u a ∈ B := fun a => by
    show ‖padicIntBinomialPow p u a - 1‖ ≤ _
    rw [hnorm, ← hu]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)
  have hsurj : ∀ x ∈ B, ∃ a, padicIntBinomialPow p u a = x := by
    intro x hx
    have hcl : IsClosed (Set.range (padicIntBinomialPow p u)) := (isCompact_range hfc).isClosed
    have hmem : x ∈ closure (Set.range (padicIntBinomialPow p u)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
      obtain ⟨n, hn⟩ := AbsoluteGrothendieck.SenOperatorRankOne.A.natPowersApproximate_holds p hp3 u x htp (by rw [hu]; exact hx) N
      refine ⟨u ^ n, ⟨(n : ℤ_[p]), hnat n⟩, ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt hn ?_
      calc ‖u - 1‖ * ((p : ℝ) ^ N)⁻¹ ≤ 1 * ((p : ℝ) ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right hT1.le (by positivity)
        _ = ((p : ℝ)⁻¹) ^ N := by rw [one_mul, inv_pow]
        _ < ε := hN
    rw [hcl.closure_eq] at hmem
    exact hmem
  have hbij : ∀ x : B, ∃! a, padicIntBinomialPow p u a = x := fun x => by
    obtain ⟨a, ha⟩ := hsurj x.1 x.2
    exact ⟨a, ha, fun b hb => hinj (hb.trans ha.symm)⟩
  let e : ℤ_[p] ≃ B :=
    { toFun := fun a => ⟨padicIntBinomialPow p u a, hmemB a⟩
      invFun := fun x => Classical.choose (hsurj x.1 x.2)
      left_inv := fun a => hinj (Classical.choose_spec (hsurj _ (hmemB a)))
      right_inv := fun x => Subtype.ext (Classical.choose_spec (hsurj x.1 x.2)) }
  have hec : Continuous e := hfc.subtype_mk _
  let h := hec.homeoOfEquivCompactToT2
  have hh : ∀ a, (h a : ℤ_[p]) = padicIntBinomialPow p u a := fun a => rfl
  classical
  let lg : ℤ_[p] → ℤ_[p] := fun x => if hx : x ∈ B then h.symm ⟨x, hx⟩ else 0
  have hBo : IsOpen B := by
    have : B = Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(L : ℤ))) := by
      ext x; simp [hB, dist_eq_norm]
    rw [this]; exact IsUltrametricDist.isOpen_closedBall _ (by positivity)
  have hBc : IsClosed B := by
    have : B = Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(L : ℤ))) := by
      ext x; simp [hB, dist_eq_norm]
    rw [this]; exact Metric.isClosed_closedBall
  have hlgc : Continuous lg := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ B
    · have hcon : ContinuousOn lg B := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : B.domRestrict lg = fun y : B => h.symm y := by
          funext y; simp [lg, Set.domRestrict, y.2]
        rw [this]; exact h.symm.continuous
      exact hcon.continuousAt (hBo.mem_nhds hx)
    · have hev : lg =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hBc.isOpen_compl.mem_nhds hx] with y hy
        have hy' : y ∉ B := hy
        show lg y = 0
        exact dif_neg hy'
      exact (continuousAt_const).congr hev.symm
  refine ⟨lg, hlgc, fun x hx => ?_, fun a => ?_⟩
  · have e1 : lg x = h.symm ⟨x, hx⟩ := dif_pos hx
    rw [e1, ← hh, h.apply_symm_apply]
  · have e1 : lg (padicIntBinomialPow p u a) = h.symm ⟨padicIntBinomialPow p u a, hmemB a⟩ := dif_pos (hmemB a)
    have : (⟨padicIntBinomialPow p u a, hmemB a⟩ : B) = h a := Subtype.ext (hh a).symm
    rw [e1, this, h.symm_apply_apply]

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
