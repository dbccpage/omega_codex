import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.ShiftedLineBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.NumeratorFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma list_int {X : Type} (l : List X) (f : X → ℝ → ℝ) (b : ℝ)
    (h : ∀ a ∈ l, Continuous (f a) ∧ (∀ t, 0 ≤ f a t) ∧ Integrable (f a) ∧ ∫ t, f a t ≤ b) :
    Continuous (fun t => (l.map fun a => f a t).sum) ∧ (∀ t, 0 ≤ (l.map fun a => f a t).sum) ∧
      Integrable (fun t => (l.map fun a => f a t).sum) ∧ ∫ t, (l.map fun a => f a t).sum ≤ l.length * b := by
  induction l with
  | nil => simp [continuous_const]
  | cons x l ih =>
    obtain ⟨a1, a2, a3, a4⟩ := h x (by simp)
    obtain ⟨b1, b2, b3, b4⟩ := ih fun a ha => h a (by simp [ha])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    refine ⟨a1.add b1, fun t => add_nonneg (a2 t) (b2 t), a3.add b3, ?_⟩
    rw [integral_add a3 b3]; linarith

lemma cap_shift {A : ℝ} (hA : 0 < A) (s o : ℝ) (hs : s = 1 ∨ s = -1) :
    Continuous (fun t => cap A (o + s * t)) ∧ (∀ t, 0 ≤ cap A (o + s * t)) ∧ Integrable (fun t => cap A (o + s * t)) ∧
      ∫ t, cap A (o + s * t) ≤ A * (4 * Real.log (1 + 1 / A) + 4 * Real.pi) := by
  obtain ⟨h1, h2, h3, h4⟩ := cap_int hA
  refine ⟨h1.comp (by fun_prop), fun t => h2 _, ?_⟩
  rcases hs with rfl | rfl
  · simp only [one_mul]
    exact ⟨h3.comp_add_left o, le_of_eq_of_le (integral_add_left_eq_self (cap A) o) h4⟩
  · simp only [neg_one_mul, ← sub_eq_add_neg]
    exact ⟨h3.comp_sub_left o, le_of_eq_of_le (integral_sub_left_eq_self (cap A) volume o) h4⟩

lemma rng_meas (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact measurableSet_Icc
  · have h1 : IsClosed {t : ℝ | |t| ≤ 3 * W.H c i} := isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {t : ℝ | |t - z.im| ≤ 3 * W.H c i} := isClosed_le (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet

lemma log_T_rpow (e₁ : ℝ) (hA : W.Ax c) : Real.log (W.T i ^ e₁) = e₁ * W.𝓛 i := by
  rw [Real.log_rpow (by linarith [hA.T1 i])]; rfl

end ArtinGaloisProofs.NumeratorFactorBound

open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.NumeratorFactorBound in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.MeanValueTheory.numeratorApproximation_holds : ArtinGalois.MeanValueTheory.NumeratorFactorReduction := by
  intro hT h61a h61b c
  obtain ⟨hAP, -, hC, hV, -, -, -⟩ := hT
  have hM : MeanValueSeriesProperties.Mono := hAP.1
  obtain ⟨g, hg⟩ := kern_ex hC
  obtain ⟨Cm, hCm⟩ := h61a c
  obtain ⟨hth, hth1⟩ := theta_bd c
  set n := ⌈c.C + 1⌉₊ with hn
  set P := 4 * n with hP
  obtain ⟨K₀, hK₀p, hK₀⟩ := hg.quad 0 1
  obtain ⟨Kg, hKgp, hKg⟩ := hg.quad P 1
  obtain ⟨K', hK'p, hK'⟩ := hg.2.2.2 1 1
  set D₀ := 3 * c.C₁ * P + Cm with hD₀
  refine ⟨P, max 0 (4 * D₀ / c.ϑ), fun e₁ he => ⟨0, fun B W _ hA nB => ?_⟩⟩
  have he0 : 0 ≤ e₁ := (le_max_left _ _).trans he
  have heD : D₀ - e₁ * (c.ϑ / 4) ≤ 0 := by
    have := (div_le_iff₀ hth).1 ((le_max_right _ _).trans he)
    linarith
  intro ε hε
  set ε' := ε / 4 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨K1, T1, hK1p, h1⟩ := (hCm B W hA).1
  obtain ⟨K2, T2, hK2p, h2⟩ := h61b B c W hA ε' hε'0
  obtain ⟨T3, h3⟩ := hA.a4.b43 c.C₁ (ε' / 4) (by positivity)
  obtain ⟨Kb, n', hn', hKbp, hKb⟩ := exists_norm_DH_le_away_from_pole hA
  obtain rfl : n' = n := hn'
  set Kd := (2 * Real.pi)⁻¹ * ((4 / c.ϑ) * Kb * Kg * Real.pi) with hKd
  set K4 := K2 * Real.exp (12 * e₁) * K' with hK4
  have hKdp : 0 < Kd := by positivity
  have hK4p : 0 < K4 := by positivity
  set K5 := K1 / K4 with hK5
  have hK5p : 0 < K5 := by positivity
  set K6 := Real.log (1 + K5) + |Cm| with hK6
  have hK6p : 0 ≤ K6 := add_nonneg (Real.log_nonneg (by linarith)) (abs_nonneg _)
  set IwahoriPowerSubgroup := (2 * Real.pi)⁻¹ * (Real.exp (13 * e₁) * K₀ / 13 * Real.pi) / ε' with hIwahoriPowerSubgroup
  set Kc := 4 * (K4 * ((4 * K6 + 4 * Real.pi) / ε')) with hKc
  have hKcp : 0 ≤ Kc := by positivity
  set M0 := max 1 (200 / c.ϑ) with hM0
  refine ⟨max IwahoriPowerSubgroup (Kd * K1 + 8 * Kc), max (max T1 T2) (max T3 (Real.exp M0)), lt_max_of_lt_left (by positivity),
    fun i hTi M hM' α hα h h₁ hh hh₁ ξ hξ => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨hT1, hT2⟩, hT3, hTe⟩ := hTi
  have hT0 : 0 < W.T i := by linarith [hA.T1 i]
  have hT1' : 1 ≤ W.T i := by linarith [hA.T1 i]
  have hLM : M0 ≤ W.𝓛 i := (Real.le_log_iff_exp_le hT0).2 hTe
  have hL1 : 1 ≤ W.𝓛 i := (le_max_left _ _).trans hLM
  have hL0 : 0 < W.𝓛 i := by linarith
  have hth' : 200 * W.ι i ≤ c.ϑ := by
    have := (div_le_iff₀ hth).1 ((le_max_right _ _).trans hLM)
    rw [TowerWithFamilies.ι, mul_one_div, div_le_iff₀ hL0]; linarith
  set δ := ε' / 4 * W.𝓛 i with hδ
  have hb : Big W c i δ := ⟨hL1, hth', by positivity, fun π hπ x hx => (h3 (W.T i) hT3 x hx).2 π hπ.1 hπ.2⟩
  obtain ⟨hι, -⟩ := hb.iota
  set E := W.T i ^ ε' with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hT1' hε'0.le
  have hE0 : 0 < E := by linarith
  have hTruncatedThetaExponent : Real.exp (4 * δ) = E := by
    rw [hE, Real.rpow_def_of_pos hT0]; congr 1; rw [hδ]; unfold TowerWithFamilies.𝓛; ring
  have hLE : W.𝓛 i ≤ E / ε' := Real.log_le_rpow_div hT0.le hε'0
  have hEE : E * E ≤ W.T i ^ ε := by
    rw [hE, ← Real.rpow_add hT0]; exact Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
  obtain ⟨hr, him⟩ := h1 i hT1 M hM'
  have hrho : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hκ => by
    have h' : 0 < K1 * rho W κ := lt_of_lt_of_le (Real.rpow_pos_of_pos hT0 _) (hr κ hκ)
    exact (mul_pos_iff_of_pos_left hK1p).1 h'
  obtain ⟨F, hF, hres⟩ := h2 i hT2 M hM' ξ hξ
  obtain ⟨hgl, hlH⟩ := half_good hA M ξ hξ hL1 (hrho _ hξ.1) h hh
  have hα0 : 0 ≤ α.re ∧ α.re ≤ 9 * W.ι i := by
    rcases hα with rfl | ⟨u, v⟩
    · simp; positivity
    · exact ⟨by linarith, v⟩
  have hY : 0 < W.T i ^ e₁ := Real.rpow_pos_of_pos hT0 _
  have hTε : 0 ≤ W.T i ^ ε := by positivity
  refine ⟨fun ξ₁ hξ₁ => ?_, ?_⟩
  · obtain ⟨hgl', -⟩ := half_good hA M ξ₁ hξ₁ hL1 (hrho _ hξ₁.1) h₁ hh₁
    obtain ⟨-, b1, b2⟩ := line_rep hC hM hg hA hb hgl hgl' α hα0.1 _ hY hK₀
    suffices hs : (2 * Real.pi)⁻¹ * (Real.exp (Real.log (W.T i ^ e₁) * (13 * W.ι i)) * K₀ / (13 * W.ι i) * Real.exp (4 * δ) * Real.pi) ≤
        max IwahoriPowerSubgroup (Kd * K1 + 8 * Kc) * W.T i ^ ε from ⟨b1.trans hs, b2.trans hs⟩
    rw [log_T_rpow e₁ hA, hTruncatedThetaExponent, show e₁ * W.𝓛 i * (13 * W.ι i) = 13 * e₁ by unfold TowerWithFamilies.ι; field_simp]
    have e : K₀ / (13 * W.ι i) = K₀ / 13 * W.𝓛 i := by unfold TowerWithFamilies.ι; field_simp
    calc _ = (2 * Real.pi)⁻¹ * (Real.exp (13 * e₁) * (K₀ / 13 * W.𝓛 i) * E * Real.pi) := by rw [mul_div_assoc, e]
      _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (13 * e₁) * (K₀ / 13 * (E / ε')) * E * Real.pi) := by gcongr
      _ = IwahoriPowerSubgroup * (E * E) := by rw [hIwahoriPowerSubgroup]; ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) hEE (by positivity) (le_max_of_le_left (by positivity))
  set a₀ := Kd * (W.H c i ^ 3) ^ P * (1 + ‖α‖) ^ P * Real.exp (Real.log (W.T i ^ e₁) * (-c.ϑ / 4)) with ha₀
  have hH0 : 0 ≤ W.H c i := Real.rpow_nonneg hT0.le _
  have ha₀0 : 0 ≤ a₀ := by positivity
  choose s L hs hLl hsL using fun κ : Kind B => half_offsets W i M κ h₁ hh₁
  set A : Kind B → ℝ := fun κ => K4 * E * rho W κ with hAdef
  set φ : Kind B → ℝ → ℝ := fun κ t =>
    ((h ξ).map fun a => ((L κ).map fun o => cap (A κ) (α.im + a.2.im + o + s κ * t)).sum).sum with hφ
  set Bd := Kc * (E * E) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hone : ∀ κ : {κ : Kind B // IsAdmissibleKind W c i M κ},
      (∫⁻ t in rng W c i κ.1, ENNReal.ofReal ((min 1 ‖ContinuedListDirichletProduct W (h ξ) (h₁ (pt W i M κ.1 t)) α -
          numReg (sh (hv W (h ξ)) α) (hv W (h₁ (pt W i M κ.1 t))) (W.T i ^ e₁)‖) / rho W κ.1)) ≤
        ENNReal.ofReal a₀ * (∫⁻ t in rng W c i κ.1, ENNReal.ofReal (1 / rho W κ.1)) +
          (if κ.1 ∈ F then ENNReal.ofReal Bd else 0) := by
    rintro ⟨κ, hκ⟩
    have hρ := hrho κ hκ
    have hAp : 0 < A κ := by simp only [hAdef]; positivity
    have hφi := list_int (h ξ) (fun a t => ((L κ).map fun o => cap (A κ) (α.im + a.2.im + o + s κ * t)).sum)
      (2 * (A κ * (4 * Real.log (1 + 1 / A κ) + 4 * Real.pi))) fun a _ => by
        obtain ⟨q1, q2, q3, q4⟩ := list_int (L κ) (fun o t => cap (A κ) (α.im + a.2.im + o + s κ * t)) _
          fun o _ => cap_shift hAp (s κ) (α.im + a.2.im + o) (hs κ)
        refine ⟨q1, q2, q3, q4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLl κ) ?_)⟩
        have : 0 ≤ Real.log (1 + 1 / A κ) := Real.log_nonneg (by simp [hAp.le])
        positivity
    obtain ⟨f1, f2, f3, f4⟩ := hφi
    have hpt : ∀ᵐ t ∂volume.restrict (rng W c i κ),
        ENNReal.ofReal ((min 1 ‖ContinuedListDirichletProduct W (h ξ) (h₁ (pt W i M κ t)) α -
          numReg (sh (hv W (h ξ)) α) (hv W (h₁ (pt W i M κ t))) (W.T i ^ e₁)‖) / rho W κ) ≤
        ENNReal.ofReal a₀ * ENNReal.ofReal (1 / rho W κ) +
          (if κ ∈ F then ENNReal.ofReal (φ κ t / rho W κ) else 0) := by
      have hS : Set.Finite {t : ℝ | ∃ a ∈ h ξ, ∃ o ∈ L κ, α.im + a.2.im + o + s κ * t = 0} := by
        refine ((h ξ).finite_toSet.biUnion fun a _ => (L κ).finite_toSet.biUnion fun o _ =>
          Set.finite_singleton (-(α.im + a.2.im + o) / s κ)).subset fun t ⟨a, ha, o, ho, e⟩ => ?_
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨a, ha, o, ho, ?_⟩
        rcases hs κ with e' | e' <;> rw [e'] at e ⊢ <;> linarith
      filter_upwards [ae_restrict_mem (rng_meas κ), ae_restrict_of_ae (hS.countable.ae_notMem volume)] with t ht htS
      have hξ₁ : OnC W c i M (pt W i M κ t) := ⟨hκ, t, ht, rfl⟩
      obtain ⟨hgl', hlH'⟩ := half_good hA M _ hξ₁ hL1 hρ h₁ hh₁
      obtain ⟨G, z₀, r, Z, hG, hz₀, hrb, hrF, hid⟩ := hres _ hξ₁ _ hlH _ hlH'
      change ‖r‖ ≤ K2 * E * rho W κ at hrb
      change κ ∉ F → r = 0 at hrF
      have hmem : ∀ b ∈ h₁ (pt W i M κ t), ∃ o ∈ L κ, b.2.im = o + s κ * t := fun b hb' => by
        have := (List.mem_map (f := fun a : Ptc B => a.2.im)).2 ⟨b, hb', rfl⟩
        rw [hsL κ t, List.mem_map] at this
        obtain ⟨o, ho, e⟩ := this
        exact ⟨o, ho, e.symm⟩
      obtain ⟨hd, hpole⟩ := moved hC hM hV hg hA hb hgl hgl' α hα0.1 hα0.2 _ hY hKbp
        (fun z => hKb i (by linarith) _ _ hgl hgl' z) hK₀ hKg hK' G z₀ r Z hG hz₀ hid
        (fun a ha b hb' e => by
          obtain ⟨o, ho, eo⟩ := hmem b hb'
          exact htS ⟨a, ha, o, ho, by rw [eo] at e; linarith⟩)
      set d := ‖ContinuedListDirichletProduct W (h ξ) (h₁ (pt W i M κ t)) α -
          numReg (sh (hv W (h ξ)) α) (hv W (h₁ (pt W i M κ t))) (W.T i ^ e₁)‖ with hdd
      have hexp : Real.exp (|Real.log (W.T i ^ e₁)| * (12 * W.ι i)) = Real.exp (12 * e₁) := by
        rw [log_T_rpow e₁ hA, abs_of_nonneg (by positivity)]; congr 1; unfold TowerWithFamilies.ι; field_simp
      rw [hexp] at hd
      have hd' : d ≤ a₀ + ‖r‖ * Real.exp (12 * e₁) * K' / (‖z₀ - α‖ * (1 + ‖z₀ - α‖)) :=
        hd.trans (le_of_eq (by rw [ha₀, hKd]; ring))
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0, norm_zero, zero_mul, zero_mul, zero_div, add_zero] at hd'
        refine le_add_right ?_
        rw [← ENNReal.ofReal_mul ha₀0, mul_one_div]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((min_le_right _ _).trans hd') hρ.le)
      have hκF : κ ∈ F := by
        by_contra hc; exact hr0 (hrF hc)
      rw [if_pos hκF, ← ENNReal.ofReal_mul ha₀0, ← ENNReal.ofReal_add (by positivity) (div_nonneg (f2 t) hρ.le),
        mul_one_div, ← add_div]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hρ.le)
      obtain ⟨a, ha, b, hb', hu, hq⟩ := hpole hr0
      obtain ⟨o, ho, eo⟩ := hmem b hb'
      rw [eo, ← add_assoc] at hu
      have hAle : ‖r‖ * Real.exp (12 * e₁) * K' ≤ A κ := by
        calc _ ≤ K2 * E * rho W κ * Real.exp (12 * e₁) * K' := by gcongr
          _ = A κ := by simp only [hAdef, hK4]; ring
      have hcap := min_le_cap hAp hq hu
      have hsum : cap (A κ) (α.im + a.2.im + o + s κ * t) ≤ φ κ t := by
        refine le_trans ?_ (List.single_le_sum ?_ _ (List.mem_map.2 ⟨a, ha, rfl⟩))
        · exact List.single_le_sum (fun x hx => by
            obtain ⟨o', -, rfl⟩ := List.mem_map.1 hx
            exact (cap_int hAp).2.1 _) _ (List.mem_map.2 ⟨o, ho, rfl⟩)
        · intro x hx
          obtain ⟨a', -, rfl⟩ := List.mem_map.1 hx
          exact List.sum_nonneg fun x hx => by
            obtain ⟨o', -, rfl⟩ := List.mem_map.1 hx
            exact (cap_int hAp).2.1 _
      have hq' : ‖r‖ * Real.exp (12 * e₁) * K' / (‖z₀ - α‖ * (1 + ‖z₀ - α‖)) ≤ A κ / (‖z₀ - α‖ * (1 + ‖z₀ - α‖)) := by gcongr
      rcases le_or_gt 1 (A κ / (‖z₀ - α‖ * (1 + ‖z₀ - α‖))) with h' | h'
      · rw [min_eq_left h'] at hcap
        linarith [min_le_left 1 d]
      · rw [min_eq_right h'.le] at hcap
        linarith [min_le_right 1 d]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ measurable_const]
    refine add_le_add le_rfl ?_
    simp only
    split_ifs with hκF
    swap; · simp
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f3.div_const _) (Eventually.of_forall fun t => div_nonneg (f2 t) hρ.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, div_le_iff₀ hρ]
    have hlA : Real.log (1 + 1 / A κ) ≤ K6 * W.𝓛 i := by
      have hTC : 1 ≤ W.T i ^ |Cm| := Real.one_le_rpow hT1' (abs_nonneg _)
      have hA' : 1 / A κ ≤ K5 * W.T i ^ |Cm| := by
        have h0 := hr κ hκ
        rw [Real.rpow_neg hT0.le] at h0
        have h1' : 1 ≤ K1 * rho W κ * W.T i ^ Cm := (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hT0 _)).1 h0
        have h2' : W.T i ^ Cm ≤ W.T i ^ |Cm| := Real.rpow_le_rpow_of_exponent_le hT1' (le_abs_self _)
        rw [div_le_iff₀ hAp, hK5]
        simp only [hAdef]
        calc (1:ℝ) ≤ K1 * rho W κ * W.T i ^ |Cm| := h1'.trans (by gcongr)
          _ ≤ K1 * rho W κ * W.T i ^ |Cm| * E := le_mul_of_one_le_right (by positivity) hE1
          _ = _ := by field_simp
      calc _ ≤ Real.log ((1 + K5) * W.T i ^ |Cm|) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log (1 + K5) + |Cm| * W.𝓛 i := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hT0]; rfl
        _ ≤ K6 * W.𝓛 i := by rw [hK6, add_mul]; linarith [le_mul_of_one_le_right (Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + K5)) hL1]
    refine f4.trans ?_
    have hbr : 4 * Real.log (1 + 1 / A κ) + 4 * Real.pi ≤ (4 * K6 + 4 * Real.pi) / ε' * E := by
      calc _ ≤ (4 * K6 + 4 * Real.pi) * W.𝓛 i := by nlinarith [Real.pi_pos]
        _ ≤ (4 * K6 + 4 * Real.pi) * (E / ε') := by gcongr
        _ = _ := by ring
    have hbr0 : 0 ≤ 4 * Real.log (1 + 1 / A κ) + 4 * Real.pi := by
      have : 0 ≤ Real.log (1 + 1 / A κ) := Real.log_nonneg (by simp [hAp.le])
      positivity
    calc _ ≤ (2 : ℝ) * (2 * (A κ * ((4 * K6 + 4 * Real.pi) / ε' * E))) :=
          mul_le_mul (by exact_mod_cast hgl.1) (by gcongr) (by positivity) (by norm_num)
      _ = _ := by simp only [hAdef, hBd, hKc]; ring
  have hsumF : (∑' κ : {κ : Kind B // IsAdmissibleKind W c i M κ}, if κ.1 ∈ F then ENNReal.ofReal Bd else 0) ≤ ENNReal.ofReal (8 * Bd) := by
    rw [tsum_eq_sum (s := F.subtype (IsAdmissibleKind W c i M)) fun κ hκ => if_neg (by simpa using hκ)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal Bd) fun κ _ => by split_ifs <;> simp).trans ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (p := (8 : ℝ)) (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact_mod_cast ((Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)).trans hF
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine (add_le_add (mul_le_mul_right him _) hsumF).trans ?_
  rw [← ENNReal.ofReal_mul ha₀0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_natCast]
  have hone' : 1 ≤ (1 + ‖α‖) ^ P := one_le_pow₀ (by linarith [norm_nonneg α])
  have hTε1 : 1 ≤ W.T i ^ ε := Real.one_le_rpow hT1' hε.le
  have hfirst : a₀ * (K1 * W.T i ^ Cm) ≤ Kd * K1 * W.T i ^ ε * (1 + ‖α‖) ^ P := by
    have e : (W.H c i ^ 3) ^ P * Real.exp (Real.log (W.T i ^ e₁) * (-c.ϑ / 4)) * W.T i ^ Cm ≤ 1 := by
      rw [TowerWithFamilies.H, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_mul hT0.le,
        ← Real.rpow_def_of_pos hY, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hT1' (le_of_eq_of_le ?_ heD)
      rw [hD₀]; push_cast; ring
    calc _ = Kd * K1 * (1 + ‖α‖) ^ P * ((W.H c i ^ 3) ^ P * Real.exp (Real.log (W.T i ^ e₁) * (-c.ϑ / 4)) * W.T i ^ Cm) := by
          rw [ha₀]; ring
      _ ≤ Kd * K1 * (1 + ‖α‖) ^ P * 1 := by gcongr
      _ ≤ Kd * K1 * (1 + ‖α‖) ^ P * W.T i ^ ε := by gcongr
      _ = _ := by ring
  have hsecond : 8 * Bd ≤ 8 * Kc * W.T i ^ ε * (1 + ‖α‖) ^ P := by
    calc _ = 8 * Kc * (E * E) := by rw [hBd]; ring
      _ ≤ 8 * Kc * W.T i ^ ε := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hone'
  calc _ ≤ (Kd * K1 + 8 * Kc) * W.T i ^ ε * (1 + ‖α‖) ^ P := by linarith
    _ ≤ _ := by gcongr; exact le_max_right _ _
