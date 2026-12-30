import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanSquareBound.ImaginaryShifts
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma im_le (hA : W.Ax c) (hS : A6.Schur) (hM : MeanValueSeriesProperties.Mono) {M : Set B.Form} (hρ : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ)
    {half : KindPoint B → List (Ptc B)} (hh : half = kindPointMembers ∨ half = hmL) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (g : (B.P →₀ ℕ) →₀ ℂ) (J : Finset (B.P →₀ ℕ)) (hgJ : g.support ⊆ J) (w : (B.P →₀ ℕ) → ℝ)
    (hw : ∀ μ, 0 ≤ w μ) (hw1 : ∀ μ ∈ g.support, 1 ≤ w μ) {κ₀ I₀ A₀ R₀ : ℝ} (hA₀ : 0 ≤ A₀) (hR₀ : 0 ≤ R₀) (hI₀ : 0 ≤ I₀)
    (hI : im W c i M (fun _ => 1) ≤ ENNReal.ofReal I₀) (hk : A₀ * I₀ + 8 * (R₀ * (8 * Real.pi)) ≤ κ₀)
    (hker : ∀ κ t, IsAdmissibleKind W c i M κ → t ∈ rng W c i κ → ∃ F : Finset (Kind B), F.card ≤ 8 ∧
      ∀ κ₁, IsAdmissibleKind W c i M κ₁ → ∃ cs : List ℝ, cs.length ≤ 8 ∧ ∀ t₁ ∈ rng W c i κ₁,
        ‖∑ μ ∈ J, (w μ : ℂ) * mono (pl2 W (half (pt W i M κ t)) (half (pt W i M κ₁ t₁))) μ / fact μ‖ ≤
          A₀ + if κ₁ ∈ F then R₀ * rho W κ₁ * (cs.map fun y => f (t₁ - y)).sum else 0) :
    im W c i M (fun ξ => ‖ev g (s • hv W (half ξ))‖ ^ 2) ≤ ENNReal.ofReal (κ₀ * gsq g) := by
  have hpi := Real.pi_pos
  have hκ₀ : 0 ≤ κ₀ := le_trans (by positivity) hk
  unfold A6.im
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  letI mS : MeasurableSpace ↥S := ⊤
  haveI : MeasurableSingletonClass ↥S := ⟨fun _ => trivial⟩
  set m : Measure (↥S × ℝ) := ∑ k : ↥S, ENNReal.ofReal (1 / rho W k.1.1) •
    Measure.map (fun t => (k, t)) (volume.restrict (rng W c i k.1.1)) with hm
  have hmL : ∀ h : ↥S × ℝ → ℝ≥0∞, Measurable h → ∫⁻ x, h x ∂m =
      ∑ k : ↥S, ENNReal.ofReal (1 / rho W k.1.1) * ∫⁻ t in rng W c i k.1.1, h (k, t) := by
    intro h hh'
    rw [hm, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_smul_measure, lintegral_map hh' (by fun_prop), smul_eq_mul]
  have hdiv : ∀ (k : ↥S) (F : ℝ → ℝ), ∫⁻ t in rng W c i k.1.1, ENNReal.ofReal (F t / rho W k.1.1) =
      ENNReal.ofReal (1 / rho W k.1.1) * ∫⁻ t in rng W c i k.1.1, ENNReal.ofReal (F t) := by
    intro k F
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (one_div_pos.2 (hρ _ k.1.2)).le, one_div_mul_eq_div]
  haveI : IsFiniteMeasure m := ⟨by
    rw [← lintegral_one, hmL _ measurable_const]
    refine ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [setLIntegral_const, one_mul]
    exact lt_of_le_of_lt (measure_mono (rng_sub _)) measure_Icc_lt_top⟩
  set v : ↥J → ↥S × ℝ → ℂ := fun j x => if x.2 ∈ rng W c i x.1.1.1 then
    mono (s • hv W (half (pt W i M x.1.1.1 x.2))) j.1 / (Real.sqrt (fact j.1) : ℂ) else 0 with hv'
  have hvc : ∀ (j : ↥J) (k : ↥S), Continuous fun t => mono (s • hv W (half (pt W i M k.1.1 t))) j.1 / (Real.sqrt (fact j.1) : ℂ) := by
    intro j k
    refine Continuous.div_const (continuous_finsetProd _ fun p _ => Continuous.pow ?_ _) _
    exact continuous_const.mul (continuous_halfDatum_point hA.pl M k.1.1 hh p)
  have hvm : ∀ j, Measurable (v j) := fun j => measurable_from_prod_countable_right fun k =>
    Measurable.ite (rng_meas k.1.1) (hvc j k).measurable measurable_const
  have hvb : ∀ j, ∃ b, ∀ x, ‖v j x‖ ≤ b := by
    intro j
    choose C hC using fun k : ↥S =>
      (isCompact_Icc (a := -3 * W.H c i) (b := 3 * W.H c i)).exists_bound_of_continuousOn (hvc j k).continuousOn
    refine ⟨∑ k, |C k|, fun x => ?_⟩
    simp only [hv']
    split_ifs with h
    · exact ((hC x.1 x.2 (rng_sub _ h)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _))
    · simp; positivity
  have hgsq : ∑ j : ↥J, ‖g j.1‖ ^ 2 = gsq g := by
    rw [Finset.sum_coe_sort J (fun μ => ‖g μ‖ ^ 2), gsq]
    exact (Finsupp.sum_of_support_subset g hgJ (fun _ x => ‖x‖ ^ 2) (fun _ _ => by simp)).symm
  have hkey : ∀ x, ∫ x₁, ‖∑ j : ↥J, (w j.1 : ℂ) * v j x * conj (v j x₁)‖ ∂m ≤ κ₀ := by
    intro x
    have hmeas : Measurable fun x₁ => ‖∑ j : ↥J, (w j.1 : ℂ) * v j x * conj (v j x₁)‖ :=
      (Finset.measurable_sum _ fun j _ => measurable_const.mul (Complex.continuous_conj.measurable.comp (hvm j))).norm
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _) hmeas.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hκ₀ ?_
    by_cases hx : x.2 ∈ rng W c i x.1.1.1
    swap
    · simp [hv', hx]
    obtain ⟨F, hF, hFk⟩ := hker x.1.1.1 x.2 x.1.1.2 hx
    rw [hmL _ hmeas.ennreal_ofReal]
    set P : ↥S → ℝ≥0∞ := fun k => if k.1.1 ∈ F then ENNReal.ofReal (R₀ * (8 * Real.pi)) else 0
    have hone : ∀ k : ↥S, ENNReal.ofReal (1 / rho W k.1.1) *
        (∫⁻ t in rng W c i k.1.1, ENNReal.ofReal ‖∑ j : ↥J, (w j.1 : ℂ) * v j x * conj (v j (k, t))‖) ≤
        ENNReal.ofReal A₀ * (∫⁻ t in rng W c i k.1.1, ENNReal.ofReal (1 / rho W k.1.1)) + P k := by
      intro k
      have hr := hρ _ k.1.2
      obtain ⟨cs, hcs, hb⟩ := hFk k.1.1 k.1.2
      have h0 : ∀ t, 0 ≤ (cs.map fun y => f (t - y)).sum := fun t => List.sum_nonneg fun z hz => by
        simp only [List.mem_map] at hz; obtain ⟨y, -, rfl⟩ := hz; exact (f_pos _).le
      calc _ ≤ ENNReal.ofReal (1 / rho W k.1.1) * ∫⁻ t in rng W c i k.1.1, (ENNReal.ofReal A₀ +
            if k.1.1 ∈ F then ENNReal.ofReal (R₀ * rho W k.1.1) * ENNReal.ofReal (cs.map fun y => f (t - y)).sum else 0) := by
            refine mul_le_mul' le_rfl (setLIntegral_mono' (rng_meas _) fun t ht => ?_)
            have : ∑ j : ↥J, (w j.1 : ℂ) * v j x * conj (v j (k, t)) =
                ∑ μ ∈ J, (w μ : ℂ) * mono (pl2 W (half (pt W i M x.1.1.1 x.2)) (half (pt W i M k.1.1 t))) μ / fact μ := by
              rw [← Finset.sum_coe_sort J]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [hv', if_pos hx, if_pos ht]
              exact pair_mono hs _ _ _ _
            rw [this]
            refine (ENNReal.ofReal_le_ofReal (hb t ht)).trans ?_
            split_ifs
            · rw [ENNReal.ofReal_add hA₀ (mul_nonneg (mul_nonneg hR₀ hr.le) (h0 t)), ENNReal.ofReal_mul (mul_nonneg hR₀ hr.le)]
            · simp
        _ ≤ _ := by
            rw [lintegral_add_left measurable_const, mul_add, setLIntegral_const, setLIntegral_const]
            refine add_le_add (le_of_eq (by ring)) ?_
            simp only [P]
            split_ifs
            · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans (lint_list cs).le))).trans ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg hR₀ hr.le), ← ENNReal.ofReal_mul (one_div_pos.2 hr).le]
              refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (show _ = R₀ * ((cs.length : ℝ) * Real.pi) by field_simp) ?_)
              have : (cs.length : ℝ) ≤ 8 := by exact_mod_cast hcs
              gcongr
            · simp
    refine (Finset.sum_le_sum fun k _ => hone k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine le_trans (add_le_add (mul_le_mul' le_rfl (?_ : ∑ k : ↥S, ∫⁻ t in rng W c i k.1.1, ENNReal.ofReal (1 / rho W k.1.1) ≤ ENNReal.ofReal I₀)) (?_ : _ ≤ ENNReal.ofReal (8 * (R₀ * (8 * Real.pi))))) ?_
    · refine le_trans ?_ hI
      rw [Finset.sum_coe_sort S (fun k => ∫⁻ t in rng W c i k.1, ENNReal.ofReal (1 / rho W k.1))]
      exact ENNReal.sum_le_tsum S
    · simp only [P, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      refine mul_le_mul' ?_ le_rfl
      rw [ENNReal.ofReal_ofNat]
      refine le_trans ?_ (Nat.cast_le.2 hF)
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun k => k.1.1) (fun k hk => by simpa using hk) ?_)
      exact fun a _ b _ e => Subtype.ext (Subtype.ext e)
    · rw [← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hk
  have hsch := hS (↥S × ℝ) ↥J m v (fun j => w j.1) κ₀ (fun j => ⟨hvm j, hvb j, hw _⟩) hkey hκ₀ (fun j => g j.1)
    fun j hj => hw1 _ (Finsupp.mem_support_iff.2 hj)
  rw [hgsq] at hsch
  have hmg : Measurable fun x => ‖∑ j : ↥J, g j.1 * v j x‖ ^ 2 :=
    ((Finset.measurable_sum _ fun j _ => measurable_const.mul (hvm j)).norm).pow_const 2
  choose b hb using hvb
  have hint : Integrable (fun x => ‖∑ j : ↥J, g j.1 * v j x‖ ^ 2) m := by
    refine Integrable.of_bound hmg.aestronglyMeasurable ((∑ j : ↥J, ‖g j.1‖ * b j) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j x) (norm_nonneg _)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hsch)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity), hmL _ hmg.ennreal_ofReal,
    ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdiv]
  congr 1
  refine setLIntegral_congr_fun (rng_meas _) fun t ht => ?_
  dsimp only
  congr 3
  simp only [hv', if_pos ht, A6.ev]
  rw [Finset.sum_coe_sort J (fun μ => g μ * (mono (s • hv W (half (pt W i M k.1.1 t))) μ / (Real.sqrt (fact μ) : ℂ))),
    Finsupp.sum_of_support_subset g hgJ _ (by simp)]
  simp only [mul_div_assoc]

end ArtinGaloisProofs.MeanSquareLineBound
