import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShiftedTermBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ShiftedIntegrandBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneShiftedBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.LoneResidue

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}

theorem line_int (F : ℝ × Pt' d → ℂ) {a b e : ℝ}
    (hF : ∀ q : ℝ × Pt' d, (∀ x, q.2.2 x ∈ rng W c i (κ x)) →
      ‖F q‖ ≤ a * wg q.1 * (b ^ Fintype.card d.s * (∏ j, wg (q.2.1 j)) * e)) :
    ‖∫ q, F q ∂((volume : Measure ℝ).prod (LoneResidue.mu W c i d κ))‖ ≤
      (a * ∫ u, wg u) * ((b * ∫ u, wg u) ^ Fintype.card d.s * (e * ∏ x, volume.real (rng W c i (κ x)))) := by
  have hg : Integrable (fun z : Pt' d => b ^ Fintype.card d.s * (∏ j, wg (z.1 j)) * e) (LoneResidue.mu W c i d κ) :=
    ((Integrable.fintype_prod fun _ : d.s => integrable_lineWeight).const_mul _).mul_prod (integrable_const e)
  refine (norm_integral_le_of_norm_le ((integrable_lineWeight.const_mul a).mul_prod hg) ?_).trans_eq ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_box (W := W) (c := c) (i := i) (d := d) (κ := κ))] with q hq
    exact hF q hq
  · rw [integral_prod_mul (μ := (volume : Measure ℝ)) (ν := LoneResidue.mu W c i d κ) (fun u => a * wg u)
      (fun z : Pt' d => b ^ Fintype.card d.s * (∏ j, wg (z.1 j)) * e), integral_const_mul]
    congr 1
    rw [LoneResidue.mu, integral_prod_mul (fun θ : d.s → ℝ => b ^ Fintype.card d.s * ∏ j, wg (θ j)) (fun _ : Fin m → ℝ => e),
      integral_const_mul, integral_fintype_prod_volume_eq_pow wg, integral_const, mul_pow]
    have hbox : (volume.restrict (box W c i κ)).real Set.univ = ∏ x, volume.real (rng W c i (κ x)) := by
      simp only [measureReal_def, Measure.restrict_apply_univ, box]
      rw [volume_pi_pi, ENNReal.toReal_prod]
    rw [hbox, smul_eq_mul]
    ring

end ArtinGaloisProofs.LoneShiftedBound

open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.LoneResidue ArtinGaloisProofs.LoneShiftedBound in
theorem ArtinGalois.MeanValueTheory.loneGroupSecondReduction_holds : ArtinGalois.MeanValueTheory.LoneGroupSecondReduction := by
  rintro ⟨hapi, -, -, hsh, -, hE, -⟩ hk h61 h63
  intro c
  obtain ⟨C₂, h61⟩ := h61 c
  obtain ⟨C', e₀, h63⟩ := h63 c
  refine ⟨e₀, fun e₁ he => ?_⟩
  set P : ℝ := |e₁ * C'| + 1
  set D : ℝ := ((c.R * c.R + 3 * c.R : ℕ) : ℝ) * P + 1 + c.R + c.R * |C₂|
  refine ⟨D / c.y, fun e₂ he₂ => ?_⟩
  obtain ⟨N₀, h63⟩ := h63 e₁ he
  refine ⟨N₀, fun B W hN hAx nB => ?_⟩
  obtain ⟨hR, hS⟩ := h63 B W hN hAx nB
  obtain ⟨Kr, T₁, hKr, hR⟩ := hR
  obtain ⟨Kp, T₂, hKp, hS⟩ := hS 1 one_pos
  obtain ⟨⟨Ki, T₇, hKi, hline⟩, hwL⟩ := h61 B W hAx
  obtain ⟨Kt, T₃, hKt, hw⟩ := hwL 1 one_pos
  obtain ⟨T₄, hsm⟩ := exists_small_of_large_parameter W c
  obtain ⟨T₅, hkf⟩ := finite_KPool_of_large_T W hAx hapi.2.2.2.2.2.1
  obtain ⟨T₆, henv⟩ := ArtinGaloisProofs.IdlePieceBound.exists_env_of_large_T (c := c) hAx
  obtain ⟨⟨KE, hK₀⟩, hEv, -⟩ := hE B c W hAx nB
  obtain ⟨_, T₈, -, hEv⟩ := hEv 1 one_pos
  obtain ⟨K₁, hK₁, hch⟩ := norm_shift_pointDatum_le_uniform (c := c) hAx
  obtain ⟨Km, hKm⟩ := hAx.a3.l32 (|KE| + c.R * K₁)
  obtain ⟨Kw, hKw, hwP⟩ := norm_factor_le_rpow_mul_div_abs_re hk
  set Kl : ℝ := 4 * Real.exp ((W.N : ℝ) * (c.A * 4))
  have hKl : 1 ≤ Kl := by
    have : 1 ≤ Real.exp ((W.N : ℝ) * (c.A * 4)) := Real.one_le_exp (by positivity)
    simp only [Kl]; linarith
  set Kb : ℝ := Kr + Kp + Kt + Kl
  set J : ℝ := ∫ u, wg u
  have hJ : 0 ≤ J := integral_nonneg fun u => by simp only [wg, Pi.zero_apply]; positivity
  set Q : ℝ := max 1 (Real.exp (4 * e₂) * (Kw / 4) * J)
  refine ⟨(Kw / c.y * J) * Q ^ c.R * ((2 * Kb) ^ (c.R * c.R) * (2 * Kb) ^ c.R * Kb ^ c.R * (Kl ^ nB * (nB + 1 : ℝ) ^ nB) *
      Kb ^ c.R * max 1 Km * (max 1 Ki) ^ c.R) + 1,
    max 1 (max (max T₁ T₂) (max T₃ (max T₄ (max T₅ (max T₆ (max T₇ T₈)))))), ?_, fun i hi => ?_⟩
  · have : 0 < c.y := ArtinGaloisProofs.IdlePieceBound.y_pos
    positivity
  simp only [max_le_iff] at hi
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := hi
  intro M hM a₀ n r med lg hlegs m hm d l hv hl
  obtain ⟨hr, hlen, ha₀, hmed, hlg⟩ := hlegs
  rw [List.length_ofFn] at hlen
  have hrR : r ≤ c.R := by simp only [Consts.R]; omega
  have hs := hsm i h4
  have henv := henv i h6
  have hy : 0 < c.y := ArtinGaloisProofs.IdlePieceBound.y_pos
  have hT : (0 : ℝ) < W.T i := lt_of_lt_of_le one_pos h0
  have hX1 := ArtinGaloisProofs.IdlePieceBound.X_one (i := i) hAx
  have X : Ctx W c i e₁ M a₀ med lg :=
    { api := hapi
      ax := hAx
      sm := hs
      pfB := ⟨_, fun α hα ξ hξ ξ₁ hξ₁ => (((hS i h2 M hM α hα).1 ξ hξ).1 ξ₁ hξ₁).1⟩
      srcB := ⟨_, fun α hα ξ hξ => (((hS i h2 M hM α hα).2 a₀ ha₀).1 ξ hξ).1⟩
      regB := ⟨_, fun α ξ hα hξ => ⟨(hR i h1 α ξ hα hξ).1, (hR i h1 α ξ hα hξ).2 a₀ ha₀⟩⟩
      wtB := ⟨_, fun ξ hξ => (hw i h3 M hM ξ hξ).1⟩
      a0B := a0_bound hAx.pl (hK₀ i a₀ ha₀.1)
      fin := by
        refine ⟨((supp_fin hapi.1 hAx.pl (W.T i ^ e₁)).union ((supp_fin hapi.1 hAx.pl (W.X i ^ (1 / 2 : ℝ))).union
          (supp_fin hapi.1 hAx.pl (W.X i ^ c.A)))).toFinset, fun p hp => ?_⟩
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hp
        refine ⟨ha₀.2 p hp.1, fun k => ?_, fun k => ?_⟩
        · by_contra h
          exact absurd (((hmed (med k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)).2 p h).2) (not_le.2 hp.2.1)
        · by_contra h
          exact absurd (((hlg k).2 p h).2) (not_le.2 hp.2.2)
      admissibleKindsFinite := hkf i h5 hs M
      T1 := hT }
  obtain ⟨hρ', him⟩ := hline i h7 M hM
  have hρ : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hκ =>
    pos_of_mul_pos_right (lt_of_lt_of_le (Real.rpow_pos_of_pos hT _) (hρ' κ hκ)) hKi.le
  set S := max 1 Ki * W.T i ^ |C₂|
  have hS0 : 0 ≤ S := by positivity
  have hS1 : 1 ≤ S := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow h0 (abs_nonneg _))
  have him' : A6.im W c i M 1 ≤ ENNReal.ofReal S := him.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le h0 (le_abs_self _)) (by positivity) (by positivity)))
  set b := Kb * W.T i ^ P
  have hP1 : 1 ≤ P := by simp only [P]; linarith [abs_nonneg (e₁ * C')]
  have hTP : W.T i ≤ W.T i ^ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le h0 hP1
  have hY : (W.T i ^ e₁) ^ C' ≤ W.T i ^ P := by
    rw [← Real.rpow_mul hT.le]
    exact Real.rpow_le_rpow_of_exponent_le h0 (by simp only [P]; linarith [le_abs_self (e₁ * C')])
  have up : ∀ {K x : ℝ}, 0 ≤ K → K ≤ Kb → 0 ≤ x → x ≤ W.T i ^ P → K * x ≤ b := fun hK hKK hx hxx =>
    mul_le_mul hKK hxx hx (hK.trans hKK)
  have hKbr : Kr ≤ Kb := by simp only [Kb]; linarith
  have hKbp : Kp ≤ Kb := by simp only [Kb]; linarith
  have hKbt : Kt ≤ Kb := by simp only [Kb]; linarith
  have hKbl : Kl ≤ Kb := by simp only [Kb]; linarith
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (hKl.trans hKbl) (Real.one_le_rpow h0 (by linarith))
  have hXA : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ (c.A : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by
    have : (1 : ℝ) ≤ c.A := by exact_mod_cast hAx.A1.1
    linarith)
  have hnsq : ∀ f, Tame W c i nB f → nsq (part 0 (W.X i ^ (c.A : ℝ)) f) ≤ W.𝓛 i := fun f hf => by
    simpa using (hEv i h8 f hf).2.2
  have hL0 : 0 ≤ W.𝓛 i := by linarith [hs.L2]
  have hLT : W.𝓛 i ≤ W.T i := by linarith [ArtinGaloisProofs.IdlePieceBound.L_le (i := i) hAx]
  set q := Kl * W.𝓛 i
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le hKl (by linarith [hs.L2])
  have hqn : q ^ nB ≤ Kl ^ nB * (nB + 1 : ℝ) ^ nB * W.T i := by
    have h := pow_le_pow_left₀ hL0 (ArtinGaloisProofs.IdlePieceBound.log_le_eps h0 nB) nB
    rw [mul_pow] at h ⊢
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
    rw [← Real.rpow_natCast _ nB, ← Real.rpow_mul hT.le]
    calc W.T i ^ ((nB + 1 : ℝ)⁻¹ * (nB : ℝ)) ≤ W.T i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h0 (by
          rw [inv_mul_le_iff₀ (by positivity)]; linarith)
      _ = W.T i := Real.rpow_one _
  set E := (2 * b) ^ (c.R * c.R) * (2 * b) ^ c.R * b ^ c.R * q ^ nB * b ^ c.R * max 1 Km
  set a := W.T i ^ (e₂ * (-c.y)) * (Kw / c.y)
  set b' := Real.exp (4 * e₂) * (Kw / (4 * W.ι i))
  have hι := hs.ι0
  have hιy := hs.ιy
  have hy1 : c.y ≤ 1 := by
    have := th_le c; simp only [Consts.y]; linarith
  rw [line_eq X e₂ l hk hv hl (-c.y) (Or.inl rfl), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [norm_inv, norm_pow]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun κ hκ' =>
    (?_ : _ ≤ a * J * ((b' * J) ^ Fintype.card d.s * E) * ∏ x, volume.real (rng W c i (κ x)) * (rho W (κ x))⁻¹)).trans ?_)
  · have hκ : ∀ x, IsAdmissibleKind W c i M (κ x) := kindPool_of_mem_kindTuples X hκ'
    refine (line_int (a := a) (b := b') (e := E * ∏ x, (rho W (κ x))⁻¹) _ fun z hz => ?_).trans_eq ?_
    · have hwre : ((-c.y : ℝ) + z.1 * I : ℂ).re = -c.y := by simp
      have hF := norm_shiftedIntegrand_le X hκ (fun x => hρ _ (hκ x)) hv hl hm hrR hlen hb hq ha₀
        (fun α ξ hα hξ => ⟨fun ξ₁ hξ₁ => ((hR i h1 α ξ hα hξ).1 ξ₁ hξ₁).trans (up hKr.le hKbr (by positivity) hY),
          fun f hf => ((hR i h1 α ξ hα hξ).2 f hf).trans (up hKr.le hKbr (by positivity) hY)⟩)
        (fun α hα ξ hξ => ⟨fun ξ₁ hξ₁ => (((hS i h2 M hM α hα).1 ξ hξ).1 ξ₁ hξ₁).1.trans
            (up hKp.le hKbp (by positivity) (by simpa using hTP)),
          (((hS i h2 M hM α hα).2 a₀ ha₀).1 ξ hξ).1.trans (up hKp.le hKbp (by positivity) (by simpa using hTP))⟩)
        (fun ξ hξ => (hw i h3 M hM ξ hξ).1.trans (div_le_div_of_nonneg_right
          (up hKt.le hKbt (by positivity) (by simpa using hTP)) (hρ _ hξ.1).le))
        (fun j κ hκ t β hβ => (leg_pt hAx hapi.1 henv hs (fun p hp => by simpa using ((hlg j).2 p hp).2)
          (hnsq _ (hlg j).1) hκ t hβ).trans (up (by linarith) hKbl hL0 (hLT.trans hTP)))
        (fun k κ hκ t β hβ => leg_pt hAx hapi.1 henv hs
          (fun p hp => ((hmed (med k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)).2 p hp).2.trans hXA)
          (hnsq _ (hmed (med k) ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)).1) hκ t hβ)
        (K₀ := |KE|) (fun p => (hK₀ i a₀ ha₀.1 p).trans (mul_le_mul (le_abs_self _)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast placeNorm_pos₆ hAx.pl p) (by linarith [th_pos c]))
          (by positivity) (abs_nonneg _)))
        hK₁ (fun κ hκ t α hα => hch i hs M κ hκ t α hα)
        (fun f hf => ((hKm i).1 f hf).trans (le_max_right 1 Km)) hwre z.2 hz
      have hP' : ‖wP W i e₂ (((-c.y : ℝ) : ℂ) + z.1 * I)‖ ≤ a * wg z.1 := by
        refine (hwP B W i e₂ hT _ (by simp [abs_of_pos hy, hy1]) (by simp [hy.ne'])).trans_eq ?_
        simp [a, abs_of_pos hy]
      have hQ : ‖otherVariablesWeight W i e₂ d z.2.1‖ ≤ b' ^ Fintype.card d.s * ∏ j, wg (z.2.1 j) := by
        rw [otherVariablesWeight, norm_prod]
        refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
          (hwP B W i e₂ hT _ (by simp [abs_of_pos hι]; linarith) (by simp [hι.ne'])).trans_eq
            (?_ : _ = b' * wg (z.2.1 j))).trans_eq ?_
        · have e : W.T i ^ (e₂ * (4 * W.ι i)) = Real.exp (4 * e₂) := by
            rw [Real.rpow_def_of_pos hT]
            congr 1
            have : Real.log (W.T i) ≠ 0 := by have := hs.L2; simp only [TowerWithFamilies.𝓛] at this; linarith
            simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]; field_simp
          simp [abs_of_pos hι, b', e]
        · simp [Finset.prod_mul_distrib]
      rw [FlippedLineIntegrand, norm_mul, norm_mul]
      refine mul_le_mul hP' (mul_le_mul hQ hF (norm_nonneg _) ((norm_nonneg _).trans hQ)) (by positivity)
        ((norm_nonneg _).trans hP')
    · rw [Finset.prod_mul_distrib]; ring
  rw [← Finset.mul_sum]
  have hb'J : (b' * J) ^ Fintype.card d.s ≤ Q ^ c.R * W.T i ^ c.R := by
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h0) ?_)
    · refine le_trans (le_of_eq ?_) (mul_le_mul (le_max_right 1 _) hLT hL0 (by positivity))
      simp only [b', TowerWithFamilies.ι]
      field_simp
    · rw [Fintype.card_coe]
      exact ((Finset.card_le_univ d.s).trans (by simp)).trans hrR
  have hE0 : 0 ≤ E := by positivity
  have ha0 : 0 ≤ a * J := by positivity
  refine (mul_le_mul_of_nonneg_left ((sum_pow (ks X m) (IsAdmissibleKind W c i M) _ (fun κ h => kindPool_of_mem_kindTuples X h)
    (fun k hk => mul_nonneg measureReal_nonneg (inv_nonneg.2 (hρ k hk).le))
    (ArtinGaloisProofs.IdlePieceBound.sum_le_im hS0 hρ him')).trans (pow_le_pow_right₀ hS1 hm)) (by positivity)).trans ?_
  calc a * J * ((b' * J) ^ Fintype.card d.s * E) * S ^ c.R
      ≤ a * J * ((Q ^ c.R * W.T i ^ c.R) * ((2 * b) ^ (c.R * c.R) * (2 * b) ^ c.R * b ^ c.R *
          (Kl ^ nB * (nB + 1 : ℝ) ^ nB * W.T i) * b ^ c.R * max 1 Km)) * S ^ c.R := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hb'J ?_ hE0 (by positivity)) ha0)
          (by positivity)
        simp only [E]
        gcongr
    _ = (Kw / c.y * J) * Q ^ c.R * ((2 * Kb) ^ (c.R * c.R) * (2 * Kb) ^ c.R * Kb ^ c.R * (Kl ^ nB * (nB + 1 : ℝ) ^ nB) *
          Kb ^ c.R * max 1 Km * (max 1 Ki) ^ c.R) * W.T i ^ (e₂ * (-c.y) + D) := by
        have e : ∀ (k : ℕ) (u : ℝ), W.T i ^ ((k : ℝ) * u) = (W.T i ^ u) ^ k := fun k u => by
          rw [mul_comm, Real.rpow_mul hT.le, Real.rpow_natCast]
        simp only [a, b, S, D, Real.rpow_add hT, Real.rpow_one, Real.rpow_natCast, e, mul_pow]
        ring
    _ ≤ _ := by
        refine (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos h0 ?_)).trans (by linarith)
        have := (div_le_iff₀ hy).1 he₂
        linarith
