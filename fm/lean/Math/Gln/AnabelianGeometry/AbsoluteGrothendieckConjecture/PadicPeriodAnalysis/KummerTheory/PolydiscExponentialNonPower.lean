import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

lemma binom_mid {R : Type*} [CommRing R] (v w : R) (q : ℕ) :
    (v + w) ^ (q + 1) - v ^ (q + 1) - w ^ (q + 1) =
      ∑ k ∈ Finset.range q, w ^ (k + 1) * v ^ (q - k) * (((q + 1).choose (k + 1) : ℕ) : R) := by
  rw [add_comm v w, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    Nat.choose_zero_right, Nat.sub_zero, zero_add]
  have e : ∀ k ∈ Finset.range q, w ^ (k + 1) * v ^ (q + 1 - (k + 1)) *
      (((q + 1).choose (k + 1) : ℕ) : R) =
      w ^ (k + 1) * v ^ (q - k) * (((q + 1).choose (k + 1) : ℕ) : R) := by
    intro k _; rw [Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl e]
  ring

lemma w_OP_top {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) : f ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hf).1,
    show ∀ I, MvPowerSeries.coeff I f ∈ (⊤ : Subfield Cp) from fun _ => Subfield.mem_top _⟩

lemma w_gauss_pow {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (n : ℕ) :
    S.gauss (f ^ n) = S.gauss f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w_gauss_one]
  | succ n ih =>
    rw [pow_succ, w_gauss_mul_eq S (pow_mem hf n) hf, ih, pow_succ]

lemma w_natCast_eq (n : ℕ) : ((n : S.PS)) = MvPowerSeries.C (n : Cp) :=
  (map_natCast MvPowerSeries.C n).symm

lemma w_natCast_mem (n : ℕ) : (n : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := natCast_mem _ n

lemma w_gauss_natCast_mul (n : ℕ) (f : S.PS) :
    S.gauss ((n : S.PS) * f) = ‖(n : Cp)‖ * S.gauss f := by
  rw [w_natCast_eq, gauss_C_mul₂]

lemma w_gauss_pos {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hf0 : f ≠ 0) : 0 < S.gauss f := by
  rcases (gauss_nonneg₂ S f).eq_or_lt with h | h
  · exfalso
    apply hf0
    exact (MvPowerSeries.gaussNorm_eq_zero_iff _ _ f norm_zero (fun a => norm_nonneg a)
      (fun x hx => norm_eq_zero.mp hx) (aedeca_rad_pos S) (hasGaussNorm_rad_of_mem_restricted S hf)).mp h.symm
  · exact h

lemma w_ultra3 {a b c : S.PS} (ha : a ∈ S.PolydiscTateAlgebra ⊤) (hb : b ∈ S.PolydiscTateAlgebra ⊤) (hc : c ∈ S.PolydiscTateAlgebra ⊤)
    {K : ℝ} (h1 : S.gauss a < K) (h2 : S.gauss b < K) (h3 : S.gauss c < K) :
    S.gauss (a - b + c) < K := by
  have e1 := gauss_add_le_max S (sub_mem ha hb) hc
  have e2 := gauss_add_le_max S ha (neg_mem hb)
  rw [gauss_neg, ← sub_eq_add_neg] at e2
  exact lt_of_le_of_lt e1 (max_lt (lt_of_le_of_lt e2 (max_lt h1 h2)) h3)

theorem w_notPow_OP (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p)
    (i0 : Fin S.g) (hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖)
    (hlo : expConvergenceRadius p / p < S.rad i0 * ‖lam i0‖) {u v : S.PS} (hu : u ∈ S.PolydiscTateAlgebra ⊤)
    (hv : v ∈ S.PolydiscTateAlgebra ⊤) (hv0 : v ≠ 0) : u ^ p ≠ S.expLin lam * v ^ p := by
  intro h
  have hom := padicExpRadius_pos (p := p)
  rw [← expConvergenceRadius_defs_eq] at hom
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpinv := inv_prime_lt_one₃ (p := p)
  have hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hE : S.expLin lam ∈ S.PolydiscTateAlgebra ⊤ := w_exp_mem lam (fun _ => Subfield.mem_top _) hlam
  have hE1 : S.expLin lam - 1 ∈ S.PolydiscTateAlgebra ⊤ := sub_mem hE (one_mem _)
  set Y := S.rad i0 * ‖lam i0‖ with hY
  have hY1 : S.gauss (S.expLin lam - 1) = Y := w_exp_sub_one lam hlam i0 hmax
  have hEn : S.gauss (S.expLin lam) = 1 := w_exp_gauss lam hlam i0 hmax
  have hYpos : 0 < Y := lt_trans (div_pos hom hp0) hlo
  set w := u - v with hwdef
  have hw : w ∈ S.PolydiscTateAlgebra ⊤ := sub_mem hu hv
  set V := S.gauss v with hV
  set W := S.gauss w with hW
  have hVpos : 0 < V := w_gauss_pos S hv hv0
  have huvw : u = v + w := by rw [hwdef]; ring
  have hkey : (v + w) ^ p - v ^ p = (S.expLin lam - 1) * v ^ p := by
    rw [← huvw, h]; ring
  have hkeyN : S.gauss ((v + w) ^ p - v ^ p) = Y * V ^ p := by
    rw [hkey, w_gauss_mul_eq S hE1 (pow_mem hv p), hY1, w_gauss_pow S hv]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_le; omega⟩
  set M : S.PS := ∑ k ∈ Finset.range q, w ^ (k + 1) * v ^ (q - k) * ((p.choose (k + 1) : ℕ) : S.PS)
    with hMdef
  have hbinom : (v + w) ^ p - v ^ p - w ^ p = M := by
    have h0 := binom_mid v w q
    rw [← hq] at h0
    rw [hMdef, h0]
  have hterm_mem : ∀ k ∈ Finset.range q, w ^ (k + 1) * v ^ (q - k) *
      ((p.choose (k + 1) : ℕ) : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := fun k _ =>
    mul_mem (mul_mem (pow_mem hw _) (pow_mem hv _)) (w_natCast_mem S _)
  have hterm_N : ∀ k ∈ Finset.range q, S.gauss (w ^ (k + 1) * v ^ (q - k) *
      ((p.choose (k + 1) : ℕ) : S.PS)) ≤ (p : ℝ)⁻¹ * (W ^ (k + 1) * V ^ (q - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mul_comm, w_gauss_natCast_mul, w_gauss_mul_eq S (pow_mem hw _) (pow_mem hv _),
      w_gauss_pow S hw, w_gauss_pow S hv]
    have hdvd : p ∣ p.choose (k + 1) := hp.out.dvd_choose_self (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.cast_mul, norm_mul, hpC]
    have hm1 : ‖(m : Cp)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one Cp m
    have hnn : 0 ≤ W ^ (k + 1) * V ^ (q - k) :=
      mul_nonneg (pow_nonneg (gauss_nonneg₂ S w) _) (pow_nonneg hVpos.le _)
    calc (p : ℝ)⁻¹ * ‖(m : Cp)‖ * (W ^ (k + 1) * V ^ (q - k))
        ≤ (p : ℝ)⁻¹ * 1 * (W ^ (k + 1) * V ^ (q - k)) := by gcongr
      _ = _ := by ring
  have hM : M ∈ S.PolydiscTateAlgebra ⊤ := by
    rw [hMdef]; exact sum_mem hterm_mem
  rcases le_or_gt W (expConvergenceRadius p * V) with hsmall | hlarge
  ·
    have hb1 : S.gauss M ≤ expConvergenceRadius p / p * V ^ p := by
      rw [hMdef]
      refine (sum_mem_restricted_and_gauss_le S _ _ (by positivity) fun k hk => ⟨hterm_mem k hk, ?_⟩).2
      refine (hterm_N k hk).trans ?_
      rw [Finset.mem_range] at hk
      have hW0 := gauss_nonneg₂ S w
      calc (p : ℝ)⁻¹ * (W ^ (k + 1) * V ^ (q - k))
          ≤ (p : ℝ)⁻¹ * ((expConvergenceRadius p * V) ^ (k + 1) * V ^ (q - k)) := by gcongr
        _ = (p : ℝ)⁻¹ * expConvergenceRadius p ^ (k + 1) * V ^ p := by
            rw [mul_pow, hq]; rw [show q + 1 = (k + 1) + (q - k) by omega, pow_add]; ring
        _ ≤ (p : ℝ)⁻¹ * expConvergenceRadius p * V ^ p := by
            gcongr
            exact pow_le_of_le_one hom.le padicExpRadius_le_one (by omega)
        _ = expConvergenceRadius p / p * V ^ p := by ring
    have hb2 : S.gauss (w ^ p) ≤ expConvergenceRadius p / p * V ^ p := by
      rw [w_gauss_pow S hw, expConvergenceRadius_defs_eq, ← padicExpRadius_pow_p, ← mul_pow]
      exact pow_le_pow_left₀ (gauss_nonneg₂ S w) hsmall p
    have hsum : (v + w) ^ p - v ^ p = M + w ^ p := by rw [← hbinom]; ring
    have hle : S.gauss ((v + w) ^ p - v ^ p) ≤ expConvergenceRadius p / p * V ^ p := by
      rw [hsum]; exact (gauss_add_le_max S hM (pow_mem hw p)).trans (max_le hb1 hb2)
    rw [hkeyN] at hle
    have : expConvergenceRadius p / p * V ^ p < Y * V ^ p := mul_lt_mul_of_pos_right hlo (pow_pos hVpos p)
    linarith
  have hWpos : 0 < W := lt_of_le_of_lt (mul_nonneg hom.le hVpos.le) hlarge
  have hMlt : S.gauss M < W ^ p := by
    rw [hMdef]
    refine (w_gauss_sum_lt S _ _ (pow_pos hWpos p) fun k hk => ⟨hterm_mem k hk, ?_⟩).2
    refine lt_of_le_of_lt (hterm_N k hk) ?_
    rw [Finset.mem_range] at hk
    have hj : 1 ≤ q - k := by omega
    have h1 : (p : ℝ)⁻¹ ≤ expConvergenceRadius p ^ (q - k) := by
      rw [expConvergenceRadius_defs_eq, ← padicExpRadius_pow, show p - 1 = q by omega]
      exact pow_le_pow_of_le_one hom.le padicExpRadius_le_one (by omega)
    have h2 : (expConvergenceRadius p * V) ^ (q - k) < W ^ (q - k) :=
      pow_lt_pow_left₀ hlarge (mul_nonneg hom.le hVpos.le) (by omega)
    calc (p : ℝ)⁻¹ * (W ^ (k + 1) * V ^ (q - k))
        ≤ expConvergenceRadius p ^ (q - k) * (W ^ (k + 1) * V ^ (q - k)) := by gcongr
      _ = W ^ (k + 1) * (expConvergenceRadius p * V) ^ (q - k) := by rw [mul_pow]; ring
      _ < W ^ (k + 1) * W ^ (q - k) := mul_lt_mul_of_pos_left h2 (pow_pos hWpos _)
      _ = W ^ p := by rw [← pow_add]; congr 1; omega
  have hident : (S.expLin lam - 1) * v ^ p - w ^ p = M := by linear_combination hbinom - hkey
  have hWY : S.gauss ((S.expLin lam - 1) * v ^ p) = S.gauss (w ^ p) :=
    w_gauss_eq_of_sub_lt S (mul_mem hE1 (pow_mem hv p)) (pow_mem hw p)
      (by rw [hident, w_gauss_pow S hw]; exact hMlt)
  rw [w_gauss_mul_eq S hE1 (pow_mem hv p), hY1, w_gauss_pow S hv,
    w_gauss_pow S hw] at hWY
  set D := pderiv (R := Cp) i0 with hD
  have hr : 0 < S.rad i0 := aedeca_rad_pos S i0
  have hDmem : ∀ f, f ∈ S.PolydiscTateAlgebra ⊤ → D f ∈ S.PolydiscTateAlgebra ⊤ := fun f hf => w_pderiv_mem S hf i0
  have hDle : ∀ f, f ∈ S.PolydiscTateAlgebra ⊤ → S.rad i0 * S.gauss (D f) ≤ S.gauss f :=
    fun f hf => w_gauss_pderiv_le S hf i0
  have hDE : D (S.expLin lam - 1) = MvPowerSeries.C (lam i0) * S.expLin lam := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, hD, w_pderiv_exp]
  have hid : MvPowerSeries.C (lam i0) * S.expLin lam * v ^ p =
      (p : S.PS) * (w ^ (p - 1) * D w) -
        (S.expLin lam - 1) * ((p : S.PS) * (v ^ (p - 1) * D v)) + D M := by
    have h0 : w ^ p - (S.expLin lam - 1) * v ^ p + M = 0 := by rw [← hident]; ring
    have h1 := congrArg D h0
    rw [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
      hDE, map_zero] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    linear_combination -h1
  set K := Y * V ^ p / S.rad i0 with hK
  have hVp : 0 < V ^ p := pow_pos hVpos p
  have hA : S.gauss ((p : S.PS) * (w ^ (p - 1) * D w)) < K := by
    rw [hK, lt_div_iff₀ hr, w_gauss_natCast_mul, hpC,
      w_gauss_mul_eq S (pow_mem hw _) (hDmem w hw), w_gauss_pow S hw]
    have h1 := hDle w hw
    calc (p : ℝ)⁻¹ * (W ^ (p - 1) * S.gauss (D w)) * S.rad i0
        = (p : ℝ)⁻¹ * W ^ (p - 1) * (S.rad i0 * S.gauss (D w)) := by ring
      _ ≤ (p : ℝ)⁻¹ * W ^ (p - 1) * W := by gcongr
      _ = (p : ℝ)⁻¹ * W ^ p := by rw [pow_prime_eq_pow_pred_mul (p := p) W]; ring
      _ < 1 * W ^ p := mul_lt_mul_of_pos_right hpinv (pow_pos hWpos p)
      _ = Y * V ^ p := by rw [one_mul, hWY]
  have hB : S.gauss ((S.expLin lam - 1) * ((p : S.PS) * (v ^ (p - 1) * D v))) < K := by
    rw [hK, lt_div_iff₀ hr, w_gauss_mul_eq S hE1 (mul_mem (w_natCast_mem S p)
      (mul_mem (pow_mem hv _) (hDmem v hv))), hY1, w_gauss_natCast_mul, hpC,
      w_gauss_mul_eq S (pow_mem hv _) (hDmem v hv), w_gauss_pow S hv]
    have h1 := hDle v hv
    calc Y * ((p : ℝ)⁻¹ * (V ^ (p - 1) * S.gauss (D v))) * S.rad i0
        = Y * (p : ℝ)⁻¹ * V ^ (p - 1) * (S.rad i0 * S.gauss (D v)) := by ring
      _ ≤ Y * (p : ℝ)⁻¹ * V ^ (p - 1) * V := by gcongr
      _ = (p : ℝ)⁻¹ * (Y * V ^ p) := by rw [pow_prime_eq_pow_pred_mul (p := p) V]; ring
      _ < 1 * (Y * V ^ p) := mul_lt_mul_of_pos_right hpinv (mul_pos hYpos hVp)
      _ = Y * V ^ p := one_mul _
  have hC : S.gauss (D M) < K := by
    rw [hK, lt_div_iff₀ hr, mul_comm]
    exact lt_of_le_of_lt (hDle M hM) (by rw [hWY]; exact hMlt)
  have hsum := w_ultra3 S (mul_mem (w_natCast_mem S p) (mul_mem (pow_mem hw _)
    (hDmem w hw))) (mul_mem hE1 (mul_mem (w_natCast_mem S p) (mul_mem (pow_mem hv _)
    (hDmem v hv)))) (hDmem M hM) hA hB hC
  rw [← hid, w_gauss_mul_eq S (mul_mem (C_mem_restricted_top S _) hE) (pow_mem hv p),
    gauss_C_mul₂, hEn, w_gauss_pow S hv, hK, lt_div_iff₀ hr] at hsum
  have : ‖lam i0‖ * 1 * V ^ p * S.rad i0 = Y * V ^ p := by rw [hY]; ring
  linarith

theorem w_notPow {F : Subfield Cp} (lam : Fin S.g → Cp) (hF : ∀ j, lam j ∈ F)
    (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p)
    (i0 : Fin S.g) (hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖)
    (hlo : expConvergenceRadius p / p < S.rad i0 * ‖lam i0‖) (z : FractionRing (S.PolydiscTateAlgebra F)) :
    z ^ p ≠ algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F))
      ⟨S.expLin lam, w_exp_mem lam hF hlam⟩ := by
  intro hz
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := S.PolydiscTateAlgebra F) z
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hvK : algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)) v ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  rw [div_pow, div_eq_iff (pow_ne_zero _ hvK), ← map_pow, ← map_pow, ← map_mul] at hz
  have huv := IsFractionRing.injective (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)) hz
  have huv' : (u : S.PS) ^ p = S.expLin lam * (v : S.PS) ^ p := by
    have := congrArg (fun x : S.PolydiscTateAlgebra F => (x : S.PS)) huv
    simpa using this
  exact w_notPow_OP S lam hlam i0 hmax hlo (w_OP_top S u.2) (w_OP_top S v.2)
    (fun h => hv0 (Subtype.ext h)) huv'

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
