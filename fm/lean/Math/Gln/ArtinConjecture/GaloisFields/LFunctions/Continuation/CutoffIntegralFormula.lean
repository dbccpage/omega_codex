import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.MovingLines
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Tail
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.EmptyConfigurationTerm

theorem hat_iter : ∀ (j : ℕ) (f : ℝ → ℂ), ContDiff ℝ j f → HasCompactSupport f → ∀ z : ℂ,
    hat (iteratedDeriv j f) z = (-z) ^ j * hat f z := by
  intro j
  induction j with
  | zero => intro f _ _ z; simp
  | succ j ih =>
    intro f hf hc z
    have h : ContDiff ℝ j (deriv f) := by
      have : ContDiff ℝ ((j : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
      exact this.deriv'
    rw [iteratedDeriv_succ', ih _ h hc.deriv, hat_deriv (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))) hc, pow_succ]
    ring

theorem hat_pow {f : ℝ → ℂ} {a b E : ℝ} {r : ℕ} (hab : a ≤ b) (hf : ContDiff ℝ r f) (hs : tsupport f ⊆ Icc a b)
    (hM : ∀ k ≤ r, ∀ ν, ‖iteratedDeriv k f ν‖ ≤ 1) (z : ℂ) (hE : ∀ ν ∈ Icc a b, Real.exp (z.re * ν) ≤ E) :
    (1 + ‖z‖) ^ r * ‖hat f z‖ ≤ 2 ^ r * (2 * (E * (b - a))) := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport f).trans hs)
  have ht : ∀ k (g : ℝ → ℂ), tsupport (iteratedDeriv k g) ⊆ tsupport g := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  have h : ∀ k ≤ r, ‖z‖ ^ k * ‖hat f z‖ ≤ E * (b - a) := by
    intro k hk
    have h1 := hat_le (z := z) hab ((ht k f).trans hs) (hM k hk) hE
    rw [hat_iter k f (hf.of_le (by exact_mod_cast hk)) hc, norm_mul, norm_pow, norm_neg, one_mul] at h1
    exact h1
  have h0 := h 0 (Nat.zero_le r)
  rw [pow_zero, one_mul] at h0
  have h2 : (1 + ‖z‖) ^ r ≤ 2 ^ r * (1 + ‖z‖ ^ r) := by
    rcases le_total ‖z‖ 1 with hz | hz
    · calc (1 + ‖z‖) ^ r ≤ 2 ^ r := by gcongr; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg z) r])
    · calc (1 + ‖z‖) ^ r ≤ (2 * ‖z‖) ^ r := by gcongr; linarith
        _ = 2 ^ r * ‖z‖ ^ r := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
  calc (1 + ‖z‖) ^ r * ‖hat f z‖ ≤ 2 ^ r * (1 + ‖z‖ ^ r) * ‖hat f z‖ := by gcongr
    _ = 2 ^ r * (‖hat f z‖ + ‖z‖ ^ r * ‖hat f z‖) := by ring
    _ ≤ _ := by gcongr; linarith [h r le_rfl]

theorem G_bd {f : ℝ → ℂ} {Lf : ℂ → ℂ} {a b E P : ℝ} {q : ℕ} (hab : a ≤ b) (hP : 0 ≤ P) (z : ℂ)
    (hf : ContDiff ℝ (q + 2 : ℕ) f) (hs : tsupport f ⊆ Icc a b)
    (hM : ∀ k ≤ q + 2, ∀ ν, ‖iteratedDeriv k f ν‖ ≤ 1) (hE : ∀ ν ∈ Icc a b, Real.exp (z.re * ν) ≤ E)
    (hL : ‖Lf z‖ ≤ P * (1 + ‖z‖) ^ q) :
    ‖hat f z * Lf z‖ ≤ P * (2 ^ (q + 2) * (2 * (E * (b - a)))) * w1 z.im := by
  have h := hat_pow hab hf hs hM z hE
  have hw : (1 + z.im ^ 2) ≤ (1 + ‖z‖) ^ 2 := by
    nlinarith [Complex.abs_im_le_norm z, sq_abs z.im, norm_nonneg z, abs_nonneg z.im]
  unfold w1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  calc ‖hat f z‖ * ‖Lf z‖ * (1 + z.im ^ 2) ≤ ‖hat f z‖ * (P * (1 + ‖z‖) ^ q) * (1 + ‖z‖) ^ 2 := by gcongr
    _ = P * ((1 + ‖z‖) ^ (q + 2) * ‖hat f z‖) := by ring
    _ ≤ _ := by gcongr

theorem cpow_len {n : ℕ} (hn : 1 ≤ n) (z : ℂ) : (n : ℂ) ^ (-z) = exp (-(z * (Real.log n : ℝ))) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (by omega)), Complex.natCast_log]
  ring_nf

variable {B : Base} (W : TowerWithFamilies B)

def tl (i : W.Fam) (g : W.K) (p : B.P) : ℂ := W.tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ)
def bb (i : W.Fam) (g : W.K) (p : B.P) : ℂ := W.φ p * tl W i g p

theorem sh_bb_eq_mul (i : W.Fam) (g : W.K) (v : ℂ) (p : B.P) : sh (bb W i g) v p = sh W.φ v p * tl W i g p := by
  simp only [sh, bb]; ring

theorem countableP (hB : B.toPlaces.HasBoundedNormMultiplicity) : Countable B.P := by
  obtain ⟨-, Mb, hm⟩ := hB
  rw [← Set.countable_univ_iff]
  have : (Set.univ : Set B.P) = ⋃ m, {p : B.P | nm p = m} := by ext p; simp
  rw [this]
  exact Set.countable_iUnion fun m => (hm m).1.countable

theorem summable_norm_sh_bb (hT : ArtinGalois.MeanValueSeriesProperties.MeanValueBasicProperties) {c : Consts} (hW : W.Ax c) (i : W.Fam) (g : W.K) (v : ℂ) (hv : 2 ≤ v.re) :
    Summable fun p => ‖sh (bb W i g) v p‖ := by
  obtain ⟨hmono, -, hpoly, -⟩ := hT
  obtain ⟨hn, -, hs, -⟩ := hmono B.toPlaces hW.pl
  obtain ⟨-, hp⟩ := hpoly B c W hW.pl hW.a3
  obtain ⟨K, -, hK⟩ := hW.a4.b41
  have hθ : 0 ≤ c.ϑ := by unfold Consts.ϑ; positivity
  have hl : ∀ p, ‖tl W i g p‖ ≤ (W.N : ℝ) + 2 := by
    intro p
    have hd : 1 ≤ Real.sqrt (deg p) := Real.one_le_sqrt.2 (by exact_mod_cast p.1.2.2.2)
    have hx := ((hp i).2.2.1 p g).2
    have e : tl W i g p = W.x i p g + mu p / (Real.sqrt (deg p) : ℂ) := by
      unfold tl TowerWithFamilies.x; ring
    have hmu : ‖mu p / (Real.sqrt (deg p) : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (div_le_one (by linarith)).2 (le_trans ?_ hd)
      unfold mu; split_ifs <;> simp
    rw [e]; linarith [norm_add_le (W.x i p g) (mu p / (Real.sqrt (deg p) : ℂ))]
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) ((hs 2 (by norm_num)).mul_left (|K| * ((W.N : ℝ) + 2)))
  have hn2 : (2 : ℝ) ≤ nm p := by exact_mod_cast (hn p).2.2.2
  have hφ : ‖W.φ p‖ ≤ |K| := by
    unfold TowerWithFamilies.φ off
    split_ifs
    · simp
    · exact (hK p).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg K) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))))
  rw [sh_bb_eq_mul, norm_mul, sh, norm_mul, Complex.norm_natCast_cpow_of_pos (by have := (hn p).2.2.2; omega), Complex.neg_re]
  have h3 : (nm p : ℝ) ^ (-v.re) ≤ (nm p : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ‖W.φ p‖ * (nm p : ℝ) ^ (-v.re) * ‖tl W i g p‖ ≤ |K| * (nm p : ℝ) ^ (-(2 : ℝ)) * ((W.N : ℝ) + 2) := by
        gcongr; exact hl p
    _ = _ := by ring

theorem act_eq (hT : ArtinGalois.MeanValueSeriesProperties.MeanValueBasicProperties) {c : Consts} (hW : W.Ax c) (i : W.Fam) {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hη : ContDiff ℝ 2 η) (hs : tsupport η ⊆ Icc a b) (hM : ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k η ν‖ ≤ 1)
    {τ : W.Mem i} (hτ : τ ∈ W.good i) {u : ℂ} (hu : 0 ≤ u.re) :
    2 * Real.pi * ArtinGalois.A9.act W i η (powerSeriesExp (lin fun p z => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ))) u (W.ev i τ) =
      ∫ t : ℝ, hat η ((2 : ℝ) + t * I) * W.L i τ (u + ((2 : ℝ) + t * I)) := by
  have hT' := hT
  obtain ⟨hmono, hmexp, -⟩ := hT
  obtain ⟨hn, hfin, -, hlen, hsh, -, -, hexp⟩ := hmono B.toPlaces hW.pl
  haveI := countableP hW.pl
  set g := (W.ev i τ).2
  set b' := bb W i g with hb'
  set co : (B.P →₀ ℕ) → ℂ := fun μ => mono (sh b' u) μ / (fact μ : ℂ) with hco
  have hne : ∀ μ : B.P →₀ ℕ, η (Real.log (len μ)) ≠ 0 → (len μ : ℝ) ≤ Real.exp b := by
    intro μ h
    have := (hs (subset_tsupport η h)).2
    have h1 : (0 : ℝ) < len μ := by exact_mod_cast (hlen μ μ).2.1
    exact (Real.log_le_iff_le_exp h1).1 this
  set s := ((hfin (Real.exp b)).2).toFinset with hsdef
  have hact : ArtinGalois.A9.act W i η (powerSeriesExp (lin fun p z => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ))) u (W.ev i τ) =
      ∑ μ ∈ s, η (Real.log (len μ)) * co μ := by
    unfold ArtinGalois.A9.act
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun μ hμ => by
      simp only [hsdef, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      refine hne μ fun h => hμ ?_
      simp [h]), Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, (hmexp B.toPlaces (W.Pt i → ℂ)).2.2.2.1, Pi.smul_apply, Finsupp.prod, Finset.prod_apply]
    simp only [Pi.pow_apply, smul_eq_mul, hco]
    rw [show sh b' u = fun p => sh W.φ u p * tl W i g p from funext (sh_bb_eq_mul W i g u)]
    simp only [mono, Finsupp.prod, tl, mul_pow, Finset.prod_mul_distrib, g]
    ring
  have key : ∀ (v : ℂ) μ, mono (sh b' (u + v)) μ / (fact μ : ℂ) = co μ * exp (-(v * (Real.log (len μ) : ℝ))) := by
    intro v μ
    simp only [hco]
    rw [hsh, hsh, ← cpow_len (hlen μ μ).2.1, neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by have := (hlen μ μ).2.1; omega))]
    ring
  have hre : ∀ t : ℝ, 2 ≤ (u + ((2 : ℝ) + t * I)).re := fun t => by simp; linarith
  have hL : ∀ t : ℝ, HasSum (fun μ => co μ * exp (-(((2 : ℝ) + t * I) * (Real.log (len μ) : ℝ))))
      (W.L i τ (u + ((2 : ℝ) + t * I))) := by
    intro t
    rw [hW.g1.eq i τ hτ _ (by linarith [hre t])]
    have := (hexp _ (summable_norm_sh_bb W hT' hW i g _ (hre t))).1
    simp only [← hb', key] at this
    convert this using 3
    funext p
    exact (sh_bb_eq_mul W i g _ p).symm
  have hhat : Integrable fun t : ℝ => hat η ((2 : ℝ) + t * I) :=
    (w1_int.const_mul _).mono' (((hat_differentiable hη.continuous (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc ((subset_tsupport η).trans hs))).continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t => hat_decay hab hη hs hM 2 t (E := Real.exp (2 * b))
        (fun ν hν => Real.exp_le_exp.2 (by linarith [hν.2])))
  set F : (B.P →₀ ℕ) → ℝ → ℂ := fun μ t =>
    co μ * (hat η ((2 : ℝ) + t * I) * exp (-(((2 : ℝ) + t * I) * (Real.log (len μ) : ℝ)))) with hF
  have hnorm : ∀ μ t, ‖F μ t‖ = ‖mono (sh b' (u + 2)) μ‖ / (fact μ : ℝ) * ‖hat η ((2 : ℝ) + t * I)‖ := by
    intro μ t
    have h := congrArg norm (key 2 μ)
    rw [norm_div, Complex.norm_natCast, norm_mul, Complex.norm_exp] at h
    simp only [hF, norm_mul, Complex.norm_exp, h]
    simp [-Complex.natCast_log]
    ring
  have hFi : ∀ μ, Integrable (F μ) := fun μ =>
    (hhat.norm.const_mul (‖mono (sh b' (u + 2)) μ‖ / (fact μ : ℝ))).mono'
      ((aestronglyMeasurable_const.mul (hhat.1.mul (by fun_prop : Continuous fun t : ℝ =>
        exp (-(((2 : ℝ) + t * I) * (Real.log (len μ) : ℝ)))).aestronglyMeasurable)))
      (Eventually.of_forall fun t => (hnorm μ t).le)
  have hsum : Summable fun μ => ∫ t, ‖F μ t‖ := by
    simp only [hnorm, integral_const_mul]
    exact ((hexp _ (summable_norm_sh_bb W hT' hW i g (u + 2) (by simp; linarith))).2.summable).mul_right _
  have hval : ∀ μ, ∫ t, F μ t = co μ * (2 * Real.pi * η (Real.log (len μ))) := fun μ => by
    simp only [hF, integral_const_mul]
    rw [hat_inv hab hη hs hM 2 (Real.log (len μ))]
  have hswap := integral_tsum_of_summable_integral_norm hFi hsum
  simp only [hval] at hswap
  rw [tsum_eq_sum (s := s) (fun μ hμ => by
    have : η (Real.log (len μ)) = 0 := by
      by_contra h
      exact hμ (by simpa [hsdef] using hne μ h)
    simp [this])] at hswap
  rw [hact, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => by ring) (hswap.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)))
  have := ((hL t).mul_left (hat η ((2 : ℝ) + t * I))).tsum_eq
  simp only [hF]
  rw [← this]
  exact tsum_congr fun μ => by ring

end ArtinGaloisProofs.A6Tail
