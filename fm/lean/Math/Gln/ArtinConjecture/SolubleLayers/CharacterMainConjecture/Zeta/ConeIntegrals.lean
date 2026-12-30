import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Shintani
noncomputable section
namespace ArtinSoluble.C.Zeta.Cones
open Function Matrix MeasureTheory
open scoped ENNReal
variable {n : ℕ} (u : Fin n → Fin (n + 1) → ℝ)

def orth (J : Type) : Set (J → ℝ) := {t | ∀ i, 0 < t i}

theorem orth_eq (J : Type) : orth J = Set.univ.pi fun _ => Set.Ioi 0 := by ext; simp [orth]
theorem measurable_orth {J : Type} [Fintype J] : MeasurableSet (orth J) := orth_eq J ▸ .univ_pi fun _ => measurableSet_Ioi

def unit (m : Fin n → ℤ) (σ : Fin (n + 1)) : ℝ := Real.exp (∑ j, m j * u j σ)

theorem unit_pos (m σ) : 0 < unit u m σ := Real.exp_pos _

def kuhnInt (f : (Fin (n + 1) → ℝ) → ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) * ((vertices u (0, π)).det * ∫ t in orth _, f (t ᵥ* vertices u (0, π)))

def weight (c : ShintaniSimplexIndex n) (h : Fin (n + 1) → ℝ) : ℂ :=
  ((· ᵥ* vertices u c) '' orth _).indicator (fun _ => ((c.2.sign * SignType.sign (vertices u c).det : ℤ) : ℂ)) h

theorem embedding {V : Matrix (Fin n) (Fin n) ℝ} (h : V.det ≠ 0) : MeasurableEmbedding (· ᵥ* V) :=
  Continuous.measurableEmbedding (by fun_prop) (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.isUnit))

theorem measurable_weight (c) : Measurable (weight u c) := by
  by_cases h : (vertices u c).det = 0
  · unfold weight; simp [h]
  · exact measurable_const.indicator ((embedding h).measurableSet_image.2 measurable_orth)

theorem kuhnInt_eq (f) : kuhnInt u f = ∑ π, ∫ h in orth _, weight u (0, π) h * f h := by
  refine Finset.sum_congr rfl fun π _ => ?_
  have sub : (· ᵥ* vertices u (0, π)) '' orth _ ⊆ orth _ := by
    rintro _ ⟨t, ht, rfl⟩ σ; exact Finset.sum_pos (fun i _ => mul_pos (ht i) (Real.exp_pos _)) Finset.univ_nonempty
  simp only [weight, ← Set.indicator_mul_left]
  generalize vertices u (0, π) = V at sub
  by_cases h : V.det = 0
  · simp [h]
  have d : (toLin' Vᵀ).toContinuousLinearMap.det = V.det := (LinearMap.det_toLin' _).trans V.det_transpose
  rw [setIntegral_indicator ((embedding h).measurableSet_image.2 measurable_orth), Set.inter_eq_right.2 sub,
    integral_image_eq_integral_abs_det_fderiv_smul _ measurable_orth (f := (· ᵥ* V)) (fun x _ =>
      (toLin' Vᵀ).toContinuousLinearMap.hasFDerivWithinAt.congr (fun x _ => (mulVec_transpose V x).symm) (mulVec_transpose V x).symm)
      (embedding h).injective.injOn, integral_smul, integral_const_mul, d]
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, abs_of_neg, abs_of_pos] <;> ring

theorem weight_unit (m π h) : weight u (m, π) (unit u m * h) = weight u (0, π) h := by
  classical
  have e : vertices u (m, π) = vertices u (0, π) * diagonal (unit u m) := by
    ext i σ; simp [vertices, unit, kuhn, add_mul, Finset.sum_add_distrib, ← Real.exp_add, add_comm]
  simp only [weight, Set.indicator_apply, e, det_mul, det_diagonal, sign_mul, sign_pos (Finset.prod_pos fun σ _ => unit_pos u m σ), mul_one]
  refine if_congr (exists_congr fun t => and_congr_right' ?_) rfl rfl
  simp only [← vecMul_vecMul, funext_iff, vecMul_diagonal, Pi.mul_apply, mul_comm (unit u m _), mul_left_inj' (unit_pos u m _).ne']

def Unfolds (s : ℤˣ) : Prop := ∀ {Q : Type} [Countable Q] (f : Q → (Fin (n + 1) → ℝ) → ℂ), (∀ q, IntegrableOn (f q) (orth _)) →
  (Summable fun q => ∫ h in orth _, ‖f q h‖) →
  kuhnInt u (fun h => ∑' x : Q × (Fin n → ℤ), f x.1 (unit u x.2 * h)) = (s : ℤ) * ∑' q, ∫ h in orth _, f q h

variable {u}

theorem exists_unfolds (hu : LinearIndependent ℝ (vecCons 1 u)) (one : ∀ m, ∏ σ, unit u m σ = 1) : ∃ s, Unfolds u s := by
  obtain ⟨s, B, H⟩ := shintani hu
  have ae : ∀ᵐ h ∂volume.restrict (orth _), ∑' c, weight u c h = (s : ℤ) ∧ ∑' c, ‖weight u c h‖ₑ ≤ B := by
    filter_upwards [ae_restrict_of_ae H, ae_restrict_mem measurable_orth] with h H h0
    obtain ⟨S, a, b : ∀ c, c ∈ S ↔ h ∈ (· ᵥ* vertices u c) '' orth _, e⟩ := H h0
    have z (c) (k : c ∉ S) : weight u c h = 0 := Set.indicator_of_notMem (mt (b c).2 k) _
    have w (c) (k : c ∈ S) : weight u c h = (c.2.sign * SignType.sign (vertices u c).det : ℤ) := Set.indicator_of_mem ((b c).1 k) _
    rw [tsum_eq_sum z, tsum_eq_sum (s := S) fun c k => by rw [z c k, enorm_zero], ← e, Int.cast_sum]
    refine ⟨Finset.sum_congr rfl w, (Finset.sum_le_card_nsmul _ _ 1 fun c k => ?_).trans (by simpa)⟩
    rw [w c k]
    rcases Int.units_eq_one_or c.2.sign with e | e <;> cases SignType.sign (vertices u c).det <;> simp [e]
  have emb (m) : MeasurableEmbedding (unit u m * ·) := Continuous.measurableEmbedding (by fun_prop)
    fun a b e => funext fun σ => mul_left_cancel₀ (unit_pos u m σ).ne' (congrFun e σ)
  have mp (m) : MeasurePreserving (unit u m * ·) (volume.restrict (orth _)) (volume.restrict (orth _)) := by
    have k := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := diagonal (unit u m)) (by simp [one])
    rw [show ⇑(toLin' (diagonal (unit u m))) = (unit u m * ·) by ext; simp [mulVec_diagonal]] at k
    have k := MeasurePreserving.restrict_preimage (μb := volume) ⟨(emb m).measurable, k.trans (by simp [one])⟩ measurable_orth
    rwa [show (unit u m * ·) ⁻¹' orth _ = orth _ by ext; simp [orth, unit_pos]] at k
  refine ⟨s, fun {Q} _ f int sum => ?_⟩
  rw [kuhnInt_eq]
  unfold IntegrableOn at int
  generalize volume.restrict (orth (Fin (n + 1))) = μ at *
  let g (x : Q × ShintaniSimplexIndex n) (h) := weight u x.2 h * f x.1 h
  have meas (x) : AEStronglyMeasurable (g x) μ := (measurable_weight u _).aestronglyMeasurable.mul (int _).1
  have fin : ∑' x, ∫⁻ h, ‖g x h‖ₑ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top B) sum.tsum_ofReal_ne_top) ?_
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [← lintegral_tsum fun c => (meas _).enorm, ofReal_integral_norm_eq_lintegral_enorm (int q), ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae (ae.mono fun h k => ?_)
    simp only [g, enorm_mul, ENNReal.tsum_mul_right]; gcongr; exact k.2
  have S : Summable fun x => ∫ h, g x h ∂μ :=
    .of_enorm (ne_top_of_le_ne_top fin (ENNReal.tsum_le_tsum fun _ => enorm_integral_le_lintegral_enorm _))
  have sub {ι : Type} {j : ι → Q × ShintaniSimplexIndex n} (k : Injective j) : ∑' i, ∫⁻ h, ‖g (j i) h‖ₑ ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top fin (ENNReal.tsum_comp_le_tsum_of_injective k fun x => ∫⁻ h, ‖g x h‖ₑ ∂μ)
  trans ∑' x, ∫ h, g x h ∂μ
  · let e : Equiv.Perm (Fin n) × Q × (Fin n → ℤ) ≃ Q × ShintaniSimplexIndex n := (Equiv.prodComm _ _).trans (.prodAssoc _ _ _)
    rw [← e.tsum_eq, Summable.tsum_prod (f := fun x => ∫ h, g (e x) h ∂μ) (S.comp_injective e.injective), tsum_fintype]
    refine Finset.sum_congr rfl fun π _ => Eq.trans ?_ ((integral_tsum (f := fun x h => g (e (π, x)) (unit u x.2 * h))
      (fun x => (meas _).comp_measurePreserving (mp _)) ?_).trans (tsum_congr fun x => (mp _).integral_comp (emb _) (g _)))
    · simp only [← tsum_mul_left]
      exact congrArg _ (funext fun h => tsum_congr fun x => congrArg (· * _) (weight_unit u x.2 π h).symm)
    · exact (tsum_congr fun x => (mp _).lintegral_comp_emb (emb _) (‖g (e (π, x)) ·‖ₑ)).trans_ne
        (sub (e.injective.comp (Prod.mk_right_injective π)))
  · rw [S.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [← integral_tsum (fun _ => meas _) (sub (Prod.mk_right_injective q)), ← integral_const_mul]
    exact integral_congr_ae (ae.mono fun h k => by simp only [g, tsum_mul_right, k.1])

variable {s : ℤˣ}

theorem Unfolds.domain (H : Unfolds u s) {F} (hF : MeasurableSet F) (sub : F ⊆ orth _)
    (un : ∀ᵐ h ∂volume.restrict (orth _), ∃! m, unit u m * h ∈ F) {f : _ → ℂ} (inv : ∀ m, ∀ h ∈ orth _, f (unit u m * h) = f h)
    (int : IntegrableOn f F) : kuhnInt u f = (s : ℤ) * ∫ h in F, f h := by
  refine Eq.trans ?_ ((H (fun _ : Unit => F.indicator f) (fun _ => (int.integrable_indicator hF).integrableOn) .of_finite).trans
    (by simp [setIntegral_indicator hF, Set.inter_eq_right.2 sub]))
  rw [kuhnInt_eq, kuhnInt_eq]
  refine Finset.sum_congr rfl fun π _ => integral_congr_ae ?_
  filter_upwards [un, ae_restrict_mem measurable_orth] with h ⟨m, a, b⟩ h0
  rw [tsum_eq_single ((), m) fun x k => Set.indicator_of_notMem (fun e => k (Prod.ext rfl (b _ e))) _, Set.indicator_of_mem a, inv m h h0]

def term (w : ℕ) (z : Fin n → ℂ) (h : Fin n → ℝ) : ℂ :=
  star (∏ σ, z σ) ^ (w + 1) * (∏ σ, h σ ^ w * Real.exp (-(‖z σ‖ ^ 2 * h σ)) : ℝ)

theorem integral_term (w : ℕ) (z : Fin n → ℂ) : IntegrableOn (term w z) (orth _) ∧
    ∫ h in orth _, term w z h = (w.factorial : ℂ) ^ n / (∏ σ, z σ) ^ (w + 1) ∧ ∫ h in orth _, ‖term w z h‖ = ‖∫ h in orth _, term w z h‖ := by
  unfold term
  by_cases z0 : ∏ σ, z σ = 0
  · simp [z0]
  have e : ∫ h in orth _, ∏ σ, h σ ^ w * Real.exp (-(‖z σ‖ ^ 2 * h σ)) = (w.factorial : ℝ) ^ n / (‖∏ σ, z σ‖ ^ 2) ^ (w + 1) := by
    rw [orth_eq, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod fun σ (t : ℝ) => t ^ w * Real.exp (-(‖z σ‖ ^ 2 * t)),
      norm_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Fin.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun σ k => ?_
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi w.cast_add_one_pos (pow_pos (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 z0 σ k)) 2)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at this
    simp only [Real.rpow_natCast] at this
    rw [this, one_div, inv_pow, inv_mul_eq_div]
  have pos (h) (k : h ∈ orth (Fin n)) : 0 ≤ ∏ σ, h σ ^ w * Real.exp (-(‖z σ‖ ^ 2 * h σ)) :=
    Finset.prod_nonneg fun σ _ => by have := k σ; positivity
  generalize ∏ σ, z σ = N at *
  refine ⟨(Integrable.of_integral_ne_zero (e.trans_ne (by positivity))).ofReal.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_complex_ofReal, e]
    have := (map_ne_zero (starRingEnd ℂ)).2 z0
    push_cast; rw [← Complex.mul_conj', mul_pow, Complex.star_def]; field_simp
  · simp only [norm_mul, integral_const_mul, integral_complex_ofReal, Complex.norm_real]
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurable_orth pos), setIntegral_congr_fun measurable_orth fun h k => Real.norm_of_nonneg (pos h k)]

variable (hu : LinearIndependent ℝ (vecCons 1 u))
include hu

theorem unit_injective : Injective (unit u) := fun a b e => funext fun j => Int.cast_injective <|
  (linearIndependent_finCons.1 hu).1.eq_coords_of_eq (f := fun j => (a j : ℝ)) (g := fun j => (b j : ℝ))
    (funext fun σ => by simpa [unit] using congrFun e σ) j

theorem exists_reduce : ∃ C > 0, ∀ y ∈ orth _, ∃ m, ∀ σ τ, unit u m σ * y σ ≤ C ^ 2 * (unit u m τ * y τ) := by
  refine ⟨Real.exp (∑ j, ‖u j‖), Real.exp_pos _, fun y hy => ?_⟩
  obtain ⟨b, hb⟩ := vecMul_surjective_iff_isUnit.2 ((linearIndependent_rows_iff_isUnit (A := .of (vecCons 1 u))).1 hu) fun σ => (y σ).log
  have e (σ) : unit u (fun j => -⌊b j.succ⌋) σ * y σ = Real.exp (b 0 + ∑ j, Int.fract (b j.succ) * u j σ) := by
    rw [← Real.exp_log (hy σ), ← congrFun hb σ, unit, ← Real.exp_add]
    simp only [Int.fract, sub_mul]; simp [vecMul, dotProduct, Fin.sum_univ_succ]; ring
  have le (σ) : |∑ j, Int.fract (b j.succ) * u j σ| ≤ ∑ j, ‖u j‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (norm_le_pi_norm (u j) σ))
  refine ⟨fun j => -⌊b j.succ⌋, fun σ τ => ?_⟩
  simp only [e, sq, ← Real.exp_add, Real.exp_le_exp]; linarith [abs_le.1 (le σ), abs_le.1 (le τ)]

theorem Unfolds.hecke (H : Unfolds u s) (one : ∀ m, ∏ σ, unit u m σ = 1) {A : Type} [Countable A] {c : A → Fin (n + 1) → ℂ} (inj : Injective c)
    {act : (Fin n → ℤ) → A → A} {R} (eq : Equivalence R) (hR : ∀ x y, R x y ↔ ∃ m, act m x = y)
    (nrm : ∀ m x σ, ‖c (act m x) σ‖ ^ 2 = unit u m σ * ‖c x σ‖ ^ 2) {w : ℕ} (hw : 2 ≤ w)
    (pow : ∀ m x, (∏ σ, c (act m x) σ) ^ (w + 1) = (∏ σ, c x σ) ^ (w + 1)) {φ : A → ℂ} (inv : ∀ m x, φ (act m x) = φ x)
    {D : ℝ} (bd : ∀ x, ‖φ x‖ ≤ D) (L : Submodule ℤ (Fin (n + 1) → ℂ)) [DiscreteTopology L] (sup : ∀ x, φ x ≠ 0 → c x ∈ L) :
    (Summable fun q : Quot R => φ q.out / (∏ σ, c q.out σ) ^ (w + 1)) ∧ kuhnInt u (fun h => ∑' x, φ x * term w (c x) h) =
      (s : ℤ) * ((w.factorial : ℂ) ^ (n + 1) * ∑' q : Quot R, φ q.out / (∏ σ, c q.out σ) ^ (w + 1)) := by
  have mk (m) (q : Quot R) : Quot.mk R (act m q.out) = q := (Quot.sound ((hR _ _).2 ⟨m, rfl⟩)).symm.trans q.out_eq
  let a (q : Quot R) := φ q.out / (∏ σ, c q.out σ) ^ (w + 1)
  have S : Summable a := by
    obtain ⟨C, C0, red⟩ := exists_reduce hu
    have (q : support a) : ∃ x, Quot.mk R x = q ∧ c x ∈ L ∧ ‖a q‖ ≤ D * C ^ ((n + 1) * (w + 1)) * ‖c x‖⁻¹ ^ ((n + 1) * (w + 1)) := by
      obtain ⟨q1, q2⟩ := div_ne_zero_iff.1 q.2
      have pos {x} (k : (∏ σ, c x σ) ^ (w + 1) ≠ 0) (σ) : 0 < ‖c x σ‖ :=
        norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (ne_zero_pow w.succ_ne_zero k) σ (Finset.mem_univ _))
      obtain ⟨m, hm⟩ := red _ fun σ => pow_pos (pos q2 σ) 2
      refine ⟨_, mk m q, sup _ (by rwa [inv]), ?_⟩
      simp only [← nrm, ← mul_pow] at hm
      have z0 := (pos ((pow m _).trans_ne q2) 0).trans_le (norm_le_pi_norm _ 0)
      rw [norm_div, ← pow m, norm_pow, norm_prod]
      generalize c (act m q.1.out) = z at hm z0
      have le (τ) : ‖z‖ / C ≤ ‖z τ‖ := (div_le_iff₀' C0).2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ =>
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hm σ τ))
      calc _ ≤ D / (∏ _τ : Fin (n + 1), ‖z‖ / C) ^ (w + 1) :=
            div_le_div₀ ((norm_nonneg _).trans (bd q.1.out)) (bd _) (by positivity) (by gcongr; exact le _)
        _ = _ := by rw [Fin.prod_const, ← pow_mul, div_pow, inv_pow]; field_simp
    choose x x1 x2 x3 using this
    have rk : Module.finrank ℤ L ≤ (n + 1) * 2 := by
      have := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set (Fin (n + 1) → ℂ))) (by rwa [Submodule.span_eq])
      rw [Set.finrank, Set.finrank, Submodule.span_eq] at this
      exact this ▸ (Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])
    have j : Injective fun q => (⟨c (x q), x2 q⟩ : L) := fun q q' e => Subtype.ext (by rw [← x1, ← x1, inj (congrArg Subtype.val e)])
    have S := ((ZLattice.summable_norm_pow_inv L ((n + 1) * (w + 1)) (by nlinarith)).comp_injective j).mul_left (D * C ^ ((n + 1) * (w + 1)))
    have S : Summable fun q : support a => a q := S.of_norm_bounded x3
    exact ((hasSum_subtype_iff_of_support_subset (f := a) subset_rfl).1 S.hasSum).summable
  have val (q : Quot R) : φ q.out * ∫ h in orth _, term w (c q.out) h = (w.factorial : ℂ) ^ (n + 1) * a q := by
    rw [(integral_term _ _).2.1, mul_div_left_comm]
  have := H (fun (q : Quot R) h => φ q.out * term w (c q.out) h) (fun q => (integral_term _ _).1.const_mul _)
    ((S.mul_left ((w.factorial : ℂ) ^ (n + 1))).norm.congr fun q => by simp only [← val, norm_mul, integral_const_mul, (integral_term _ _).2.2])
  have tr (m x h) : φ x * term w (c x) (unit u m * h) = φ (act m x) * term w (c (act m x)) h := by
    simp only [inv, term, ← star_pow, pow, nrm, Finset.prod_mul_distrib, Finset.prod_pow, Pi.mul_apply, one, one_mul, mul_assoc,
      mul_left_comm (unit u m _)]
  simp only [integral_const_mul, val, tsum_mul_left, tr] at this
  refine ⟨S, Eq.trans (congrArg _ (funext fun h => ?_)) this⟩
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => act x.1.2 x.1.1.out) ?_ (fun x hx => ?_) fun _ => rfl
  · rintro ⟨⟨q, m⟩, k⟩ ⟨⟨q', m'⟩, _⟩ (e : act m q.out = act m' q'.out)
    obtain rfl : q = q' := by rw [← mk m q, e, mk]
    refine Subtype.ext (Prod.ext rfl (unit_injective hu (funext fun σ => mul_right_cancel₀ (b := ‖c q.out σ‖ ^ 2) (fun z => k ?_) ?_)))
    · simp only [← tr]; rw [term, Finset.prod_eq_zero (Finset.mem_univ σ) (by simpa using z)]; simp
    · simp only [← nrm, e]
  · obtain ⟨m, e⟩ := (hR _ _).1 (eq.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.mk R x).out_eq))
    exact ⟨⟨(Quot.mk R x, m), by simpa only [mem_support, e] using hx⟩, e⟩

end ArtinSoluble.C.Zeta.Cones
