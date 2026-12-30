import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

section an
variable {J : Type} [Fintype J] [DecidableEq J]

theorem dom_smul {H : J → J → ℂ} (hH : H ∈ Dom J) {r : ℝ} (hr : 0 < r) : r • H ∈ Dom J := by
  have : Matrix.of (r • H) + (Matrix.of (r • H))ᴴ = r • (Matrix.of H + (Matrix.of H)ᴴ) := by
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, mul_add]
  show (Matrix.of (r • H) + (Matrix.of (r • H))ᴴ).PosDef
  rw [this]
  exact hH.smul hr

theorem theta_rows (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (c : J → ℂ) :
    theta α H (fun i => c i • A i) = (∏ i, c i) * theta α H A := by
  unfold theta
  rw [← tsum_mul_left]
  congr 1
  funext l
  have : (Matrix.of fun i => Matrix.of (c i • A i) *ᵥ star l) =
      Matrix.of fun i j => c i * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l) i j := by
    ext i j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, Matrix.det_mul_column]
  ring

theorem det_bound (A : J → J → J → ℂ) (l : J → ℂ) :
    ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det‖ ≤
      (Fintype.card J).factorial * ((Fintype.card J : ℝ) * ‖A‖ * (1 + ‖l‖)) ^ Fintype.card J := by
  have hx : ∀ i j, ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l) i j‖ ≤
      (Fintype.card J : ℝ) * ‖A‖ * (1 + ‖l‖) := by
    intro i j
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k, ‖A i j k * star l k‖ ≤ ‖A‖ * (1 + ‖l‖) := by
      intro k
      rw [norm_mul, Pi.star_apply, norm_star]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
      · exact (norm_le_pi_norm (A i j) k).trans ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
      · linarith [norm_le_pi_norm l k]
    calc ∑ k, ‖A i j k * star l k‖ ≤ ∑ _k : J, ‖A‖ * (1 + ‖l‖) := Finset.sum_le_sum fun k _ => hk k
      _ = (Fintype.card J : ℝ) * ‖A‖ * (1 + ‖l‖) := by simp [Finset.card_univ]; ring
  have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) hx
  rw [nsmul_eq_mul] at this
  exact this


theorem theta_summable (h1 : T1a) [Nonempty J] (α : Frac J) (hα : Good α) (H : J → J → ℂ) (hH : H ∈ Dom J)
    (A : J → J → J → ℂ) : Summable (fun l : J → ℂ => α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l) *
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det) := by
  obtain ⟨b, hb, hbd⟩ := ((h1 J α hα).2 {H} (by simpa using hH) isCompact_singleton).1
  refine Summable.of_norm_bounded (hb.mul_left ((Fintype.card J).factorial * ((Fintype.card J : ℝ) * ‖A‖) ^
    Fintype.card J)) fun l => ?_
  have h2 := hbd H rfl l
  have h3 := det_bound A l
  rw [norm_mul]
  calc ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ *
        ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det‖
      ≤ ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ *
        ((Fintype.card J).factorial * ((Fintype.card J : ℝ) * ‖A‖ * (1 + ‖l‖)) ^ Fintype.card J) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = (Fintype.card J).factorial * ((Fintype.card J : ℝ) * ‖A‖) ^ Fintype.card J *
        (‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ * (1 + ‖l‖) ^ Fintype.card J) := by
        rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem theta_sum (h1 : T1a) [Nonempty J] {ι : Type} (s : Finset ι) (z : ι → ℂ) (αs : ι → Frac J)
    (hα : ∀ k, Good (αs k)) (H : J → J → ℂ) (hH : H ∈ Dom J) (A : J → J → J → ℂ) :
    theta (fun l u => ∑ k ∈ s, z k * αs k l u) H A = ∑ k ∈ s, z k * theta (αs k) H A := by
  unfold theta
  have e : ∀ l : J → ℂ, (∑ k ∈ s, z k * αs k l (Matrix.of H *ᵥ star l)) * cexp (-herm (Matrix.of H) l l) *
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det = ∑ k ∈ s, z k * (αs k l (Matrix.of H *ᵥ star l) *
        cexp (-herm (Matrix.of H) l l) * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det) := by
    intro l; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Summable.tsum_finsetSum fun k _ => (theta_summable h1 (αs k) (hα k) H hH A).mul_left (z k)]
  exact Finset.sum_congr rfl fun k _ => tsum_mul_left


theorem update_scale (j₀ : J) (A : J → J → J → ℂ) (H : J → J → ℂ) (r : ℝ) :
    Function.update (r • A) j₀ H = fun i => (if i = j₀ then (1 : ℂ) else (r : ℂ)) • Function.update A j₀ H i := by
  funext i
  by_cases hi : i = j₀
  · subst hi; simp
  · simp only [Function.update_of_ne hi, if_neg hi, Pi.smul_apply]
    funext a b; simp [Complex.real_smul]

theorem prod_norm_le (j₀ : J) (r : ℝ) (hr : 0 ≤ r) :
    ‖∏ i, (if i = j₀ then (1 : ℂ) else (r : ℂ))‖ ≤ max 1 r ^ Fintype.card J := by
  rw [norm_prod]
  calc ∏ i, ‖(if i = j₀ then (1 : ℂ) else (r : ℂ))‖ ≤ ∏ _i : J, max 1 r :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
          split_ifs <;> simp [abs_of_nonneg hr]
    _ = max 1 r ^ Fintype.card J := by simp [Finset.card_univ]

set_option maxHeartbeats 800000 in
theorem ray_integrable (h1 : T1a) (h2 : ThetaDecayAtZero) [Nonempty J] (j₀ : J) (α : Frac J) (hα : Good α)
    (H : J → J → ℂ) (hH : H ∈ Dom J) (A : J → J → J → ℂ) :
    IntegrableOn (fun r : ℝ => theta α (r • H) (Function.update (r • A) j₀ H)) (Set.Ioi 0) := by
  set B := Function.update A j₀ H with hBdef
  set s : ℝ := 1 + ‖B‖ with hs
  have hs0 : 0 < s := by positivity
  set B' : J → J → J → ℂ := fun i => ((s⁻¹ : ℝ) : ℂ) • B i with hB'
  have hB'1 : ‖B'‖ ≤ 1 := by
    have : B' = (s⁻¹ : ℝ) • B := by
      funext i a b; simp [hB', Complex.real_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
    rw [inv_mul_le_iff₀ hs0]; linarith
  have hrep : ∀ r : ℝ, theta α (r • H) (Function.update (r • A) j₀ H) =
      (∏ i, (if i = j₀ then (1 : ℂ) else (r : ℂ))) * ((s : ℂ) ^ Fintype.card J * theta α (r • H) B') := by
    intro r
    have hB : Function.update A j₀ H = fun i => (s : ℂ) • B' i := by
      funext i; simp only [hB', smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_smul]
    rw [update_scale, theta_rows, hB, theta_rows]
    simp
  obtain ⟨c1, hc1⟩ := ((h1 J α hα).2 {H} (by simpa using hH) isCompact_singleton).2 (Fintype.card J + 2)
  obtain ⟨c2, hc2⟩ := h2 J α hα {H} (by simpa using hH) isCompact_singleton 0
  have hcont : ContinuousOn (fun r : ℝ => theta α (r • H) (Function.update (r • A) j₀ H)) (Set.Ioi 0) := by
    have hd := (h1 J α hα).1.continuousOn
    have he : (fun r : ℝ => Function.update (r • A) j₀ H) =
        fun (r : ℝ) (i : J) => (if i = j₀ then (1 : ℂ) else (r : ℂ)) • B i := funext fun r => update_scale j₀ A H r
    have hg2 : Continuous (fun r : ℝ => Function.update (r • A) j₀ H) := by
      rw [he]
      refine continuous_pi fun i => ?_
      split_ifs
      · exact continuous_const
      · exact Complex.continuous_ofReal.smul continuous_const
    have hg : Continuous (fun r : ℝ => ((r • H, Function.update (r • A) j₀ H) : (J → J → ℂ) × (J → J → J → ℂ))) :=
      (continuous_id.smul continuous_const).prodMk hg2
    have hmaps : Set.MapsTo (fun r : ℝ => ((r • H, Function.update (r • A) j₀ H) : (J → J → ℂ) × (J → J → J → ℂ)))
        (Set.Ioi 0) (Dom J ×ˢ Set.univ) := fun r hr => ⟨dom_smul hH hr, Set.mem_univ _⟩
    have hc := ContinuousOn.comp hd hg.continuousOn hmaps
    exact hc.congr fun r _ => by simp only [Function.comp_apply]
  have hmeas := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun _ : ℝ => s ^ Fintype.card J * c2) (Set.Ioc 0 1) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    refine hint.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [hrep, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hp := prod_norm_le j₀ r hr.1.le
    rw [max_eq_left hr.2, one_pow] at hp
    have ht := hc2 H rfl B' hB'1 r hr.1 hr.2
    rw [pow_zero, mul_one] at ht
    calc ‖∏ i, (if i = j₀ then (1 : ℂ) else (r : ℂ))‖ * (s ^ Fintype.card J * ‖theta α (r • H) B'‖)
        ≤ 1 * (s ^ Fintype.card J * c2) := by
          gcongr
      _ = s ^ Fintype.card J * c2 := one_mul _
  · have hint : IntegrableOn (fun r : ℝ => (s ^ Fintype.card J * c1) * r ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hint.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr1 : (1 : ℝ) ≤ r := le_of_lt hr
    have hr0 : 0 < r := by linarith
    rw [hrep, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hp := prod_norm_le j₀ r hr0.le
    rw [max_eq_right hr1] at hp
    have ht := hc1 H rfl B' hB'1 r hr1
    calc ‖∏ i, (if i = j₀ then (1 : ℂ) else (r : ℂ))‖ * (s ^ Fintype.card J * ‖theta α (r • H) B'‖)
        ≤ r ^ Fintype.card J * (s ^ Fintype.card J * (c1 / r ^ (Fintype.card J + 2))) :=
          mul_le_mul hp (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)
      _ = (s ^ Fintype.card J * c1) * r ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hr0.le, pow_add]
          field_simp
          norm_cast


theorem ray_sum (h1 : T1a) (h2 : ThetaDecayAtZero) [Nonempty J] (j₀ : J) {ι : Type} (s : Finset ι) (z : ι → ℂ)
    (αs : ι → Frac J) (hα : ∀ k, Good (αs k)) (H : J → J → ℂ) (hH : H ∈ Dom J) (A : J → J → J → ℂ) :
    ray j₀ (fun l u => ∑ k ∈ s, z k * αs k l u) H A = ∑ k ∈ s, z k * ray j₀ (αs k) H A := by
  unfold ray
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r : ℝ => ∑ k ∈ s, z k *
    theta (αs k) (r • H) (Function.update (r • A) j₀ H)) fun r hr => theta_sum h1 s z αs hα _ (dom_smul hH hr) _,
    integral_finset_sum s fun k _ => (ray_integrable h1 h2 j₀ (αs k) (hα k) H hH A).const_mul (z k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end an
end ArtinGaloisProofs.z6cyc2
