import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.SmallConstantTerm
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {NB : ℕ}

abbrev IntegratedMeanBoundAt (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (NB : ℕ) (K : ℝ) : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ), Integrable G m →
    (∀ p, Measurable fun u => a u p) → (∀ u, ArtinGalois.A6.Tame W c i NB (a u)) →
    (∀ μ, W.X i ^ (c.A - 1) < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) →
    ‖W.E i (ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ m G a)‖ ≤ K * ∫ u, ‖G u‖ ∂m

theorem pow_bd {W₀ R Z : ℝ} (hW : 1 ≤ W₀) (hR : 1 ≤ R) (hZ : 0 ≤ Z) {m M q : ℕ} (hm : m ≤ M) :
    R * (R * (W₀ * R ^ q * Z) ^ (2 * m)) ≤ W₀ ^ (2 * M) * R ^ (2 + 2 * M * q) * Z ^ (2 * m) := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have hW0 : 0 ≤ W₀ := zero_le_one.trans hW
  calc _ = W₀ ^ (2 * m) * R ^ (2 + q * (2 * m)) * Z ^ (2 * m) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hW (by omega))
          (pow_le_pow_right₀ hR ?_) (by positivity) (by positivity)) (by positivity)
        rw [mul_comm q]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right q (by omega)) 2

theorem moment_sub_const_le (hmass : ∀ τ, 0 ≤ W.mass i τ) (F : W.Pt i → ℂ) (s : ℂ) (m : ℕ) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ‖F z - s‖ ^ (2 * m)) ≤ (2 : ℝ) ^ (2 * m) *
      (ArtinGalois.A9.MassWeightedMean W i (fun z => ‖F z‖ ^ (2 * m)) + ‖s‖ ^ (2 * m) * ArtinGalois.A9.MassWeightedMean W i (fun _ => 1)) := by
  simp only [ArtinGalois.A9.MassWeightedMean, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h0 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ (2 * m) ≤ 2 ^ (2 * m) * (x ^ (2 * m) + y ^ (2 * m)) := by
    intro x y hx hy
    calc (x + y) ^ (2 * m) ≤ (2 * max x y) ^ (2 * m) :=
          pow_le_pow_left₀ (by linarith) (by linarith [le_max_left x y, le_max_right x y]) _
      _ = 2 ^ (2 * m) * max x y ^ (2 * m) := mul_pow _ _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_choice x y with e | e <;> rw [e] <;> simp only [le_add_iff_nonneg_right,
            le_add_iff_nonneg_left] <;> positivity
  calc W.mass i τ * ‖F (W.ev i τ) - s‖ ^ (2 * m)
      ≤ W.mass i τ * ((‖F (W.ev i τ)‖ + ‖s‖) ^ (2 * m)) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (hmass τ)
        exact norm_sub_le _ _
    _ ≤ W.mass i τ * (2 ^ (2 * m) * (‖F (W.ev i τ)‖ ^ (2 * m) + ‖s‖ ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left (h0 _ _ (norm_nonneg _) (norm_nonneg _)) (hmass τ)
    _ = _ := by ring

variable {R : ℝ} (E : Env W c i e₂ NB R) (h72 : IntegratedMeanBoundAt W c i e₂ NB R)
include E h72

theorem act_moment {η : ℝ → ℂ} {C lo hi W₀ : ℝ} (hη : TwiceDiffBoundedCut C lo hi η) (hhi : 0 ≤ hi)
    {m M q : ℕ} (hm : m ≤ M) (hM : 2 * M ≤ NB) (hNB : 1 ≤ NB)
    (hX : Real.exp hi ^ M * Real.exp hi ^ M ≤ W.X i ^ (c.A - 1))
    (hY : Real.exp hi ≤ W.X i ^ c.A) {u : ℂ} {s : ℝ} (hu : u.re = s) (hW : 1 ≤ W₀)
    (hb : R * (R * (C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)))) ≤ W₀ * R ^ q) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.act W i η (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) u z‖ ^ (2 * m)) ≤
        W₀ ^ (2 * M) * R ^ (2 + 2 * M * q) ∧
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.act W i η (ArtinGalois.A9.V0i W c i e₂) u z‖ ^ (2 * m)) ≤
        W₀ ^ (2 * M) * R ^ (2 + 2 * M * q) := by
  obtain ⟨h1, h2⟩ := rep_act E hη hhi hNB hY hu
  set Bd := C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)) with hBd
  have hR : 1 ≤ R := E.one_le
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hBd0 : 0 ≤ Bd := h1.nonneg
  have h1' := rep_mono h1 le_rfl le_rfl (le_mul_of_one_le_left hBd0 hR)
  have hL : 1 ≤ Real.exp hi := Real.one_le_exp hhi
  have hXm : Real.exp hi ^ m * Real.exp hi ^ m ≤ W.X i ^ (c.A - 1) :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hL hm) (pow_le_pow_right₀ hL hm) (by positivity) (by positivity)) hX
  have key : ∀ F : W.Pt i → ℂ, Rep W c i e₂ 1 (W.X i ^ c.A) (Real.exp hi) (R * Bd) F →
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖F z‖ ^ (2 * m)) ≤ W₀ ^ (2 * M) * R ^ (2 + 2 * M * q) := by
    intro F hF
    refine (rep_moment E hR0 h72 hF hL m (by omega) hXm).trans ?_
    refine le_trans ?_ ((pow_bd hW hR zero_le_one hm).trans_eq (by rw [one_pow, mul_one]))
    rw [mul_one]
    gcongr
  exact ⟨key _ h1', key _ h2⟩

theorem Qc_moment {h : ℕ} (hN : 2 + h * 2 ≤ NB)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i NB a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a)))) (hj : 0 ≤ (j : ℝ))
    (e₄ : ℝ) {Ee Kk : ℝ} (hT : 0 < W.T i) (hTe : (W.T i ^ e₄) ^ W.ι i ≤ Ee)
    (hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk)
    {ζ : ℝ → ℂ} {C lo hi W₀ Z : ℝ} (hζ : TwiceDiffBoundedCut C lo hi ζ) (hhi : 0 ≤ hi)
    {m M q : ℕ} (hm : m ≤ M) (hM : (2 + h * 2) * (2 * M) ≤ NB)
    (hX : Real.exp (hi + 2 * h * (j + 2 * h)) ^ M * Real.exp (hi + 2 * h * (j + 2 * h)) ^ M ≤ W.X i ^ (c.A - 1))
    (hY : Real.exp (hi + 2 * h * (j + 2 * h)) ≤ W.X i ^ c.A)
    {u : ℂ} {s : ℝ} (hu : u.re = s) (hW : 1 ≤ W₀) (hZ : 0 ≤ Z) (hmass : ∀ τ, 0 ≤ W.mass i τ)
    (hs : ‖ζ 0‖ * ZPartSizeBound W i R h j ≤ W₀ * R ^ q * Z)
    (hb : R * (C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)) * ZPartSizeBound W i R h j *
      (Ee * Kk)) ≤ W₀ * R ^ q * Z) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.A9.CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z‖ ^ (2 * m)) ≤
      2 * (2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * q) * Z ^ (2 * m) := by
  have hR : 1 ≤ R := E.one_le
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hrep := rep_Q E hN hS vdm ψ η j hη hd hj e₄ hT hTe hk hζ hhi hY hu
  set Lg := hi + 2 * h * (j + 2 * h) with hLg
  have hL : 1 ≤ Real.exp Lg := Real.one_le_exp (by positivity)
  have hXm : Real.exp Lg ^ m * Real.exp Lg ^ m ≤ W.X i ^ (c.A - 1) :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hL hm) (pow_le_pow_right₀ hL hm) (by positivity) (by positivity)) hX
  have h1 : ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ volume (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u)
      (fun t => ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) z‖ ^ (2 * m)) ≤ R * (R * (W₀ * R ^ q * Z) ^ (2 * m)) := by
    refine (rep_moment E hR0 h72 hrep hL m ?_ hXm).trans ?_
    · exact le_trans (by nlinarith) hM
    · have := hrep.nonneg
      gcongr
  have hone : ArtinGalois.A9.MassWeightedMean W i (fun _ => 1) ≤ R := by
    have := rep_mean E hR0 h72 (rep_one E (W.X i ^ c.A)) (Nat.zero_le _)
      (le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hL)) hXm)
    refine le_trans ?_ (this.trans_eq (mul_one R))
    rw [show W.E i (fun _ => 1) = ((ArtinGalois.A9.MassWeightedMean W i fun _ => 1 : ℝ) : ℂ) by simp [TowerWithFamilies.E, ArtinGalois.A9.MassWeightedMean],
      Complex.norm_real]
    exact le_abs_self _
  have hsb : ‖ζ 0 * ss W.S vdm h ψ η j‖ ≤ W₀ * R ^ q * Z := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_ss_le_Zs E (by omega) hS vdm ψ η j hη hd) (norm_nonneg _)).trans hs
  have hQ0 : 0 ≤ W₀ * R ^ q * Z := (norm_nonneg _).trans hsb
  refine (moment_sub_const_le hmass _ _ m).trans ?_
  calc (2 : ℝ) ^ (2 * m) * (ArtinGalois.A9.MassWeightedMean W i (fun z => ‖ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ volume
        (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u) (fun t => ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) z‖ ^ (2 * m)) +
        ‖ζ 0 * ss W.S vdm h ψ η j‖ ^ (2 * m) * ArtinGalois.A9.MassWeightedMean W i (fun _ => 1))
      ≤ (2 : ℝ) ^ (2 * m) * (R * (R * (W₀ * R ^ q * Z) ^ (2 * m)) + (W₀ * R ^ q * Z) ^ (2 * m) * R) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h1 ?_) (by positivity)
        refine (mul_le_mul_of_nonneg_left hone (by positivity)).trans ?_
        gcongr
    _ ≤ (2 : ℝ) ^ (2 * m) * (2 * (R * (R * (W₀ * R ^ q * Z) ^ (2 * m)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hR0 (sub_nonneg.2 hR)) (pow_nonneg hQ0 (2 * m))]
    _ = 2 * (R * (R * ((2 * W₀) * R ^ q * Z) ^ (2 * m))) := by ring
    _ ≤ 2 * ((2 * W₀) ^ (2 * M) * R ^ (2 + 2 * M * q) * Z ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left (pow_bd (by linarith) hR hZ hm) zero_le_two
    _ = _ := by ring

end ArtinGaloisProofs.CutoffMomentBound
