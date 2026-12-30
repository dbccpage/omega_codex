import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.MonomialIntegral
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem tame_one {i : W.Fam} {n : ℕ} (hn : 1 ≤ n) {d : B.P → ℂ} (hd : T1 W c i d) : ArtinGalois.A6.Tame W c i n d :=
  ⟨1, fun _ => 1, fun _ => d, fun _ => 0, fun _ => Set.univ, hn,
    fun _ => ⟨Or.inl rfl, by simp, Set.ordConnected_univ, hd⟩, by funext p; simp [sh]⟩

theorem det_le_sup {h : ℕ} (M : Matrix (Fin h) (Fin h) ℂ) {b : ℝ} (hM : ∀ a a', ‖M a a'‖ ≤ b) :
    ‖M.det‖ ≤ (h.factorial : ℝ) * b ^ h := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin h), ‖Equiv.Perm.sign σ • ∏ a, M (σ a) a‖ ≤ ∑ _σ : Equiv.Perm (Fin h), b ^ h := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have : ‖Equiv.Perm.sign σ • ∏ a, M (σ a) a‖ = ‖∏ a, M (σ a) a‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
        rw [this, norm_prod]
        calc ∏ a, ‖M (σ a) a‖ ≤ ∏ _a : Fin h, b :=
              Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hM _ _
          _ = b ^ h := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem norm_le_const_mul_exp_linear (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hTr : ArtinGalois.MeanValueSeriesProperties.Triv) (hW : W.Ax c) (K₁ : ℝ) (h : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (i : W.Fam), (∀ a, ArtinGalois.A6.Tame W c i 1 a → ∀ p, ‖a p‖ ≤ K₁) →
      ∀ (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ), 0 ≤ (j : ℝ) →
        (∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) → (∀ a, T1 W c i (off W.S (dt B (ψ a)))) →
        ‖ss W.S vdm h ψ η j‖ ≤ K * Real.exp (2 * h * (j + 2 * h)) := by
  obtain ⟨hbar, hfin, -⟩ := hM B.toPlaces hW.pl
  obtain ⟨K, hK⟩ := hTr B.toPlaces hW.pl (|K₁| * |K₁| + 1) 0 1 le_rfl one_pos
  refine ⟨(h.factorial : ℝ) * |K| ^ h, by positivity, fun i hb vdm ψ η j hj hη hd => ?_⟩
  set b : ℝ := |K| * Real.exp (2 * (j + 2 * h)) with hbd
  have key : ∀ a (x : ℝ), 0 ≤ x → x ≤ j + h → ‖SmoothedCoefficientSum (off W.S B.φ) (off W.S (dt B (ψ a))) (η a) x‖ ≤ b := by
    intro a x hx hxj
    set q : B.P → ℂ := fun p => off W.S B.φ p * conj (off W.S (dt B (ψ a)) p) with hq
    set Y := Real.exp (x + h) with hY
    have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
    have hvan : ∀ μ : B.P →₀ ℕ, Y < len μ → η a (Real.log (len μ) - x) = 0 := fun μ hμ => by
      have : x + h < Real.log (len μ) := by
        rw [← Real.log_exp (x + h)]; exact Real.log_lt_log (Real.exp_pos _) hμ
      refine image_eq_zero_of_notMem_tsupport fun hh => ?_
      have := ((hη a).supp hh).2
      linarith
    have hs : Function.support (fun μ : B.P →₀ ℕ => mono q μ / (fact μ : ℂ) * η a (Real.log (len μ) - x)) ⊆
        ((hfin Y).2.toFinset : Set (B.P →₀ ℕ)) := by
      intro μ hμ
      simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      by_contra h'
      exact hμ (by simp [hvan μ (not_le.1 h')])
    unfold SmoothedCoefficientSum
    rw [← hq, finsum_eq_sum_of_support_subset _ hs]
    refine (norm_sum_le _ _).trans ?_
    have hq1 : ∀ p, ‖q p‖ ≤ (|K₁| * |K₁| + 1) * (nm p : ℝ) ^ (0 : ℝ) := fun p => by
      rw [Real.rpow_zero, mul_one, hq, norm_mul, Complex.norm_conj]
      have h1 := hb _ (tame_one le_rfl (Or.inl rfl : T1 W c i W.φ)) p
      have h2 := hb _ (tame_one le_rfl (hd a)) p
      have := mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
      simp only [TowerWithFamilies.φ] at this
      linarith
    calc ∑ μ ∈ (hfin Y).2.toFinset, ‖mono q μ / (fact μ : ℂ) * η a (Real.log (len μ) - x)‖
        ≤ ∑ μ ∈ (hfin Y).2.toFinset, ‖mono q μ‖ / fact μ := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) ((hη a).bd _).1
      _ ≤ K * Y ^ (1 + 0 + 1 : ℝ) := (hK (fun _ => 0) q Y _ hY1
          (fun p => ⟨by rw [norm_zero]; positivity, hq1 p⟩) fun μ hμ => by simpa using hμ).2
      _ ≤ b := by
          rw [hbd]
          refine mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg _)
          rw [hY, ← Real.exp_mul]
          exact Real.exp_le_exp.2 (by linarith)
  have hb0 : 0 ≤ b := by positivity
  have e : b ^ h = |K| ^ h * Real.exp (2 * h * (j + 2 * h)) := by
    rw [hbd, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hf : (1 : ℝ) ≤ h.factorial := by exact_mod_cast h.factorial_pos
  unfold ss
  cases vdm
  · simp only [Bool.false_eq_true, if_false, norm_prod]
    calc ∏ a, ‖SmoothedCoefficientSum (off W.S B.φ) (off W.S (dt B (ψ a))) (η a) j‖ ≤ ∏ _a : Fin h, b :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => key a _ hj (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
      _ = b ^ h := by simp
      _ ≤ _ := by rw [e, mul_assoc (h.factorial : ℝ)]; exact le_mul_of_one_le_left (by positivity) hf
  · simp only [if_true]
    refine (det_le_sup _ (b := b) fun a a' => ?_).trans (le_of_eq (by rw [e]; ring))
    simp only [Matrix.of_apply]
    have : ((a' : ℕ) : ℝ) ≤ h := by exact_mod_cast a'.2.le
    exact key a _ (by positivity) (by push_cast; linarith)

theorem memberSeries_bound_of_large (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (hW : W.Ax c) {e₂ Kβ b : ℝ}
    (hb : 0 ≤ b) (he₂b : e₂ ≤ b) (hN : 2 * (b + 2) ≤ W.N) (i : W.Fam) (hι : W.ι i ≤ 2 * c.y) (hι0 : 0 < W.ι i)
    (hK : Kβ ≤ W.T i) (hβ : ∀ p z, ‖ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ Kβ * W.T i ^ b) :
    Lin W c i e₂ (W.N + 2) := by
  have hT : 2 ≤ W.T i := hW.T1 i
  have hX : W.T i ^ (b + 2) ≤ W.X i ^ (1 / 2 : ℝ) := by
    rw [TowerWithFamilies.X, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : 3 * W.T i ^ e₂ ≤ W.T i ^ (b + 2) := by
    rw [Real.rpow_add (by linarith), mul_comm (W.T i ^ b)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith) he₂b) (by positivity) (by positivity)
    rw [Real.rpow_two]; nlinarith
  have hPi := (hP B c W hW.pl hW.a3).2 i
  have hx := hPi.2.2.1
  refine ⟨fun p z => ?_, fun p hp => ?_⟩
  · have hn : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two ((hM B.toPlaces hW.pl).1 p).2.2.2
    have h2 : ‖ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ nm p := by
      by_cases hq : W.X i ^ (1 / 2 : ℝ) < nm p
      · refine (hβ p z).trans (le_trans ?_ (hX.trans hq.le))
        calc Kβ * W.T i ^ b ≤ W.T i ^ (2 : ℝ) * W.T i ^ b := by
              refine mul_le_mul_of_nonneg_right (hK.trans ?_) (by positivity)
              rw [Real.rpow_two]; nlinarith
          _ = _ := by rw [← Real.rpow_add (by linarith), add_comm]
      · rw [ArtinGalois.LabelledConfigurationBounds.β, if_neg hq, norm_zero]; linarith
    calc ‖W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ (W.N + 1) + nm p :=
          (norm_sub_le _ _).trans (add_le_add (hx p z.2).2 h2)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg W.N : (0 : ℝ) ≤ W.N) (by linarith : (0 : ℝ) ≤ (nm p : ℝ) - 1)]
  · refine Submodule.sub_mem _ ((hPi.2.2.2.1 _ _ (Submodule.subset_span
      ⟨Finsupp.single p 1, fun q hq => ?_, ?_, ?_⟩)).2.2.2.1) ?_
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
      rw [hq]; exact hp
    · simp [len, Finsupp.prod_single_index]
    · funext g; simp [mono, Finsupp.prod_single_index]
    · by_cases hq : W.X i ^ (1 / 2 : ℝ) < nm p
      · exact ArtinGaloisProofs.BiasLengthSymmetrySize.beta_mem hM hP hW hC i e₂ hι hι0 (h3.trans (hX.trans hq.le)) p
      · rw [show ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p = 0 by funext z; simp only [ArtinGalois.LabelledConfigurationBounds.β, if_neg hq]; rfl]
        exact Submodule.zero_mem _

end ArtinGaloisProofs.LowProductMeanSteps
