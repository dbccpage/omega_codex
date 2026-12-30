import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
open Metric Matrix
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation

section
variable {n N : ℕ} {I : Type} [Fintype I] {S : Set (Matrix (Fin N) (Fin N) ℂ)} {r : ℝ}
  {u : (Fin n → ℂ) → Fin N → ℂ} {M : (Fin n → ℂ) → Matrix (Fin N) I ℂ}

theorem diff_all (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ Y ∈ S, DifferentiableOn ℂ (fun z => (u z ᵥ* Y) ᵥ* M z) (ball 0 r))
    (Y : Matrix (Fin N) (Fin N) ℂ) : DifferentiableOn ℂ (fun z => (u z ᵥ* Y) ᵥ* M z) (ball 0 r) := by
  have hY : Y ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
  induction hY using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    refine (hx.add hy).congr fun z _ => ?_
    simp [Matrix.vecMul_add, Matrix.add_vecMul]
  | smul a x _ hx =>
    refine (hx.const_smul a).congr fun z _ => ?_
    simp [Matrix.vecMul_smul, Matrix.smul_vecMul]

theorem diff_prod (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ Y ∈ S, DifferentiableOn ℂ (fun z => (u z ᵥ* Y) ᵥ* M z) (ball 0 r)) (p q : Fin N) (b : I) :
    DifferentiableOn ℂ (fun z => u z p * M z q b) (ball 0 r) := by
  have h1 := diff_all hS h (Matrix.single p q 1)
  have h2 := (differentiableOn_pi.1 h1) b
  refine h2.congr fun z _ => ?_
  have : u z ᵥ* Matrix.single p q (1 : ℂ) = Pi.single q (u z p) := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
    by_cases hj : q = j
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  rw [this]
  simp [Matrix.single_vecMul]

end

theorem ball_ne {n : ℕ} {r : ℝ} {h : (Fin n → ℂ) → ℂ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (ball 0 r)) (h0 : h 0 ≠ 0) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧ ∀ z ∈ ball (0 : Fin n → ℂ) r', h z ≠ 0 := by
  have hc : ContinuousAt h 0 := (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_ne h0)
  exact ⟨min r ρ, lt_min hr hρ, min_le_left _ _, fun z hz => hb z (ball_subset_ball (min_le_right _ _) hz)⟩

theorem _root_.UnitaryShimuraModels.PeriodMap₃.vector_normalisation : Norm := by
  intro n N I _ S r u M hr hS hu hM h
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  obtain ⟨q, b, hqb⟩ : ∃ q b, M 0 q b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM (by ext q b; exact hc q b)
  have hd := diff_prod hS h
  obtain ⟨r', h0, hle, hne⟩ := ball_ne hr (hd p q b) (mul_ne_zero hp hqb)
  have hsub : ball (0 : Fin n → ℂ) r' ⊆ ball 0 r := ball_subset_ball hle
  refine ⟨r', fun z => M z q b, h0, hle, fun z hz => right_ne_zero_of_mul (hne z hz), ?_, ?_⟩
  · refine differentiableOn_pi.2 fun j => ((hd j q b).mono hsub).congr fun z _ => ?_
    simp [mul_comm]
  · intro a c
    refine (((hd p a c).mono hsub).mul (((hd p q b).mono hsub).inv hne)).congr fun z hz => ?_
    have h1 := left_ne_zero_of_mul (hne z hz)
    have h2 := right_ne_zero_of_mul (hne z hz)
    simp only [Pi.mul_apply, Pi.inv_apply]
    field_simp

theorem exists_root {n N : ℕ} {r : ℝ} {D : (Fin n → ℂ) → ℂ} (hN : 0 < N) (hr : 0 < r)
    (hd : DifferentiableOn ℂ D (ball 0 r)) (h0 : D 0 ≠ 0) :
    ∃ (r' : ℝ) (R : (Fin n → ℂ) → ℂ), 0 < r' ∧ r' ≤ r ∧ DifferentiableOn ℂ R (ball 0 r') ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) r', R z ^ N = D z := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (D 0) hN
  have hcont : ContinuousAt (fun z => D z / D 0) 0 :=
    ((hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt).div continuousAt_const h0
  have hm : (fun z => D z / D 0) 0 ∈ Complex.slitPlane := by simp [h0]
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hm))
  have hsub : ball (0 : Fin n → ℂ) (min r ρ) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsl : ∀ z ∈ ball (0 : Fin n → ℂ) (min r ρ), D z / D 0 ∈ Complex.slitPlane :=
    fun z hz => hb z (ball_subset_ball (min_le_right _ _) hz)
  refine ⟨min r ρ, fun z => c * Complex.exp (Complex.log (D z / D 0) / N), lt_min hr hρ,
    min_le_left _ _, ?_, fun z hz => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun z => D z / D 0) (ball 0 (min r ρ)) := by
      simpa only [div_eq_mul_inv] using (hd.mono hsub).mul_const (D 0)⁻¹
    have h2 := ((h1.clog hsl).mul_const ((N : ℂ)⁻¹)).cexp.const_mul c
    simpa only [div_eq_mul_inv] using h2
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hne : D z / D 0 ≠ 0 := Complex.slitPlane_ne_zero (hsl z hz)
    rw [mul_pow, hc, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN', Complex.exp_log hne]
    field_simp

theorem diff_finprod {n : ℕ} {ι : Type} {s : Set (Fin n → ℂ)} (t : Finset ι) {f : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun z => ∏ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem diff_det {n N : ℕ} {s : Set (Fin n → ℂ)} {A : (Fin n → ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a b, DifferentiableOn ℂ (fun z => A z a b) s) : DifferentiableOn ℂ (fun z => (A z).det) s := by
  simp only [Matrix.det_apply']
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (diff_finprod _ fun i _ => h _ _).const_mul _

theorem _root_.UnitaryShimuraModels.PeriodMap₃.matrix_det_normalisation : NormDet := by
  intro n N S r u M hN hr hS hu hM h
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  have hM0 : M 0 ≠ 0 := fun e => hM (by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [e]; exact Matrix.det_zero)
  obtain ⟨q, b, hqb⟩ : ∃ q b, M 0 q b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM0 (by ext q b; exact hc q b)
  have hd := diff_prod hS h
  have hD : DifferentiableOn ℂ (fun z => (u z p • M z).det) (ball 0 r) :=
    diff_det fun a c => (hd p a c).congr fun z _ => by simp
  have hD0 : (u 0 p • M 0).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hp) hM
  obtain ⟨r₁, R, h1, hle1, hR, hRN⟩ := exists_root hN hr hD hD0
  have hsub1 : ball (0 : Fin n → ℂ) r₁ ⊆ ball 0 r := ball_subset_ball hle1
  obtain ⟨r₂, h2, hle2, hne'⟩ := ball_ne h1 ((((hd p q b).mul hD).mono hsub1)) (mul_ne_zero (mul_ne_zero hp hqb) hD0)
  have hsub2 : ball (0 : Fin n → ℂ) r₂ ⊆ ball 0 r₁ := ball_subset_ball hle2
  have hne : ∀ z ∈ ball (0 : Fin n → ℂ) r₂, u z p * M z q b ≠ 0 := fun z hz => left_ne_zero_of_mul (hne' z hz)
  have hDz : ∀ z ∈ ball (0 : Fin n → ℂ) r₂, (u z p • M z).det ≠ 0 := fun z hz => right_ne_zero_of_mul (hne' z hz)
  have hup : ∀ z ∈ ball (0 : Fin n → ℂ) r₂, u z p ≠ 0 := fun z hz => left_ne_zero_of_mul (hne z hz)
  have hRN' : ∀ z ∈ ball (0 : Fin n → ℂ) r₂, R z ^ N = u z p ^ N * (M z).det := fun z hz => by
    rw [hRN z (hsub2 hz), Matrix.det_smul, Fintype.card_fin]
  have hR0 : ∀ z ∈ ball (0 : Fin n → ℂ) r₂, R z ≠ 0 := fun z hz e => hDz z hz (by
    rw [← hRN z (hsub2 hz), e, zero_pow hN.ne'])
  have hsub3 : ball (0 : Fin n → ℂ) r₂ ⊆ ball 0 r := hsub2.trans hsub1
  refine ⟨r₂, fun z => R z / u z p, h2, hle2.trans hle1, fun z hz => ⟨div_ne_zero (hR0 z hz) (hup z hz), ?_⟩, ?_⟩
  · rw [div_pow, hRN' z hz]
    have := pow_ne_zero N (hup z hz)
    field_simp
  · refine differentiableOn_pi.2 fun j => ?_
    refine (((hR.mono hsub2).mul ((hd j q b).mono hsub3)).mul (((hd p q b).mono hsub3).inv hne)).congr fun z hz => ?_
    have h3 := hup z hz
    have h4 := right_ne_zero_of_mul (hne z hz)
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

end UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation
