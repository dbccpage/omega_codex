import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.FormScaling
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma bdd_on' {α E : Type} [TopologicalSpace α] [NormedAddCommGroup E] {S : Set α} (hS : IsCompact S) {f : α → E}
    (hf : ContinuousOn f S) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

set_option maxHeartbeats 800000 in
theorem thetaValue_bound (h1 : T1a) (h2 : ThetaDecayAtZero) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)
    {η' : X.ValuedDifferentialForm X.q'} (hη' : X.Closed true η') {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η)
    {C1 C2 : Set X.H} (hC1 : IsCompact C1) (hC1c : C1 ⊆ X.cone) (hC2 : IsCompact C2) (thirdComplexityCondition : C2 ⊆ X.cone)
    (A1 A2 : Finset (FiniteAdelicGeneralLinear₂ K N)) (M : ℕ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ a ∈ A1, ∀ a' ∈ A2, ∀ x ∈ C1, ∀ y ∈ C2, ∀ r : ℝ, 0 < r →
      ‖thv X P φ a a' x (r • y) (η' x a) (η (r • y) a')‖ ≤
        Cst * ((r⁻¹) ^ X.q * (max 1 r) ^ Fintype.card X.ι * (min r r⁻¹) ^ M) := by
  have hb1 : ∀ τ : Equiv.Perm (κ X), ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C1, ‖X.dlog x (ev X (τ (.inl ()))).1‖ ≤ B :=
    fun τ => bdd_on' hC1 ((continuousOn_dlog X _).mono hC1c)
  choose B1 hB1p hB1 using hb1
  have hb2 : ∀ (τ : Equiv.Perm (κ X)) (s : X.δ) (a : FiniteAdelicGeneralLinear₂ K N), ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C1,
      ‖η' x a (fun i => (ev X (τ (.inr (.inl i)))).1) s‖ ≤ B := fun τ s a =>
    bdd_on' hC1 (((continuous_apply s).comp_continuousOn ((continuous_eval_const _).comp_continuousOn
      (hη'.smooth a).continuousOn)).mono hC1c)
  choose B2 hB2p hB2 using hb2
  have hb3 : ∀ (τ : Equiv.Perm (κ X)) (t : X.δ) (a' : FiniteAdelicGeneralLinear₂ K N), ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ C2,
      ‖η y a' (fun i => (ev X (τ (.inr (.inr (.inr i))))).2) t‖ ≤ B := fun τ t a' =>
    bdd_on' hC2 (((continuous_apply t).comp_continuousOn ((continuous_eval_const _).comp_continuousOn
      (hη.smooth a').continuousOn)).mono thirdComplexityCondition)
  choose B3 hB3p hB3 using hb3
  have hb4 : ∀ (τ : Equiv.Perm (κ X)), ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ C1 ×ˢ C2, ∀ i,
      ‖X.formDerivative p.1 p.2 (ev X (τ (.inr (.inr (.inl i)))))‖ ≤ B := fun τ => by
    have hi : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ C1 ×ˢ C2, ‖X.formDerivative p.1 p.2 (ev X (τ (.inr (.inr (.inl i)))))‖ ≤ B :=
      fun i => bdd_on' (hC1.prod hC2) ((continuousOn_dform X _).mono (Set.prod_mono hC1c thirdComplexityCondition))
    choose B hBp hB using hi
    exact ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hBp i, fun p hp i =>
      (hB i p hp).trans (Finset.single_le_sum (fun j _ => hBp j) (Finset.mem_univ i))⟩
  choose B4 hB4p hB4 using hb4
  set CH : Set (X.ι → X.ι → ℂ) := (fun p : X.H × X.H => (X.form p.1 p.2 : X.ι → X.ι → ℂ)) '' (C1 ×ˢ C2)
  have hCH : IsCompact CH := (hC1.prod hC2).image_of_continuousOn ((continuousOn_form X).mono (Set.prod_mono hC1c thirdComplexityCondition))
  have hCHd : CH ⊆ Dom X.ι := by
    rintro _ ⟨p, hp, rfl⟩
    exact (((hP K N X).2 P φ 1 1 0 0 hPol hφ).2 p.1 (hC1c hp.1) p.2 (thirdComplexityCondition hp.2)).1
  have hb5 : ∀ (s t : X.δ) (a a' : FiniteAdelicGeneralLinear₂ K N), ∃ c : ℝ, 0 ≤ c ∧ ∀ H ∈ CH, ∀ A : X.ι → X.ι → X.ι → ℂ, ∀ r : ℝ, 0 < r →
      ‖theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (r • H) A‖ ≤
        c * (max 1 ‖A‖) ^ Fintype.card X.ι * (min r r⁻¹) ^ M := fun s t a a' =>
    theta_bound h1 h2 (((hP K N X).2 P φ a a' _ _ hPol hφ).1) hCHd hCH M
  choose c5 hc5p hc5 using hb5
  set coef : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Equiv.Perm (κ X) → X.δ → X.δ → ℝ := fun a a' τ s t =>
    ‖cτ X τ‖ * B1 τ * (B2 τ s a * B3 τ t a') * (c5 s t a a' * (max 1 (B4 τ)) ^ Fintype.card X.ι)
  have hcoef : ∀ a a' τ s t, 0 ≤ coef a a' τ s t := fun a a' τ s t => by
    simp only [coef]
    have := hB1p τ; have := hB2p τ s a; have := hB3p τ t a'; have := hc5p s t a a'
    positivity
  have hS : ∀ a a', 0 ≤ ∑ τ, ∑ s, ∑ t, coef a a' τ s t := fun a a' =>
    Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => hcoef a a' τ s t
  refine ⟨∑ a ∈ A1, ∑ a' ∈ A2, ∑ τ, ∑ s, ∑ t, coef a a' τ s t,
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => hS a a', ?_⟩
  intro a ha a' ha' x hx y hy r hr
  have hry := smul_cone X hr (thirdComplexityCondition hy)
  set R := (r⁻¹) ^ X.q * (max 1 r) ^ Fintype.card X.ι * (min r r⁻¹) ^ M
  have hR : 0 ≤ R := by
    have : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
    positivity
  have hterm : ∀ τ s t, ‖cτ X τ * X.dlog x (ev X (τ (.inl ()))).1 *
      (η' x a (fun i => (ev X (τ (.inr (.inl i)))).1) s * η (r • y) a' (fun i => (ev X (τ (.inr (.inr (.inr i))))).2) t) *
      theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form x (r • y))
        (fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i))))))‖ ≤ coef a a' τ s t * R := by
    intro τ s t
    have hβ : ‖η (r • y) a' (fun i => (ev X (τ (.inr (.inr (.inr i))))).2) t‖ ≤ (r⁻¹) ^ X.q * B3 τ t a' := by
      rw [eta_scale X hη hr (thirdComplexityCondition hy), Pi.smul_apply, norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact mul_le_mul_of_nonneg_left (hB3 τ t a' y hy) (by positivity)
    have hA : ‖(fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i))))))‖ ≤ max 1 r * max 1 (B4 τ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      refine (dform_ev X x y hr _).trans ?_
      exact mul_le_mul_of_nonneg_left ((hB4 τ (x, y) ⟨hx, hy⟩ i).trans (le_max_right _ _)) (by positivity)
    have hmA : max 1 ‖(fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i))))))‖ ≤
        max 1 r * max 1 (B4 τ) :=
      max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hA
    have hθ := hc5 s t a a' (X.form x y) ⟨(x, y), ⟨hx, hy⟩, rfl⟩ (fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i)))))) r hr
    have hθ' : ‖theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form x (r • y))
        (fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i))))))‖ ≤
        c5 s t a a' * (max 1 r * max 1 (B4 τ)) ^ Fintype.card X.ι * (min r r⁻¹) ^ M := by
      refine ((congrArg (fun H : X.ι → X.ι → ℂ => ‖theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) H
        (fun i => X.formDerivative x (r • y) (ev X (τ (.inr (.inr (.inl i))))))‖) (form_smul X x y r)).trans_le hθ).trans ?_
      have : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
      gcongr
      exact hc5p s t a a'
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1' := hB1 τ x hx
    have h2' := hB2 τ s a x hx
    have p1 := hB1p τ
    have p2 := hB2p τ s a
    have p3 := hB3p τ t a'
    have p4 : 0 ≤ r⁻¹ ^ X.q := by positivity
    calc _ ≤ ‖cτ X τ‖ * B1 τ * (B2 τ s a * ((r⁻¹) ^ X.q * B3 τ t a')) *
          (c5 s t a a' * (max 1 r * max 1 (B4 τ)) ^ Fintype.card X.ι * (min r r⁻¹) ^ M) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1' (norm_nonneg _))
            (mul_le_mul h2' hβ (norm_nonneg _) p2) (by positivity) (by positivity)) hθ' (norm_nonneg _)
            (by positivity)
      _ = coef a a' τ s t * R := by
          simp only [coef, R, mul_pow]
          ring
  rw [thetaValue_expand X hP hPol hφ a a' (hC1c hx) hry]
  calc _ ≤ ∑ τ, ∑ s, ∑ t, coef a a' τ s t * R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        exact hterm τ s t
    _ = (∑ τ, ∑ s, ∑ t, coef a a' τ s t) * R := by simp only [Finset.sum_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hR
        refine (Finset.single_le_sum (f := fun a => ∑ a' ∈ A2, ∑ τ, ∑ s, ∑ t, coef a a' τ s t)
          (fun a _ => Finset.sum_nonneg fun a' _ => hS a a') ha).trans' ?_
        exact Finset.single_le_sum (f := fun a' => ∑ τ, ∑ s, ∑ t, coef a a' τ s t)
          (fun a' _ => hS a a') ha'

end ArtinGaloisProofs.ThetaIntegralHolomorphy
