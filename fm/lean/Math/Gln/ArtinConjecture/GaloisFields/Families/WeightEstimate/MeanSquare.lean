import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.HighDegreeBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem orth_finset (hE0 : ArtinGaloisProofs.TraceWeightEstimate.E0W) (hWU : ArtinGalois.BaseChangeLemmaOfInputs.WeylSU) (hWS : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {B : Base} {c : Consts}
    {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (F : Finset B.P) (a : B.P → ℂ)
    (hF : ∀ p ∈ F, pl p ∉ W.S ∧ 2 * deg p ≤ W.n) :
    ∫ g, ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ∂W.μK ≤ (W.n * (W.N + 1) ^ 2 : ℝ) * ∑ p ∈ F, ‖a p‖ ^ 2 := by
  set a' : B.P → ℂ := fun p => if p ∈ F then a p else 0 with ha'
  have hsub : Function.support a' ⊆ (F : Set B.P) := fun p hp => by
    by_contra h; apply hp; simp only [ha']; rw [if_neg (fun h' => h (Finset.mem_coe.2 h'))]
  have h := hE0 hWU hWS c B W hW i a' ((F.finite_toSet).subset hsub) (fun p hp => hF p (hsub hp))
  have e1 : ∀ g, ∑ᶠ p, a' p * W.x i p g = ∑ p ∈ F, a p * W.x i p g := fun g => by
    rw [finsum_eq_sum_of_support_subset _ (fun p hp => hsub (left_ne_zero_of_mul hp))]
    exact Finset.sum_congr rfl fun p hp => by simp [ha', hp]
  have e2 : ∑ᶠ p, ‖a' p‖ ^ 2 = ∑ p ∈ F, ‖a p‖ ^ 2 := by
    rw [finsum_eq_sum_of_support_subset _ (fun p hp => hsub (by
      intro h0; apply hp; simp [h0]))]
    exact Finset.sum_congr rfl fun p hp => by simp [ha', hp]
  simp only [e1] at h
  rw [e2] at h
  exact h

set_option maxHeartbeats 800000 in
theorem meanSquareBound_of_kuznetsov (hEK : ArtinGaloisProofs.TraceWeightEstimate.KuznetsovMeanEstimate) (hE0 : ArtinGaloisProofs.TraceWeightEstimate.E0W) : ArtinGaloisProofs.TraceWeightEstimate.PrimeSumMeanSquareBound := by
  intro hWU hWS c θ hθ
  obtain ⟨N₁, hEK'⟩ := hEK c (θ / 4) (by positivity)
  refine ⟨max N₁ (4 * ⌈2 / θ⌉₊ + 1), fun B W hN hW => ?_⟩
  have hWN : W.N = 2 * W.n + 1 := rfl
  obtain ⟨KE, T₀, hKE, hEKW⟩ := hEK' B W (le_trans (le_max_left _ _) hN) hW
  obtain ⟨K3, hK3⟩ := hW.a3.l31 2 (by norm_num) (θ / 8) (by positivity)
  set M := W.n / 2 with hM
  have hMθ : 2 < θ * (M + 1) := by
    have hn : 4 * ⌈2 / θ⌉₊ + 1 ≤ 2 * W.n + 1 := hWN ▸ le_trans (le_max_right _ _) hN
    have h1 : ⌈2 / θ⌉₊ ≤ M := by omega
    have h2 : 2 / θ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h3 : 2 ≤ θ * M := by rw [div_le_iff₀ hθ] at h2; linarith
    nlinarith
  have hsum := hi_summable hW.pl θ hθ M hMθ
  set Z := ∑' p : B.P, (if M < deg p then ((nm p : ℕ) : ℝ) ^ (-θ) else 0) with hZ
  set Cl := (1 / (1 - (2 : ℝ) ^ (-(θ / 4)))) * (1 + KE * (max K3 0) * (2 : ℝ) ^ (3 * θ / 4)) with hCl
  have hr1 : (2 : ℝ) ^ (-(θ / 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCl0 : 0 < Cl := by
    have h1 : 0 < 1 / (1 - (2 : ℝ) ^ (-(θ / 4))) := one_div_pos.2 (by linarith)
    have h2 : 0 ≤ KE * (max K3 0) * (2 : ℝ) ^ (3 * θ / 4) := by positivity
    exact mul_pos h1 (by linarith)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun p => by split_ifs <;> positivity
  set K0 : ℝ := (W.n * (W.N + 1) ^ 2 : ℝ) with hK0d
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨2 * (Cl * (K0 + 1)) + 2 * ((1 + KE) * ((W.N + 1) ^ 2 * Z)), T₀, by positivity, fun i hT a ha hsupp => ?_⟩
  have hEKi := hEKW i hT
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  haveI := hP.1
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith [hW.T1 i])
  have hK1 : ∑ τ, W.mass i τ ≤ 1 + KE := by
    have h := hEKi 1 le_rfl (one_le_pow₀ hX1) (fun _ => 1) (one_mem W i)
    have e1 : W.E i (fun z => (fun _ : W.K => (1 : ℂ)) z.2) = ((∑ τ, W.mass i τ : ℝ) : ℂ) := by
      unfold TowerWithFamilies.E; push_cast; simp
    have e2 : ∫ g, (fun _ : W.K => (1 : ℂ)) g ∂W.μK = 1 := by simp
    have e3 : W.integralLpNorm 2 (fun _ : W.K => (1 : ℂ)) = 1 := by unfold TowerWithFamilies.integralLpNorm; simp
    rw [e1, e2, e3, Real.one_rpow, mul_one, mul_one] at h
    have e4 : ((∑ τ, W.mass i τ : ℝ) : ℂ) - 1 = ((∑ τ, W.mass i τ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e4, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_abs_self (∑ τ, W.mass i τ - 1)]
  set F := ha.toFinset with hFdef
  have hg : ∀ g, ∑ᶠ p, a p * W.x i p g = ∑ p ∈ F, a p * W.x i p g := fun g =>
    finsum_eq_sum_of_support_subset _ (fun p hp => by
      rw [hFdef, Set.Finite.coe_toFinset]; exact left_ne_zero_of_mul hp)
  have hS : ∑ᶠ p, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ = ∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ :=
    finsum_eq_sum_of_support_subset _ (fun p hp => by
      rw [hFdef, Set.Finite.coe_toFinset]; intro h0; apply hp; simp [h0])
  rw [hS]
  simp only [hg]
  have hFs : ∀ p ∈ F, pl p ∉ W.S ∧ 2 * (nm p : ℝ) ≤ W.X i ^ ((c.A : ℝ) / 2) := fun p hp =>
    hsupp p ((ha.mem_toFinset).1 hp)
  set Flo := F.filter (fun p => 2 * deg p ≤ W.n) with hFlo
  set Fhi := F.filter (fun p => ¬ 2 * deg p ≤ W.n) with hFhi
  have hsplit : ∀ g, ∑ p ∈ F, a p * W.x i p g = ∑ p ∈ Flo, a p * W.x i p g + ∑ p ∈ Fhi, a p * W.x i p g :=
    fun g => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hSsplit : ∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ =
      ∑ p ∈ Flo, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ + ∑ p ∈ Fhi, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hl31' : ∀ l : ℝ, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm 2 f ≤ max K3 0 * l ^ (θ / 8) * W.integralLpNorm 1 f := by
    intro l hl f hf
    have hn1 : 0 ≤ W.integralLpNorm 1 f := by
      unfold TowerWithFamilies.integralLpNorm; exact Real.rpow_nonneg (integral_nonneg fun g => by positivity) _
    refine (hK3 i l hl f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)) hn1)
  have hlow := low_bound hW i KE (max K3 0) θ hθ hKE.le (le_max_right _ _) K0 hK0 hEKi hl31'
    (fun F' a' hF' => orth_finset hE0 hWU hWS hW i F' a' hF') Flo a
    (fun p hp => ⟨(hFs p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2, (hFs p (Finset.mem_filter.1 hp).1).2⟩)
    (by linarith)
  have hZF : ∑ p ∈ Fhi, ((nm p : ℕ) : ℝ) ^ (-θ) ≤ Z := by
    calc ∑ p ∈ Fhi, ((nm p : ℕ) : ℝ) ^ (-θ) = ∑ p ∈ Fhi, (if M < deg p then ((nm p : ℕ) : ℝ) ^ (-θ) else 0) :=
          Finset.sum_congr rfl fun p hp => by
            rw [if_pos]
            have := (Finset.mem_filter.1 hp).2
            omega
      _ ≤ Z := hsum.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)
  have hhigh := high_bound hW i θ Fhi a Z (1 + KE) hZF hK1
  have hmass : ∀ τ, 0 ≤ W.mass i τ := fun τ => hW.a5.pos i τ
  have hSlo : 0 ≤ ∑ p ∈ Flo, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := Finset.sum_nonneg fun p _ => by positivity
  have hShi : 0 ≤ ∑ p ∈ Fhi, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := Finset.sum_nonneg fun p _ => by positivity
  have hCh : 0 ≤ (1 + KE) * ((W.N + 1 : ℝ) ^ 2 * Z) := by positivity
  calc ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2
      ≤ ∑ τ, W.mass i τ * (2 * ‖∑ p ∈ Flo, a p * W.x i p (W.ev i τ).2‖ ^ 2 +
          2 * ‖∑ p ∈ Fhi, a p * W.x i p (W.ev i τ).2‖ ^ 2) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (by rw [hsplit]; exact sq_add_le _ _) (hmass τ)
    _ = 2 * ∑ τ, W.mass i τ * ‖∑ p ∈ Flo, a p * W.x i p (W.ev i τ).2‖ ^ 2 +
          2 * ∑ τ, W.mass i τ * ‖∑ p ∈ Fhi, a p * W.x i p (W.ev i τ).2‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ 2 * (Cl * K0 * ∑ p ∈ Flo, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) +
          2 * ((1 + KE) * ((W.N + 1) ^ 2 * Z) * ∑ p ∈ Fhi, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ) := by
        gcongr
    _ ≤ (2 * (Cl * (K0 + 1)) + 2 * ((1 + KE) * ((W.N + 1) ^ 2 * Z))) * ∑ p ∈ F, ‖a p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ θ := by
        rw [hSsplit]
        have hCK : 0 ≤ Cl * (K0 + 1) := by positivity
        nlinarith [mul_nonneg hCK hShi, mul_nonneg hCh hSlo, mul_nonneg hCl0.le hSlo]

end ArtinGaloisProofs.TraceWeightEstimate
