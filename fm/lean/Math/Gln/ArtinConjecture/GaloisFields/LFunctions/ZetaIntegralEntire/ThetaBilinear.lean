import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ModulusInvariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false

section th
variable {J : Type} [Fintype J] [DecidableEq J]

lemma theta_smul (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) (c : ℂ) :
    theta α H (c • A) = c ^ Fintype.card J * theta α H A := by
  simp only [theta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (Matrix.of fun i => Matrix.of ((c • A) i) *ᵥ star l) = c • Matrix.of fun i => Matrix.of (A i) *ᵥ star l := by
    ext i j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, Matrix.det_smul]
  ring

lemma theta_bound (h1 : T1a) (h2 : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α)
    {C : Set (J → J → ℂ)} (hC : C ⊆ Dom J) (hc : IsCompact C) (M : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ H ∈ C, ∀ A : J → J → J → ℂ, ∀ r : ℝ, 0 < r →
      ‖theta α (r • H) A‖ ≤ c * (max 1 ‖A‖) ^ Fintype.card J * (min r r⁻¹) ^ M := by
  obtain ⟨c1, hc1⟩ := ((h1 J α hα).2 C hC hc).2 M
  obtain ⟨c2, hc2⟩ := h2 J α hα C hC hc M
  refine ⟨max (max c1 c2) 0, le_max_right _ _, fun H hH A r hr => ?_⟩
  have hL : 1 ≤ max 1 ‖A‖ := le_max_left _ _
  have hL0 : 0 < max 1 ‖A‖ := lt_of_lt_of_le one_pos hL
  have hA : ‖(((max 1 ‖A‖)⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hL0.le), inv_mul_le_iff₀ hL0, mul_one]
    exact le_max_right _ _
  have e : theta α (r • H) A = ((max 1 ‖A‖ : ℝ) : ℂ) ^ Fintype.card J *
      theta α (r • H) ((((max 1 ‖A‖)⁻¹ : ℝ) : ℂ) • A) := by
    rw [theta_smul, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, mul_inv_cancel₀ hL0.ne', Complex.ofReal_one,
      one_pow, one_mul]
  have hb : ‖theta α (r • H) ((((max 1 ‖A‖)⁻¹ : ℝ) : ℂ) • A)‖ ≤ max (max c1 c2) 0 * (min r r⁻¹) ^ M := by
    rcases le_total 1 r with hr1 | hr1
    · have hm : min r r⁻¹ = r⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hr1).trans hr1)
      rw [hm, inv_pow]
      calc _ ≤ c1 / r ^ M := hc1 H hH _ hA r hr1
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          gcongr
          exact (le_max_left _ _).trans (le_max_left _ _)
    · have hm : min r r⁻¹ = r := min_eq_left (hr1.trans ((one_le_inv₀ hr).2 hr1))
      rw [hm]
      calc _ ≤ c2 * r ^ M := hc2 H hH _ hA r hr hr1
        _ ≤ _ := by
          gcongr
          exact (le_max_right _ _).trans (le_max_left _ _)
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL0.le]
  calc (max 1 ‖A‖) ^ Fintype.card J * ‖theta α (r • H) ((((max 1 ‖A‖)⁻¹ : ℝ) : ℂ) • A)‖ ≤
        (max 1 ‖A‖) ^ Fintype.card J * (max (max c1 c2) 0 * (min r r⁻¹) ^ M) := by gcongr
    _ = _ := by ring

end th

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

instance ι_ne : Nonempty X.ι := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := K)).toRingHom⟩
  have hΦ : ∃ τ, τ ∈ X.Φ := by
    by_cases h : σ ∈ X.Φ
    · exact ⟨σ, h⟩
    · exact ⟨_, not_not.1 (mt (X.typ σ).2 h)⟩
  obtain ⟨τ, hτ⟩ := hΦ
  exact ⟨(⟨τ, hτ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩

lemma pair_exp (Q : Matrix X.δ X.δ ℂ) (v' v : X.δ → ℂ) :
    v' ⬝ᵥ Q *ᵥ v = ∑ s, ∑ t, v' s * v t * (Pi.single s 1 ⬝ᵥ Q *ᵥ Pi.single t 1) := by
  have hs : ∀ s t, (Pi.single s 1 ⬝ᵥ Q *ᵥ Pi.single t 1) = Q s t := fun s t => by
    simp [Matrix.mulVec_single_one, single_one_dotProduct]
  simp only [hs]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma theta_bil (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v' v : X.δ → ℂ) (w : X.ι → X.H × X.H) :
    theta (X.frac P φ a a' v' v) (X.form x x') (fun i => X.formDerivative x x' (w i)) =
      ∑ s, ∑ t, v' s * v t * theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form x x')
        (fun i => X.formDerivative x x' (w i)) := by
  have hs := fun v' v => (((hP K N X).2 P φ a a' v' v hPol hφ).2 x hx x' hx').2 w
  have h2 := hasSum_sum fun s (_ : s ∈ Finset.univ) => hasSum_sum fun t (_ : t ∈ Finset.univ) =>
    (hs (Pi.single s 1) (Pi.single t 1)).mul_left (v' s * v t)
  have e : (fun l : GL (Fin N) K => ∑ s, ∑ t, v' s * v t *
      (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det *
        (Pi.single s 1 ⬝ᵥ X.Q x x' l *ᵥ Pi.single t 1))) = fun l =>
      φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v) := by
    funext l
    rw [pair_exp X _ v' v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [e] at h2
  have h3 := (hs v' v).unique h2
  have hc : ((-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hc
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end ArtinGaloisProofs.ThetaIntegralHolomorphy
