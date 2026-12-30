import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.Measurability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.SizeDeterminantBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z

theorem norm_sign {α : Type} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) :
    ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simp [e]

theorem det_le' {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {c : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ ≤ c ^ Fintype.card n := fun σ => by
    rw [norm_mul, norm_sign, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
      _ = c ^ Fintype.card n := by simp
  refine (Finset.sum_le_sum fun σ _ => this σ).trans ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem one_le_sz (x : X.H) : 1 ≤ X.sz x := by
  unfold Setup.sz
  have h1 : 0 ≤ ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith [norm_nonneg x]

theorem mulVec_le (Qm : Matrix X.δ X.δ ℂ) (y : X.δ → ℂ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ b b', ‖Qm b b'‖ ≤ B) :
    ‖Qm *ᵥ y‖ ≤ Fintype.card X.δ * B * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b', ‖Qm b b' * y b'‖ ≤ ∑ _b' : X.δ, B * ‖y‖ := Finset.sum_le_sum fun b' _ => by
        rw [norm_mul]; exact mul_le_mul (hB b b') (norm_le_pi_norm y b') (norm_nonneg _) hB0
    _ = Fintype.card X.δ * B * ‖y‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem w_le (v : Fin X.q → X.H) (k : X.ι ⊕ Fin X.q) :
    ‖Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) k‖ ≤
      ∑ i, ‖X.e i‖ + ∑ i, ‖v i‖ := by
  have h1 : 0 ≤ ∑ i, ‖X.e i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases k with i | i
  · refine norm_prod_le_iff.2 ⟨by simp; linarith, ?_⟩
    have := Finset.single_le_sum (f := fun i => ‖X.e i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    simp only [Sum.elim_inl]; linarith
  · refine norm_prod_le_iff.2 ⟨?_, by simp; linarith⟩
    have := Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    simp only [Sum.elim_inr]; linarith

theorem operatorIntegrand_bd (η : X.ValuedDifferentialForm X.q) (s : ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (x' : X.H) {A B E : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hdu : ∀ w σ i j, ‖X.du x x' 1 w σ i j‖ ≤ A * ‖w‖)
    (hQ : ∀ b b', ‖X.Q x x' 1 b b'‖ ≤ B) (hη : ‖η x' a‖ ≤ E) :
    ‖ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand X η s x a v x'‖ ≤ ‖ArtinGalois.ConeSegmentHomotopy.kc X s x x'‖ *
      (‖(((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹‖ *
        (Fintype.card (Equiv.Perm (X.ι ⊕ Fin X.q)) * ((Fintype.card X.ι).factorial *
          (A * (∑ i, ‖X.e i‖ + ∑ i, ‖v i‖)) ^ Fintype.card X.ι * (Fintype.card X.δ * B *
            (E * (∑ i, ‖X.e i‖ + ∑ i, ‖v i‖) ^ X.q))))) := by
  set W0 := ∑ i, ‖X.e i‖ + ∑ i, ‖v i‖ with hW0
  have hW : 0 ≤ W0 := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hE : 0 ≤ E := (norm_nonneg (η x' a)).trans hη
  unfold ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand
  have hsc : ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      cexp (-∑ σ, (X.u x x' 1 σ).trace) =
      ArtinGalois.ConeSegmentHomotopy.kc X s x x' * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ := by
    unfold ArtinGalois.ConeSegmentHomotopy.kc; ring
  rw [hsc, norm_smul, norm_mul, mul_assoc]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ ((Fintype.card X.ι).factorial * (A * W0) ^ Fintype.card X.ι *
    (Fintype.card X.δ * B * (E * W0 ^ X.q))) fun τ _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])
  dsimp only
  rw [norm_smul, norm_mul, norm_sign, one_mul]
  gcongr
  · exact det_le' _ fun i j =>
      (hdu _ _ _ _).trans (mul_le_mul_of_nonneg_left (w_le X v _) hA)
  · refine (mulVec_le X _ _ hB hQ).trans ?_
    gcongr
    refine ((η x' a).le_opNorm _).trans ?_
    gcongr
    calc ∏ i : Fin X.q, ‖(Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) (τ (.inr i))).2‖
        ≤ ∏ _i : Fin X.q, W0 := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
          (norm_snd_le _).trans (w_le X v _)
      _ = W0 ^ X.q := by simp

end X
end ArtinGaloisProofs.KernelIntegralOmega
