import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.FormContinuity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

lemma single_dotProduct_mulVec_single₂ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i j : ι) :
    (Pi.single i 1 : ι → ℂ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma dot_expand {ι : Type} [Fintype ι] [DecidableEq ι] (v' v : ι → ℂ) (M : Matrix ι ι ℂ) :
    v' ⬝ᵥ M *ᵥ v = ∑ i, ∑ j, v' i * v j * M i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def vv (X : Setup K N) : X.ι ⊕ X.ι → X.H × X.H := Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i))

def wT (X : Setup K N) (τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q)) : X.ι → X.H × X.H :=
  fun i => vv X (X.b₂ (τ (.inr (.inr (.inl i)))))

def c0 (X : Setup K N) : ℂ := ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹

lemma e_norm (X : Setup K N) (i : X.ι) : ‖X.e i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun σ => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
  simp only [Setup.e]
  split_ifs <;> simp

lemma norm_vv_fst_le_one (X : Setup K N) (y : X.ι ⊕ X.ι) : ‖(vv X y).1‖ ≤ 1 := by
  cases y with
  | inl i => exact e_norm X i
  | inr i => simp [vv]

lemma norm_vv_snd_le_one (X : Setup K N) (y : X.ι ⊕ X.ι) : ‖(vv X y).2‖ ≤ 1 := by
  cases y with
  | inl i => simp [vv]
  | inr i => exact e_norm X i

lemma norm_vv_le_one (X : Setup K N) (y : X.ι ⊕ X.ι) : ‖vv X y‖ ≤ 1 :=
  max_le (norm_vv_fst_le_one X y) (norm_vv_snd_le_one X y)

lemma ker_expand (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (hx : x ∈ X.cone)
    (hx' : x' ∈ X.cone) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    φ (a⁻¹ * iK K N l * a').val * X.ker x x' l α β = c0 X * ∑ τ, ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      X.dlog x (vv X (X.b₂ (τ (.inl ())))).1 * ∑ i, ∑ j,
        α (fun k => (vv X (X.b₂ (τ (.inr (.inl k))))).1) i * β (fun k => (vv X (X.b₂ (τ (.inr (.inr (.inr k)))))).2) j *
        ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
          ArtinGaloisProofs.z6pull.ThetaSummandAt X P φ a a' (Pi.single i 1) (Pi.single j 1) x x' (wT X τ) (ArtinGaloisProofs.z6pull.emb X l.val)) := by
  simp only [← ArtinGaloisProofs.z6pull.term_eq X P hP φ a a' _ _ x x' hx hx', single_dotProduct_mulVec_single₂]
  unfold Setup.ker c0 wT vv
  simp only [dot_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma abs_bd {T I J' : Type} [Fintype T] [Fintype I] [Fintype J'] (c : ℂ) (s dl : T → ℂ) (A : T → I → ℂ)
    (B : T → J' → ℂ) (G : T → I → J' → ℂ) (e : ℕ) (BL Bα Bβ : ℝ) (hs : ∀ τ, ‖s τ‖ ≤ 1)
    (hdl : ∀ τ, ‖dl τ‖ ≤ BL) (hA : ∀ τ i, ‖A τ i‖ ≤ Bα) (hB : ∀ τ j, ‖B τ j‖ ≤ Bβ) (h0 : 0 ≤ BL)
    (h1 : 0 ≤ Bα) (h2 : 0 ≤ Bβ) :
    ‖c * ∑ τ, s τ * dl τ * ∑ i, ∑ j, A τ i * B τ j * ((-1) ^ e * G τ i j)‖ ≤
      ‖c‖ * BL * Bα * Bβ * ∑ τ, ∑ i, ∑ j, ‖G τ i j‖ := by
  rw [norm_mul, show ‖c‖ * BL * Bα * Bβ * ∑ τ, ∑ i, ∑ j, ‖G τ i j‖ =
    ‖c‖ * (BL * Bα * Bβ * ∑ τ, ∑ i, ∑ j, ‖G τ i j‖) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [norm_mul, norm_mul]
  have hsum : ‖∑ i, ∑ j, A τ i * B τ j * ((-1) ^ e * G τ i j)‖ ≤ Bα * Bβ * ∑ i, ∑ j, ‖G τ i j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hA τ i) (hB τ j) (norm_nonneg _) h1) (norm_nonneg _)
  have hG0 : 0 ≤ ∑ i, ∑ j, ‖G τ i j‖ := by positivity
  calc ‖s τ‖ * ‖dl τ‖ * ‖∑ i, ∑ j, A τ i * B τ j * ((-1) ^ e * G τ i j)‖
      ≤ 1 * BL * (Bα * Bβ * ∑ i, ∑ j, ‖G τ i j‖) :=
        mul_le_mul (mul_le_mul (hs τ) (hdl τ) (norm_nonneg _) zero_le_one) hsum (norm_nonneg _)
          (by positivity)
    _ = BL * Bα * Bβ * ∑ i, ∑ j, ‖G τ i j‖ := by ring

lemma sign_norm {T : Type} [Fintype T] [DecidableEq T] (τ : Equiv.Perm T) :
    ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ ≤ 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

lemma ker_bound (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (hx : x ∈ X.cone)
    (hx' : x' ∈ X.cone) (l : GL (Fin N) K) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (BL Bα Bβ : ℝ) (h0 : 0 ≤ BL) (h1 : 0 ≤ Bα) (h2 : 0 ≤ Bβ)
    (hBL : ∀ y : X.ι ⊕ X.ι, ‖X.dlog x (vv X y).1‖ ≤ BL)
    (hBα : ∀ vs : Fin X.q' → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖α vs‖ ≤ Bα)
    (hBβ : ∀ vs : Fin X.q → X.H, (∀ k, ‖vs k‖ ≤ 1) → ‖β vs‖ ≤ Bβ) :
    ‖φ (a⁻¹ * iK K N l * a').val * X.ker x x' l α β‖ ≤ ‖c0 X‖ * BL * Bα * Bβ *
      ∑ τ, ∑ i, ∑ j, ‖ArtinGaloisProofs.z6pull.ThetaSummandAt X P φ a a' (Pi.single i 1) (Pi.single j 1) x x' (wT X τ)
        (ArtinGaloisProofs.z6pull.emb X l.val)‖ := by
  rw [ker_expand X P hP φ a a' x x' hx hx' l α β]
  exact abs_bd _ _ _ _ _ _ _ BL Bα Bβ (fun τ => sign_norm τ) (fun τ => hBL _)
    (fun τ i => (norm_le_pi_norm _ i).trans (hBα _ fun k => norm_vv_fst_le_one X _))
    (fun τ j => (norm_le_pi_norm _ j).trans (hBβ _ fun k => norm_vv_snd_le_one X _)) h0 h1 h2

end ArtinGaloisProofs.ThetaIntegralUnfolding
