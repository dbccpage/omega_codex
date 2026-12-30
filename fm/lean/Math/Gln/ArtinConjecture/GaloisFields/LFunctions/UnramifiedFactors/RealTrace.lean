import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.SplitTrace
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

def dd (n : ℕ) (l : Fin n → ℂ) (a : Fin (2 * n + 1)) : ℂ :=
  if h0 : a.val = 0 then 1 else if hb : a.val ≤ n then l ⟨a.val - 1, by omega⟩ else
    (l ⟨2 * n - a.val, by have := a.isLt; omega⟩)⁻¹

def sig (n : ℕ) (a : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if h : a.val = 0 then a else ⟨2 * n + 1 - a.val, by have := a.isLt; omega⟩

theorem sig_val (n : ℕ) (a : Fin (2 * n + 1)) (h : a.val ≠ 0) : (sig n a).val = 2 * n + 1 - a.val := by
  unfold sig; rw [dif_neg h]

theorem sig_invol (n : ℕ) : Function.Involutive (sig n) := by
  intro a
  by_cases h0 : a.val = 0
  · unfold sig; rw [dif_pos h0, dif_pos h0]
  · have h1 : (sig n a).val ≠ 0 := by rw [sig_val n a h0]; have := a.isLt; omega
    apply Fin.ext
    rw [sig_val n _ h1, sig_val n a h0]; have := a.isLt; omega

theorem dd_sig_eq_inv (n : ℕ) (l : Fin n → ℂ) (a : Fin (2 * n + 1)) : dd n l (sig n a) = (dd n l a)⁻¹ := by
  by_cases h0 : a.val = 0
  · have : sig n a = a := by unfold sig; rw [dif_pos h0]
    rw [this]; unfold dd; rw [dif_pos h0]; simp
  · have hv := sig_val n a h0
    have ha := a.isLt
    have h1 : (sig n a).val ≠ 0 := by omega
    by_cases hb : a.val ≤ n
    · have hb' : ¬ (sig n a).val ≤ n := by omega
      unfold dd
      rw [dif_neg h1, dif_neg hb', dif_neg h0, dif_pos hb]
      congr 2; apply Fin.ext; simp only; omega
    · have hb' : (sig n a).val ≤ n := by omega
      unfold dd
      rw [dif_neg h1, dif_pos hb', dif_neg h0, dif_neg hb, inv_inv]
      congr 1; apply Fin.ext; simp only; omega

theorem trace_real_of_pair {N : ℕ} (d : Fin N → ℂ) (σ : Fin N → Fin N) (hσ : Function.Involutive σ)
    (hd : ∀ a, d (σ a) = (d a)⁻¹) (hU : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ) (m : ℕ) :
    conj ((Matrix.diagonal d ^ m).trace) = (Matrix.diagonal d ^ m).trace := by
  have hu : ∀ a, d a * conj (d a) = 1 := by
    intro a
    rw [Matrix.mem_unitaryGroup_iff] at hU
    have := congrFun (congrFun hU a) a
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
    exact this
  have hc : ∀ a, conj (d a) = (d a)⁻¹ := fun a => (eq_inv_of_mul_eq_one_right (hu a))
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal, map_sum]
  simp only [Pi.pow_apply, map_pow, hc]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm σ hσ)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Function.Involutive.coe_toPerm, hd, inv_pow, inv_inv]

end ArtinGaloisProofs.MeanTestUnramified
