import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.InverseBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open Matrix Complex ArtinGalois.Z MeasureTheory
open scoped ComplexOrder

namespace ArtinGaloisProofs.PosDefFormDomain
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def tr (x : X.H) : ℝ := ∑ σ, ∑ i, x σ i i

theorem ent_le (x : X.H) (σ : X.Φ) (a b : Fin N) : |x σ a b| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x σ a) b).trans ((norm_le_pi_norm (x σ) a).trans (norm_le_pi_norm x σ))

theorem diag_le {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (a : Fin N) : x σ a a ≤ tr X x := by
  have h0 : ∀ τ i, 0 ≤ x τ i i := fun τ i => (posDef_diag_pos (hx τ) i).le
  calc x σ a a ≤ ∑ i, x σ i i := Finset.single_le_sum (fun i _ => h0 σ i) (Finset.mem_univ a)
    _ ≤ tr X x := Finset.single_le_sum (f := fun τ => ∑ i, x τ i i)
        (fun τ _ => Finset.sum_nonneg fun i _ => h0 τ i) (Finset.mem_univ σ)

theorem norm_le_tr {x : X.H} (hx : x ∈ X.cone) : ‖x‖ ≤ 2 * tr X x := by
  have h0 : 0 ≤ tr X x := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => (posDef_diag_pos (hx τ) i).le
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun σ => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun b => ?_
  rw [Real.norm_eq_abs]
  linarith [posDef_abs_entry_le_diag_add (hx σ) a b, diag_le X hx σ a, diag_le X hx σ b]

def Bd (x : X.H) : ℝ := N.factorial * (2 * (1 + ‖x‖)) ^ N

theorem norm_hermitianMatrix_le_two_mul_one_add (x : X.H) (σ : X.Φ) (i j : Fin N) : ‖hm (x σ) i j‖ ≤ 2 * (1 + ‖x‖) :=
  (norm_hermitianMatrix_entry_le_of_abs_le (x σ) (ent_le X x σ) i j).trans (by linarith [norm_nonneg x])

theorem one_le_Bd (x : X.H) : 1 ≤ Bd X x :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N) (one_le_pow₀ (by linarith [norm_nonneg x]))

theorem d_le (x : X.H) (σ : X.Φ) : (hm (x σ)).det.re ≤ Bd X x :=
  (Complex.re_le_norm _).trans (det_bd _ (by linarith [norm_nonneg x]) (norm_hermitianMatrix_le_two_mul_one_add X x σ))

theorem dete_le_pow {x : X.H} (hx : x ∈ X.cone) : X.detProduct₂ x ≤ Bd X x ^ Fintype.card X.Φ := by
  unfold Setup.detProduct₂
  calc ∏ σ, (hm (x σ)).det.re ≤ ∏ _σ : X.Φ, Bd X x :=
        Finset.prod_le_prod₀ (fun σ _ => (posDef_det_re_pos (hx σ)).1.le) fun σ _ => d_le X x σ
    _ = _ := by simp [Finset.prod_const]

theorem dete_le_det_mul_pow {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) :
    X.detProduct₂ x ≤ (hm (x σ)).det.re * Bd X x ^ Fintype.card X.Φ := by
  classical
  unfold Setup.detProduct₂
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  refine mul_le_mul_of_nonneg_left ?_ (posDef_det_re_pos (hx σ)).1.le
  calc ∏ τ ∈ Finset.univ.erase σ, (hm (x τ)).det.re ≤ ∏ _τ ∈ Finset.univ.erase σ, Bd X x :=
        Finset.prod_le_prod₀ (fun τ _ => (posDef_det_re_pos (hx τ)).1.le) fun τ _ => d_le X x τ
    _ = Bd X x ^ (Finset.univ.erase σ).card := Finset.prod_const _
    _ ≤ Bd X x ^ Fintype.card X.Φ :=
        pow_le_pow_right₀ (one_le_Bd X x) ((Finset.card_erase_le).trans (by simp))

theorem inv_le {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) (i j : Fin N) :
    ‖(hm (x σ))⁻¹ i j‖ ≤ Bd X x ^ (Fintype.card X.Φ + 1) / X.detProduct₂ x := by
  have hd := (posDef_det_re_pos (hx σ)).1
  have hD := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  have h1 := inv_bd (hx σ) (c := 2 * (1 + ‖x‖)) (by linarith [norm_nonneg x]) (norm_hermitianMatrix_le_two_mul_one_add X x σ) i j
  rw [show (N.factorial : ℝ) * (2 * (1 + ‖x‖)) ^ N = Bd X x from rfl] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ hd hD]
  have := dete_le_det_mul_pow X hx σ
  have hB := one_le_Bd X x
  calc Bd X x * X.detProduct₂ x ≤ Bd X x * ((hm (x σ)).det.re * Bd X x ^ Fintype.card X.Φ) :=
        mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

theorem size_mul_dete_le {x : X.H} (hx : x ∈ X.cone) :
    X.sz x * X.detProduct₂ x ≤ (1 + Fintype.card X.Φ * N * N) * (1 + ‖x‖) * Bd X x ^ (Fintype.card X.Φ + 1) := by
  have hD := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  have hB := one_le_Bd X x
  have hs : ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤
      Fintype.card X.Φ * N * N * (Bd X x ^ (Fintype.card X.Φ + 1) / X.detProduct₂ x) := by
    calc ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖ ≤
          ∑ _σ : X.Φ, ∑ _i : Fin N, ∑ _j : Fin N, Bd X x ^ (Fintype.card X.Φ + 1) / X.detProduct₂ x :=
          Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => inv_le X hx σ i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hdl := dete_le_pow X hx
  have e : Fintype.card X.Φ * N * N * (Bd X x ^ (Fintype.card X.Φ + 1) / X.detProduct₂ x) * X.detProduct₂ x =
      Fintype.card X.Φ * N * N * Bd X x ^ (Fintype.card X.Φ + 1) := by field_simp
  have hBk : Bd X x ^ Fintype.card X.Φ ≤ Bd X x ^ (Fintype.card X.Φ + 1) := pow_le_pow_right₀ hB (by omega)
  have hL : 0 ≤ ‖x‖ := norm_nonneg x
  show (1 + ‖x‖ + ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖) * X.detProduct₂ x ≤ _
  calc (1 + ‖x‖ + ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖) * X.detProduct₂ x
      ≤ (1 + ‖x‖ + Fintype.card X.Φ * N * N * (Bd X x ^ (Fintype.card X.Φ + 1) / X.detProduct₂ x)) * X.detProduct₂ x :=
        mul_le_mul_of_nonneg_right (by linarith) hD.le
    _ = (1 + ‖x‖) * X.detProduct₂ x + Fintype.card X.Φ * N * N * Bd X x ^ (Fintype.card X.Φ + 1) := by rw [add_mul, e]
    _ ≤ (1 + ‖x‖) * Bd X x ^ (Fintype.card X.Φ + 1) +
          (1 + ‖x‖) * (Fintype.card X.Φ * N * N * Bd X x ^ (Fintype.card X.Φ + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hdl.trans hBk) (by linarith))
          (le_mul_of_one_le_left (by positivity) (by linarith))
    _ = _ := by ring

end ArtinGaloisProofs.PosDefFormDomain
