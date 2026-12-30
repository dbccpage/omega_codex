import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.UnipotentCoordinates
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

def ShellIntegrandSubstituted (D : Ms x) (W : x.G n → ℂ) (s : ℂ) (a : Fin n → ℤ) (z : x.K × (Fin (n - 1) → x.K)) : ℂ :=
  if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then ev W (CompanionTorusMatrix z.1 z.2) * (‖z.1‖ : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1) else 0

theorem Af_zero_fst_eq_zero (hn : 1 ≤ n) (D : Ms x) (W : x.G n → ℂ) (s : ℂ) (a : Fin n → ℤ) (ρ : Fin (n - 1) → x.K) :
    ShellIntegrandSubstituted D W s a (0, ρ) = 0 := by
  unfold ShellIntegrandSubstituted
  rw [if_neg]
  intro h
  apply InSh_det h
  rw [← norm_eq_zero, det_Gm hn]; simp

theorem shellIntegrand_pointwise_eq (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (a : Fin n → ℤ) (z : x.K × (Fin (n - 1) → x.K)) :
    (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) = ShellIntegrandSubstituted D W s a z * fc D f (r0 z.2) := by
  unfold itg ShellIntegrandSubstituted
  split_ifs <;> ring

theorem Phi_val (hn : 2 ≤ n) {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hE : IsElementaryFunction D f m Φ) {τ : x.K}
    (hτ : τ ≠ 0) (r : Fin (n - 1) → x.K) : Φ (uR (n := n) r * dg τ) = (D.ψ (-(r0 r)) : ℂ) * f τ := by
  have h1 : InPrincipalCongruenceSubgroup m (1 : Matrix (Fin n) (Fin n) x.K) := fun a b => by
    simp only [sub_self, Matrix.zero_apply, norm_zero]; exact (ArtinGaloisProofs.z6int2.eps_pos x m).le
  rw [uR_unip_coordinates, ← Matrix.mul_one (unip _ * dg τ), hE.2.2.2.1 (vR r) τ 1 hτ h1, unipotentCharacter_coordsOfVector hn, AddChar.map_neg_eq_inv,
    Circle.coe_inv]

theorem cpow_aux {y : ℝ} (hy : 0 < y) (w : ℂ) : ((y⁻¹ : ℝ) : ℂ) ^ w = (y : ℂ) ^ (-w) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg]

theorem Ft_C0_inv_mul_uR (hn : 2 ≤ n) {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hE : IsElementaryFunction D f m Φ)
    (s : ℂ) (a : Fin n → ℤ) (t : x.K) {τ : x.K} (hτ : τ ≠ 0) (ρ : Fin (n - 1) → x.K) :
    ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := n) (τ • ρ) * dg τ) = ShellIntegrandSubstituted D W s a (t / τ, ρ) * ((D.ψ (-(τ * r0 ρ)) : ℂ) * f τ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases ht : t = 0
  · subst ht
    rw [C0_zero_inv hn1, Matrix.zero_mul, Matrix.zero_mul, zero_div, Af_zero_fst_eq_zero hn1, zero_mul]
    unfold ShellFunction
    rw [if_neg]
    intro h
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact InSh_det h Matrix.det_zero
  · have hM := key_eq hn1 ht hτ (τ • ρ)
    rw [inv_smul_smul₀ hτ] at hM
    have hC : C0 t * ((C0 t)⁻¹ * uR (n := n) (τ • ρ) * dg τ) = uR (τ • ρ) * dg τ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C0 t), Matrix.mul_nonsing_inv _ (C0_unit hn1 ht), Matrix.one_mul]
    unfold ShellFunction ShellIntegrandSubstituted
    rw [hC, hM]
    split_ifs with h
    · rw [Phi_val hn hE hτ, r0_smul, det_Gm hn1,
        cpow_aux (norm_pos_iff.2 (div_ne_zero ht hτ))]
      have e : -((n : ℂ) - (s + ((n : ℂ) - 1) / 2)) = s - ((n : ℂ) - 1) / 2 - 1 := by ring
      simp only at e ⊢
      rw [e]
    · rw [zero_mul]

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
