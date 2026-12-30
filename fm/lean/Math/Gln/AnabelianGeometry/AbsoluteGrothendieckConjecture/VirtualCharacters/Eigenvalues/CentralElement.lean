import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Eigenvalues.InverseConjugate

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
open ComplexConjugate

set_option autoImplicit false

theorem root_integral {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w ^ e = 1) : IsIntegral ℤ w :=
  IsIntegral.of_pow he (hw ▸ isIntegral_one)

theorem trace_integral {d e : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (he : 0 < e) (hM : M ^ e = 1) :
    M.trace ∈ integralClosure ℤ ℂ := by
  obtain ⟨S, S', w, h1, h2, hw, hMd⟩ := diag_main d e M he hM
  rw [hMd, trace_conj_diag S S' w h2]
  exact Subalgebra.sum_mem _ fun i _ => (mem_integralClosure_iff _ _).mpr (root_integral he (hw i))

theorem rep_pow_card {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) : ρ g ^ Fintype.card G = 1 := by
  rw [← map_pow, pow_card_eq_one, map_one]

theorem trace_rep_conj {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (x y : G) : (ρ (y⁻¹ * x * y)).trace = (ρ x).trace := by
  rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, Matrix.one_mul]

theorem central_comm {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (h : G) :
    (∑ g, (ρ g⁻¹).trace • ρ g) * ρ h = ρ h * ∑ g, (ρ g⁻¹).trace • ρ g := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun g => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [← map_mul, ← map_mul, show h * (h⁻¹ * g * h) = g * h by group,
    show (h⁻¹ * g * h)⁻¹ = h⁻¹ * g⁻¹ * h by group, trace_rep_conj]

theorem central_trace (hO : IrreducibleCharactersOrthonormal) {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hρ : Irred ρ) :
    (∑ g, (ρ g⁻¹).trace • ρ g).trace = Fintype.card G := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : G → ℂ, ∀ g, χ g = (ρ g).trace := ⟨_, fun _ => rfl⟩
  have hirr : Irr χ := ⟨d, ρ, hρ, hχ⟩
  have hip := hO G χ χ hirr hirr
  rw [if_pos rfl, ip] at hip
  have hc0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hc0, mul_one] at hip
  have hconj : ∀ g, χ g⁻¹ = conj (χ g) := conj_main G χ ⟨d, ρ, hχ⟩
  rw [Matrix.trace_sum, ← hip]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, ← hχ, ← hχ, hconj, mul_comm]

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
