import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistCentralCharacter

section alg
variable {A : Type} [CommRing A]

theorem partialScalar_mul₆ {n : ℕ} (i : ℕ) (s t : Aˣ) : (blockScalarDiagonal i (s * t) : GL (Fin n) A) = blockScalarDiagonal i s * blockScalarDiagonal i t := by
  apply Units.ext
  simp only [blockScalarDiagonal, Units.val_mul, diagonal_mul_diagonal]
  congr 1; funext a; split_ifs <;> simp

theorem dia_one_eq_one {n : ℕ} (i : ℕ) : (blockScalarDiagonal i (1 : Aˣ) : GL (Fin n) A) = 1 := by
  apply Units.ext; simp [blockScalarDiagonal]

theorem coe_dia_eq_diagonal_const {n : ℕ} (t : Aˣ) : ((blockScalarDiagonal n t : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = diagonal fun _ => (t : A) := by
  simp only [blockScalarDiagonal]; congr 1; funext a; exact if_pos a.isLt

theorem scalarMatrix_comm₃ {n : ℕ} (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_dia_eq_diagonal_const]
  ext a b; simp [diagonal_mul, mul_diagonal, mul_comm]

theorem dia_one_det_eq_self (k : GL (Fin 1) A) : blockScalarDiagonal 1 (GeneralLinearGroup.det k) = k := by
  apply Units.ext; ext a b; fin_cases a; fin_cases b; simp [blockScalarDiagonal]

theorem det_dia_one₃ (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext; simp [blockScalarDiagonal]

end alg

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem esymm_zero' (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_single (p : ℂ) : ({p} : Multiset ℂ).esymm 1 = p := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem norm_le_one_of_shift {M : Type} [Monoid M] (ψ : M → ℂ) (C : ℝ) (hC : ∀ g, ‖ψ g‖ ≤ C) (g₀ : M)
    (h0 : ψ g₀ ≠ 0) (y : M) (d : ℂ) (hy : ∀ g, ψ (g * y) = d * ψ g) : ‖d‖ ≤ 1 := by
  have hp : ∀ m : ℕ, ψ (g₀ * y ^ m) = d ^ m * ψ g₀ := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, hy, ih]; ring
  by_contra hd
  have ha : 0 < ‖ψ g₀‖ := norm_pos_iff.mpr h0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖ψ g₀‖) (not_le.mp hd)
  have h1 := hC (g₀ * y ^ m)
  rw [hp, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ ha] at hm; linarith

theorem continuous_dia_det {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (m n : ℕ) :
    Continuous fun g : GL (Fin m) B => (blockScalarDiagonal n (GeneralLinearGroup.det g) : GL (Fin n) B) := by
  have h1 : Continuous fun g : GL (Fin m) B => ((GeneralLinearGroup.det g : Bˣ) : B) := by
    simpa using (Units.continuous_val (M := Matrix (Fin m) (Fin m) B)).matrix_det
  have h2 : Continuous fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B) := by
    have : (fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B)) =
        fun g => ((g⁻¹ : GL (Fin m) B) : Matrix (Fin m) (Fin m) B).det := by
      funext g; rw [← map_inv]; simp
    rw [this]; exact (Units.continuous_coe_inv (M := Matrix (Fin m) (Fin m) B)).matrix_det
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    split_ifs
    · exact h1
    · exact continuous_const
  · show Continuous fun g : GL (Fin m) B => diagonal fun a : Fin n =>
      if a.val < n then (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B) else 1
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    split_ifs
    · exact h2
    · exact continuous_const

end GeneralLinearForms.Proofs₂.TwistCentralCharacter
