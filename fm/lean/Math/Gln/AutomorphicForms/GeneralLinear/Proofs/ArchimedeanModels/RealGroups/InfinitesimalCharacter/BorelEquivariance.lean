import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.TorusAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.RankOne

open Filter Complex Matrix MeasureTheory RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesInfinitesimalCharacter₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SymmetricFunctions

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev J (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := MonoidHom.id (GL (Fin n) 𝕜)

def Eqv (χ : (Fin n → 𝕜ˣ) → ℂ) (H : GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜), Uni y → H (y * dg t * g) = χ t * H g

variable {χ : (Fin n → 𝕜ˣ) → ℂ} {H : GL (Fin n) 𝕜 → ℂ}

theorem eq_lie (h : Eqv χ H) (X : Matrix (Fin n) (Fin n) 𝕜) : Eqv χ (lie (J n 𝕜) X H) := by
  intro y t g hy
  unfold lie
  simp only [MonoidHom.id_apply]
  rw [← deriv_const_mul_field]
  congr 1; funext s
  rw [mul_assoc, h _ _ _ hy]

theorem equivariant_complexField (h : Eqv χ H) (a b : Fin n) : Eqv χ (elementaryLieDerivative (J n 𝕜) a b H) := by
  intro y t g hy
  unfold elementaryLieDerivative
  rw [eq_lie h _ y t g hy, eq_lie h _ y t g hy]; ring

theorem eq_op (h : Eqv χ H) (a b : Fin n) (p : Prop) [Decidable p] (c : ℂ) :
    Eqv χ (fun y => elementaryLieDerivative (J n 𝕜) a b H y + if p then c * H y else 0) := by
  intro y t g hy
  simp only
  rw [equivariant_complexField h a b y t g hy, h y t g hy]
  split_ifs <;> ring

theorem diagonalUnit_one₅ : dg (1 : Fin n → 𝕜ˣ) = 1 := by
  apply Units.ext; simp [dg]

theorem uni_one : Uni (1 : GL (Fin n) 𝕜) := by
  intro a b _; simp [Matrix.one_apply]

theorem lie_up (h : Eqv χ H) {a b : Fin n} (hab : a < b) (c : 𝕜) : lie (J n 𝕜) (single a b c) H 1 = 0 := by
  unfold lie
  simp only [MonoidHom.id_apply, one_mul]
  have : (fun s : ℝ => H (Matrix.isUnit_exp ((s : 𝕜) • single a b c)).unit) = fun _ => χ 1 * H 1 := by
    funext s
    refine (fun hU => by rw [← h _ 1 1 hU, diagonalUnit_one₅, mul_one, mul_one]) ?_
    intro a' b' hb
    show NormedSpace.exp ((s : 𝕜) • single a b c) a' b' = _
    rw [GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral.exp_sq0 _ (by
      rw [Matrix.smul_single, Matrix.single_mul_single_of_ne _ _ _ _ hab.ne'])]
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_single, Matrix.single_apply]
    have hn : ¬(a = a' ∧ b = b') := by rintro ⟨rfl, rfl⟩; exact absurd hab (not_lt.2 hb)
    simp [hn]
  rw [this, deriv_const]

theorem complexField_upper_apply_one_eq_zero (h : Eqv χ H) {a b : Fin n} (hab : a < b) : elementaryLieDerivative (J n 𝕜) a b H 1 = 0 := by
  unfold elementaryLieDerivative; rw [lie_up h hab, lie_up h hab]; simp

theorem exists_exp_single_eq_diagonalUnit (a : Fin n) (c : 𝕜) : ∃ τ : 𝕜ˣ, (Matrix.isUnit_exp (single a a c)).unit = dg (Function.update 1 a τ) := by
  refine ⟨(NormedSpace.isUnit_exp c).unit, Units.ext ?_⟩
  show NormedSpace.exp (single a a c) = diagonal _
  rw [← Matrix.diagonal_single, Matrix.exp_diagonal]
  congr 1; funext i
  rw [Pi.coe_exp]
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

theorem dt_dg_update_one (a : Fin n) (τ : 𝕜ˣ) : dt (dg (Function.update 1 a τ)) = τ := by
  apply Units.ext
  show (diagonal fun i => ((Function.update (1 : Fin n → 𝕜ˣ) a τ i : 𝕜ˣ) : 𝕜)).det = _
  rw [Matrix.det_diagonal, Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem lie_diagonal_single_apply_one (h : Eqv χ H) (a : Fin n) (x : CharacterEntry) (hχ : ∀ τ, χ (Function.update 1 a τ) = ch x τ) (c : 𝕜) :
    lie (J n 𝕜) (single a a c) H 1 = lie (J n 𝕜) (single a a c) (fun g => ch x (dt g)) 1 * H 1 := by
  unfold lie
  simp only [MonoidHom.id_apply, one_mul]
  rw [← deriv_mul_const_field]
  congr 1; funext s
  obtain ⟨τ, hτ⟩ := exists_exp_single_eq_diagonalUnit a ((s : 𝕜) * c)
  have e : (Matrix.isUnit_exp ((s : 𝕜) • single a a c)).unit = dg (Function.update 1 a τ) := by
    rw [← hτ]; apply Units.ext
    show NormedSpace.exp _ = NormedSpace.exp _
    rw [Matrix.smul_single, smul_eq_mul]
  rw [e, dt_dg_update_one, ← hχ]
  have := h 1 (Function.update 1 a τ) 1 uni_one
  rwa [one_mul, mul_one] at this

theorem complexField_diagonal_apply_one (hch : DetCharacterShiftsDiagonalOperators) (h : Eqv χ H) (a : Fin n) (x : CharacterEntry) (hχ : ∀ τ, χ (Function.update 1 a τ) = ch x τ) :
    elementaryLieDerivative (J n 𝕜) a a H 1 = rA 𝕜 x * H 1 := by
  have R := GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜
  have h1 := (hch 𝕜 n x).2 (fun _ => 1) (fun g => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩) a a 1
  have h0 : elementaryLieDerivative (J n 𝕜) a a (fun _ => (1 : ℂ)) 1 = 0 := by simp [elementaryLieDerivative, lie]
  have hd : dt (1 : GL (Fin n) 𝕜) = 1 := by apply Units.ext; simp [dt]
  rw [h0, hd, (R.2.2.2.1 x).2.1] at h1
  simp only [mul_one, if_true, zero_add, one_mul] at h1
  rw [← h1]
  unfold elementaryLieDerivative
  rw [lie_diagonal_single_apply_one h a x hχ, lie_diagonal_single_apply_one h a x hχ]; ring

end GeneralLinearForms.Proofs₂.PrincipalSeriesInfinitesimalCharacter₂
