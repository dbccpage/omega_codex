import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InfinitesimalEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.FirstRowMatrices

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BruhatSignedSimpleRoot
open GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma mul_longWeyl_apply (M : GL (Fin n) 𝕜) (i j : Fin n) : (M * wl n).val i j = M.val i (Fin.rev j) := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · simp [wl, Matrix.one_apply]
  · intro c _ hc
    have : ¬ Fin.rev c = j := fun e => hc (by rw [← e, Fin.rev_rev])
    simp [wl, Matrix.one_apply, this]
  · simp

lemma val_mul_diagonal_apply (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (a c : Fin n) : (y * dg t).val a c = y.val a c * (t c).val := by
  rw [Units.val_mul]
  show (y.val * diagonal fun i => (t i).val) a c = _
  rw [Matrix.mul_diagonal]

theorem main : ElementaryMatricesGenerateUnipotent → SignedSimpleRootBruhat := by
  intro _ 𝕜 _ n p q y hpq
  have hne : p ≠ q := fun e => by subst e; omega
  have hlt : p < q := Fin.lt_def.mpr (by omega)
  have hrev : Fin.rev q ≠ Fin.rev p := fun e => hne (Fin.rev_injective e).symm
  refine ⟨ex (single p q (y⁻¹).val), fun i => if i = p then -y⁻¹ else if i = q then y else 1, (GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance.uni_ex p q _ hlt).1,
    fun i h1 h2 => by simp [h1, h2], by simp, by simp [hne.symm], ?_⟩
  apply Units.ext
  ext i j
  rw [mul_longWeyl_apply, mul_ex _ _ _ _ hrev, mul_longWeyl_apply, mul_longWeyl_apply, Fin.rev_rev, val_mul_diagonal_apply, val_mul_diagonal_apply, ex_single _ _ _ hne, mul_ex _ _ _ _ hne]
  unfold transpositionMatrix₂
  have hsw : ∀ a b : Fin n, (pm (Equiv.swap p q) : GL (Fin n) 𝕜).val a b = if Equiv.swap p q a = b then 1 else 0 := by
    intro a b
    show (1 : Matrix (Fin n) (Fin n) 𝕜) (Equiv.swap p q a) b = _
    rw [Matrix.one_apply]
  rw [hsw, hsw]
  set k := Fin.rev j with hk
  have hjk : (j = Fin.rev p) ↔ (k = p) := by rw [hk]; constructor
                                             · rintro rfl; exact Fin.rev_rev p
                                             · intro h; rw [← h, Fin.rev_rev]
  simp only [hjk, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have hy : y.val ≠ 0 := y.ne_zero
  by_cases kp : k = p
  · subst kp
    by_cases ip : i = k
    · subst ip
      simp [hne, hne.symm, Equiv.swap_apply_left]
    · by_cases iq : i = q
      · subst iq
        simp [hne, hne.symm, Equiv.swap_apply_right]
      · have h1 : Equiv.swap k q i = i := Equiv.swap_apply_of_ne_of_ne ip iq
        simp [h1, ip, iq, hne, hne.symm, Ne.symm ip, Ne.symm iq]
  · by_cases kq : k = q
    · subst kq
      by_cases ip : i = p
      · subst ip
        simp [hne, hne.symm, Equiv.swap_apply_left, hy]
      · by_cases iq : i = k
        · subst iq
          simp [hne, hne.symm, Equiv.swap_apply_right]
        · have h1 : Equiv.swap p k i = i := Equiv.swap_apply_of_ne_of_ne ip iq
          simp [h1, ip, iq, hne, hne.symm, Ne.symm ip, Ne.symm iq]
    · by_cases ip : i = p
      · subst ip
        simp [kp, kq, Ne.symm kp, Ne.symm kq, Equiv.swap_apply_left]
      · by_cases iq : i = q
        · subst iq
          simp [kp, kq, Ne.symm kp, Ne.symm kq, Equiv.swap_apply_right, hne.symm]
        · have h1 : Equiv.swap p q i = i := Equiv.swap_apply_of_ne_of_ne ip iq
          simp [h1, kp, kq, ip, iq, Ne.symm ip]

end GeneralLinearForms.Proofs₂.BruhatSignedSimpleRoot
