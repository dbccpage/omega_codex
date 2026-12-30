import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.BlockUnipotents
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.AveragingRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

def tau (i : ℕ) (hi : i ≤ n) (p : Blk n (n - i)) : Blk n i :=
  ⟨(Fin.rev p.1.2, Fin.rev p.1.1), by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := p
    show (Fin.rev b).val < i ∧ i ≤ (Fin.rev a).val
    dsimp only at h1 h2
    have := a.isLt
    have := b.isLt
    simp only [Fin.val_rev]
    omega⟩

theorem tau_inj (i : ℕ) (hi : i ≤ n) : Function.Injective (tau (n := n) i hi) := by
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
  simp only [tau, Subtype.mk.injEq, Prod.mk.injEq, Fin.rev_inj] at e
  obtain ⟨rfl, rfl⟩ := e
  rfl

theorem tinv_uni_eq_wl_mul_uni_mul_wl {A : Type} [CommRing A] (i : ℕ) (hi : i ≤ n) (x : Blk n i → A) :
    transposeInverse₃ (uni x) = wl n * uni (fun p : Blk n (n - i) => - x (tau i hi p)) * wl n := by
  apply Units.ext
  ext a b
  simp only [transposeInverse₃, uni, wl, Units.val_mul, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.revPerm_apply, Equiv.refl_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · simp only [Fin.rev_rev, if_true]
    simp only [blk, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Fin.rev_inj, tau]
    by_cases hab : a = b
    · subst hab
      have := a.isLt
      rw [dif_neg (fun h => by omega), dif_neg (fun h => by omega)]
      simp
    · rw [if_neg (Ne.symm hab), if_neg hab, zero_add]
      have := a.isLt
      have := b.isLt
      by_cases h1 : b.val < i ∧ i ≤ a.val
      · rw [dif_pos h1, dif_pos (by simp only [Fin.val_rev]; omega), zero_sub, neg_inj]
        exact congrArg x (Subtype.ext (by simp))
      · rw [dif_neg h1, dif_neg (by simp only [Fin.val_rev]; omega), sub_zero]
  · intro c _ hc
    rw [if_neg (fun h => hc (by rw [← h, Fin.rev_rev]))]
  · simp

end GeneralLinearForms.GodementJacquet.CuspidalInverseTranspose
