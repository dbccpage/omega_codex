import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] [DecidableEq ι] {m : WithTop ℕ∞}
  (A : E → Matrix ι ι ℝ) (h : ∀ i j, ContDiff ℝ m fun x => A x i j)
include h

theorem contDiff_det_matrix_family : ContDiff ℝ m fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_adjugate_apply₂ (p q : ι) : ContDiff ℝ m fun x => (A x).adjugate p q := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_matrix_family _ fun i j => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact h i j

theorem contDiffOn_inv_apply_of_det_ne_zero (s : Set E) (hs : ∀ x ∈ s, (A x).det ≠ 0) (p q : ι) : ContDiffOn ℝ m (fun x => (A x)⁻¹ p q) s := by
  have : (fun x => (A x)⁻¹ p q) = fun x => ((A x).det)⁻¹ * (A x).adjugate p q := by
    funext x; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact ((contDiff_det_matrix_family A h).contDiffOn.inv hs).mul (contDiff_adjugate_apply₂ A h p q).contDiffOn
end

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → BigCellOpenSmoothComponents := by
  intro hM hW n
  have hw : (wl n : GL (Fin n) ℝ) * wl n = 1 := (hW ℝ n).2.2.1
  let Mf : Mx n ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => (wl n : GL (Fin n) ℝ).val * of x
  have hMf : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => Mf x i j := fun i j => by
    have : (fun x => Mf x i j) = fun x : Mx n ℝ => x (Fin.rev i) j := by funext x; exact wl_mul_apply₂ _ i j
    rw [this]; exact contDiff_apply_apply ℝ ℝ (Fin.rev i) j
  have hsb : ∀ (a : Fin n) (i j : IndicesUpTo a), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => sb a (Mf x) i j :=
    fun a i j => hMf i.1 j.1
  let O : Set (Mx n ℝ) := {x | HasNonzeroMinors (Mf x)}
  have hRm : ∀ a i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => MinorInverseRowMatrix (Mf x) a i) O := by
    intro a i
    by_cases h : i ≤ a
    · have : (fun x => MinorInverseRowMatrix (Mf x) a i) = fun x => (sb a (Mf x))⁻¹ ⟨a, le_rfl⟩ ⟨i, h⟩ := by funext x; simp [MinorInverseRowMatrix, h]
      rw [this]; exact contDiffOn_inv_apply_of_det_ne_zero _ (hsb a) O (fun x hx => hx a) _ _
    · have : (fun x => MinorInverseRowMatrix (Mf x) a i) = fun _ => (0 : ℝ) := by funext x; simp [MinorInverseRowMatrix, h]
      rw [this]; exact contDiffOn_const
  refine ⟨O, fun x i => (MinorInverseRowMatrix (Mf x) (Fin.rev i) (Fin.rev i))⁻¹, fun x => of.symm (MinorInverseRowMatrix (Mf x) * Mf x), ?_, ?_, ?_, ?_, ?_⟩
  · have : O = ⋂ a : Fin n, {x | (sb a (Mf x)).det ≠ 0} := by ext x; simp [O, HasNonzeroMinors]
    rw [this]
    exact isOpen_iInter_of_finite fun a => isOpen_ne_fun (contDiff_det_matrix_family _ (hsb a)).continuous continuous_const
  · refine contDiffOn_pi.2 fun i => (hRm _ _).inv fun x hx => ?_
    obtain ⟨y, z, t, _, _, _, _, h⟩ := exist hw (of x) hx
    exact right_ne_zero_of_mul_eq_one (h i)
  · refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    show ContDiffOn ℝ _ (fun x => (MinorInverseRowMatrix (Mf x) * Mf x) a b) O
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun i _ => (hRm a i).mul (hMf i b).contDiffOn
  · intro x hx
    obtain ⟨y, z, t, hy, hz, e, _, _⟩ := exist hw (of x) hx
    exact ⟨y, z, t, hy, hz, e⟩
  · intro y z t hy hz
    have hO : HasNonzeroMinors ((wl n : GL (Fin n) ℝ).val * (y * dg t * wl n * z).val) := hasNonzeroMinors_wl_mul_bruhat_product hy hz
    obtain ⟨y', z', t', hy', hz', e, e1, e2⟩ := exist hw _ hO
    obtain ⟨rfl, rfl⟩ := uniq (hM ℝ n) hw hy hy' hz hz' (Units.ext e)
    refine ⟨hO, funext fun i => ?_, e1.symm⟩
    exact (eq_inv_of_mul_eq_one_left (e2 i)).symm

end GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
