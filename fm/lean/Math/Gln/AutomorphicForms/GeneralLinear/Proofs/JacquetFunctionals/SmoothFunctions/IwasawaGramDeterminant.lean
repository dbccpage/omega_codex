import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.BlockDecomposition.GramMatrix
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaGramDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def LowerRowsGramDet (k : ℕ) (x : Fin n → Fin n → 𝕜) : ℝ :=
  RCLike.re ((Matrix.of x * (Matrix.of x).conjTranspose).submatrix (Subtype.val : {a : Fin n // k ≤ a.val} → Fin n) Subtype.val).det

theorem D_eq (k : ℕ) (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (hy : Uni y) (ho : IsUnitaryGL o) :
    LowerRowsGramDet k (y * dg t * o).val = ∏ a : {a : Fin n // k ≤ a.val}, ‖(t a.1).val‖ ^ 2 := by
  have := BlockGramMatrix.main 𝕜 n y t o k hy ho
  unfold LowerRowsGramDet
  erw [this]
  exact RCLike.ofReal_re _

theorem exists_iwasawa_unipotent_diagonal_unitary (k2 : St_k2) (g : GL (Fin n) 𝕜) : ∃ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜), Uni y ∧ IsUnitaryGL o ∧ g = y * dg t * o := by
  have hBn : HasEntriesBoundedBy (∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) g := by
    intro a b
    have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩
  obtain ⟨y, t, o, hy, ho, hg, _⟩ := (k2 𝕜 n).2.2 g _ hBn
  exact ⟨y, t, o, hy, ho, hg⟩

theorem D_pos (k2 : St_k2) (k : ℕ) (g : GL (Fin n) 𝕜) : 0 < LowerRowsGramDet k g.val := by
  obtain ⟨y, t, o, hy, ho, rfl⟩ := exists_iwasawa_unipotent_diagonal_unitary k2 g
  rw [D_eq k y t o hy ho]
  exact Finset.prod_pos fun a _ => pow_pos (norm_pos_iff.2 (t a.1).ne_zero) 2

theorem contDiff_gramDeterminant (k : ℕ) : ContDiff ℝ ∞ (LowerRowsGramDet (𝕜 := 𝕜) (n := n) k) := by
  unfold LowerRowsGramDet
  refine (ContinuousLinearMap.contDiff (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)).comp ?_
  simp only [Matrix.det_apply', Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContDiff.sum fun c _ => ?_)
  exact (contDiff_apply_apply ℝ 𝕜 _ c).mul ((RCLike.conjCLE (K := 𝕜)).contDiff.comp (contDiff_apply_apply ℝ 𝕜 _ c))

theorem prod_step (F : Fin n → ℝ) (i : Fin n) :
    ∏ a : {a : Fin n // i.val ≤ a.val}, F a.1 = F i * ∏ a : {a : Fin n // i.val + 1 ≤ a.val}, F a.1 := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun a : Fin n => i.val ≤ a.val) (by simp) F,
    ← Finset.prod_subtype (Finset.univ.filter fun a : Fin n => i.val + 1 ≤ a.val) (by simp) F]
  have : (Finset.univ.filter fun a : Fin n => i.val ≤ a.val) = insert i (Finset.univ.filter fun a : Fin n => i.val + 1 ≤ a.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.prod_insert (by simp)]

theorem main : St_k1 → St_k2 → IwasawaModuliSmoothLog := by
  intro _ k2 𝕜 _ n
  refine ⟨fun g i => √(LowerRowsGramDet i.val g.val / LowerRowsGramDet (i.val + 1) g.val), fun g i => Real.sqrt_pos.2 (div_pos (D_pos k2 _ g) (D_pos k2 _ g)), fun i => ?_, ?_⟩
  · refine smooth_of_contDiffOn (Ψ := fun x => (((Real.log (LowerRowsGramDet i.val x) - Real.log (LowerRowsGramDet (i.val + 1) x)) / 2 : ℝ) : ℂ)) (fun g => ?_) ?_
    · rw [Real.log_sqrt (div_pos (D_pos k2 _ g) (D_pos k2 _ g)).le, Real.log_div (D_pos k2 _ g).ne' (D_pos k2 _ g).ne']
      rfl
    · have hne : ∀ k : ℕ, ∀ x ∈ U n 𝕜, LowerRowsGramDet k x ≠ 0 := by
        intro k x hx
        obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hx
        exact (D_pos k2 k g).ne'
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
      exact (((contDiff_gramDeterminant _).contDiffOn.log (hne _)).sub ((contDiff_gramDeterminant _).contDiffOn.log (hne _))).div_const 2
  · intro y t o hy ho i
    show √(_ / _) = _
    rw [D_eq _ y t o hy ho, D_eq _ y t o hy ho, prod_step (fun a => ‖(t a).val‖ ^ 2) i, mul_div_assoc, div_self, mul_one, Real.sqrt_sq (norm_nonneg _)]
    exact (Finset.prod_pos fun a _ => pow_pos (norm_pos_iff.2 (t a.1).ne_zero) 2).ne'

end GeneralLinearForms.Proofs₂.IwasawaGramDeterminant
