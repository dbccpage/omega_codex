import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {n : ℕ}

theorem inv_eq {x : GL (Fin n) ℝ} (h : transposeInverse₃ x = x) : x.inv = x.valᵀ := by
  have h1 : x.invᵀ = x.val := congrArg Units.val h
  rw [← h1, transpose_transpose]

theorem col_sum {x : GL (Fin n) ℝ} (h : transposeInverse₃ x = x) (b : Fin n) : ∑ k, x.val k b ^ 2 = 1 := by
  have := congrFun (congrFun x.inv_val b) b
  rw [inv_eq h] at this
  simpa [Matrix.mul_apply, one_apply, sq] using this

theorem entry_le {x : GL (Fin n) ℝ} (h : transposeInverse₃ x = x) (a b : Fin n) : ‖x.val a b‖ ≤ 1 := by
  have h1 : x.val a b ^ 2 ≤ ∑ k, x.val k b ^ 2 :=
    Finset.single_le_sum (f := fun k => x.val k b ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ a)
  rw [col_sum h b] at h1
  rw [Real.norm_eq_abs]
  exact (sq_le_one_iff_abs_le_one _).mp h1

theorem bn1 {x : GL (Fin n) ℝ} (h : transposeInverse₃ x = x) : HasEntriesBoundedBy 1 x := fun a b =>
  ⟨entry_le h a b, by rw [inv_eq h]; exact entry_le h b a⟩

theorem cpt : IsCompact {x : GL (Fin n) ℝ | transposeInverse₃ x = x} := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := {A | Aᵀ * A = 1}
  have hKc : IsClosed K := isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hKs : K ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    let x : GL (Fin n) ℝ := ⟨A, Aᵀ, mul_eq_one_comm.mp hA, hA⟩
    have hx : transposeInverse₃ x = x := Units.ext (transpose_transpose A)
    have := entry_le hx i j
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp this
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKc hKs
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : K → GL (Fin n) ℝ := fun A => ⟨A.1, A.1ᵀ, mul_eq_one_comm.mp A.2, A.2⟩
  have hφ : Continuous φ :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩
  convert isCompact_range hφ using 1
  ext x
  constructor
  · intro hx
    refine ⟨⟨x.val, ?_⟩, Units.ext rfl⟩
    show x.valᵀ * x.val = 1
    rw [← inv_eq hx]; exact x.inv_val
  · rintro ⟨A, rfl⟩
    exact Units.ext (transpose_transpose A.1)

theorem uni_inv' {y : GL (Fin n) ℝ} (hy : Uni y) : Uni y⁻¹ := by
  have hb : y.val.BlockTriangular id := fun i j hji => by
    exact (hy i j hji.le).trans (if_neg (ne_of_gt hji))
  letI := y.invertible
  have hbi : (y.val⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hb
  have hv : y.inv = y.val⁻¹ := coe_units_inv y
  have hd : ∀ j, y.inv j j = 1 := by
    intro j
    have h1 := congrFun (congrFun y.inv_val j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
    · rw [hy j j le_rfl, if_pos rfl, mul_one, one_apply_eq] at h1; exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hv, hbi hk, zero_mul]
      · rw [hb hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  intro a b hba
  rcases hba.lt_or_eq with h | h
  · rw [if_neg h.ne']; show y.inv a b = 0; rw [hv]; exact hbi h
  · subst h; rw [if_pos rfl]; exact hd b

theorem diag_mul (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (hy : Uni y) (j : Fin n) : (y * dg t).val j j = t j := by
  rw [Units.val_mul]; show (y.val * diagonal fun i => (t i : ℝ)) j j = _
  rw [mul_diagonal, hy j j le_rfl, if_pos rfl, one_mul]

theorem diag_inv (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (hy : Uni y) (j : Fin n) :
    ((y * dg t)⁻¹).val j j = ((t j)⁻¹ : ℝˣ) := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  show (diagonal (fun i => ((t i)⁻¹ : ℝˣ).val) * (y⁻¹).val) j j = _
  rw [diagonal_mul, uni_inv' hy j j le_rfl, if_pos rfl, mul_one]

theorem tr_le (g x : GL (Fin n) ℝ) (C : ℝ) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (j : Fin n) :
    ‖(g * x).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖g.val j k * x.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hx k j)).trans (hg j k)
    _ = n * C := by simp

theorem tr_le' (x g : GL (Fin n) ℝ) (C : ℝ) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (j : Fin n) :
    ‖(x * g).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖x.val j k * g.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx j k)).trans (hg k j)
    _ = n * C := by simp

theorem bound (g y x : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (C : ℝ) (hg : HasEntriesBoundedBy C g) (hy : Uni y) (hx : transposeInverse₃ x = x)
    (he : g = y * dg t * x) (j : Fin n) : max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C := by
  have h1 : g * x⁻¹ = y * dg t := by rw [he]; group
  have h2 : x * g⁻¹ = (y * dg t)⁻¹ := by rw [he]; group
  have hx1 := bn1 hx
  refine max_le ?_ ?_
  · have := tr_le g x⁻¹ C (fun a b => (hg a b).1) (fun a b => (hx1 a b).2) j
    rwa [h1, diag_mul y t hy] at this
  · have := tr_le' x g⁻¹ C (fun a b => (hx1 a b).1) (fun a b => (hg a b).2) j
    rwa [h2, diag_inv y t hy, Units.val_inv_eq_inv_val, norm_inv] at this

end GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
