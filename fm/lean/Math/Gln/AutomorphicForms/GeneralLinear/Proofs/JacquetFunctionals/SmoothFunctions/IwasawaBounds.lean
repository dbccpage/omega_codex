import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothIwasawaBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem inv_eq {x : GL (Fin n) 𝕜} (h : IsUnitaryGL x) : (x⁻¹).val = x.valᴴ := Units.inv_eq_of_mul_eq_one_right h

theorem entry_le {x : GL (Fin n) 𝕜} (h : IsUnitaryGL x) (a b : Fin n) : ‖x.val a b‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact h)) a b

theorem bn1 {x : GL (Fin n) 𝕜} (h : IsUnitaryGL x) : HasEntriesBoundedBy 1 x := fun a b =>
  ⟨entry_le h a b, by
    show ‖(x⁻¹).val a b‖ ≤ 1
    rw [inv_eq h, Matrix.conjTranspose_apply, norm_star]; exact entry_le h b a⟩

theorem unitary_inv₂ {x : GL (Fin n) 𝕜} (h : IsUnitaryGL x) : IsUnitaryGL x⁻¹ := by
  unfold IsUnitaryGL
  rw [inv_eq h, Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp h

theorem unitary_mul {x y : GL (Fin n) 𝕜} (hx : IsUnitaryGL x) (hy : IsUnitaryGL y) : IsUnitaryGL (x * y) := by
  unfold IsUnitaryGL at *
  rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y.val, hy, Matrix.one_mul, hx]

theorem cpt : IsCompact {x : GL (Fin n) 𝕜 | IsUnitaryGL x} := by
  let K : Set (Matrix (Fin n) (Fin n) 𝕜) := {A | A * Aᴴ = 1}
  have hKc : IsClosed K := isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  have hKs : K ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : 𝕜) 1 := by
    intro A hA i _ j _
    let x : GL (Fin n) 𝕜 := ⟨A, Aᴴ, hA, mul_eq_one_comm.mp hA⟩
    have hx : IsUnitaryGL x := hA
    have := entry_le hx i j
    simpa using this
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : 𝕜) 1).of_isClosed_subset hKc hKs
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : K → GL (Fin n) 𝕜 := fun A => ⟨A.1, A.1ᴴ, A.2, mul_eq_one_comm.mp A.2⟩
  have hφ : Continuous φ :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_conjTranspose⟩
  convert isCompact_range hφ using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val, hx⟩, Units.ext rfl⟩
  · rintro ⟨A, rfl⟩
    exact A.2

theorem uni_inv' {y : GL (Fin n) 𝕜} (hy : Uni y) : Uni y⁻¹ := by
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

theorem diag_mul (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) (j : Fin n) : (y * dg t).val j j = t j := by
  rw [Units.val_mul]; show (y.val * diagonal fun i => (t i : 𝕜)) j j = _
  rw [mul_diagonal, hy j j le_rfl, if_pos rfl, one_mul]

theorem diag_inv (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (hy : Uni y) (j : Fin n) :
    ((y * dg t)⁻¹).val j j = ((t j)⁻¹ : 𝕜ˣ) := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  show (diagonal (fun i => ((t i)⁻¹ : 𝕜ˣ).val) * (y⁻¹).val) j j = _
  rw [diagonal_mul, uni_inv' hy j j le_rfl, if_pos rfl, mul_one]

theorem tr_le (g x : GL (Fin n) 𝕜) (C : ℝ) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (j : Fin n) :
    ‖(g * x).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖g.val j k * x.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hx k j)).trans (hg j k)
    _ = n * C := by simp

theorem tr_le' (x g : GL (Fin n) 𝕜) (C : ℝ) (hx : ∀ a b, ‖x.val a b‖ ≤ 1) (hg : ∀ a b, ‖g.val a b‖ ≤ C) (j : Fin n) :
    ‖(x * g).val j j‖ ≤ n * C := by
  rw [Units.val_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖x.val j k * g.val k j‖ ≤ ∑ _k : Fin n, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx j k)).trans (hg k j)
    _ = n * C := by simp

theorem bound (g y x : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (C : ℝ) (hg : HasEntriesBoundedBy C g) (hy : Uni y) (hx : IsUnitaryGL x)
    (he : g = y * dg t * x) (j : Fin n) : max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ n * C := by
  have h1 : g * x⁻¹ = y * dg t := by rw [he]; group
  have h2 : x * g⁻¹ = (y * dg t)⁻¹ := by rw [he]; group
  have hx1 := bn1 hx
  refine max_le ?_ ?_
  · have := tr_le g x⁻¹ C (fun a b => (hg a b).1) (fun a b => (hx1 a b).2) j
    rwa [h1, diag_mul y t hy] at this
  · have := tr_le' x g⁻¹ C (fun a b => (hx1 a b).1) (fun a b => (hg a b).2) j
    rwa [h2, diag_inv y t hy, Units.val_inv_eq_inv_val, norm_inv] at this

theorem main : ArchimedeanWhittakerIntegrals.IwasawaDecompositionExists → St_k2 := by
  intro hiw 𝕜 _ n
  refine ⟨cpt, fun x y hx hy => ⟨bn1 hx, unitary_inv₂ hx, unitary_mul hx hy⟩, fun g C hg => ?_⟩
  obtain ⟨y, t, o, hy, ho, he⟩ := hiw 𝕜 n g
  exact ⟨y, t, o, hy, ho, he, bound g y o t C hg hy ho he⟩

end GeneralLinearForms.Proofs₂.SmoothIwasawaBounds
