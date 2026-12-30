import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightedWhittakerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {n : ℕ} {μ : Measure ℝ}

theorem bn_one_of_uk {o : GL (Fin n) ℝ} (h : IsUnitaryGL o) : HasEntriesBoundedBy 1 o := by
  have h1 : o.val * o.valᵀ = 1 := by simpa [IsUnitaryGL, conjTranspose_eq_transpose_of_trivial] using h
  have hinv : o.inv = o.valᵀ := by
    calc o.inv = o.inv * (o.val * o.valᵀ) := by rw [h1, mul_one]
      _ = o.valᵀ := by rw [← mul_assoc, o.inv_val, one_mul]
  have ent : ∀ a b, ‖o.val a b‖ ≤ 1 := by
    intro a b
    have := congrFun (congrFun h1 a) a
    have h2 : ∑ k, o.val a k ^ 2 = 1 := by simpa [Matrix.mul_apply, sq] using this
    have h3 : o.val a b ^ 2 ≤ ∑ k, o.val a k ^ 2 :=
      Finset.single_le_sum (f := fun k => o.val a k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ b)
    rw [h2] at h3
    rw [Real.norm_eq_abs]; exact (sq_le_one_iff_abs_le_one _).mp h3
  exact fun a b => ⟨ent a b, by rw [hinv]; exact ent b a⟩

theorem unitary_one_gl_real : IsUnitaryGL (1 : GL (Fin n) ℝ) := by unfold IsUnitaryGL; simp

theorem norm_addChar_real_eq_one (x : ℝ) : ‖ek x‖ = 1 := by
  rw [ek, Complex.norm_exp]; simp

theorem ctk (hl : IsLam (n := n) μ (1 : ℝ) (lam μ 1)) (lst : JacquetFunctionals.ExponentListShiftRules) (L : List CharacterEntry) : Ctk (NormalisedPrincipalSeries L) (lam (n := n) μ (1 : ℝ) L) := by
  obtain ⟨N, C, h⟩ := hl.cts L 0
  refine ⟨N, C, fun φ hφ B hB => ?_⟩
  have e : NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L :=
    (lst n L 0 0 0 0).2.2.2.2.2.2 ℝ (auxiliaryItem₄ L (0 : Fin n → ℂ)) (fun i hi => by
      have := (lst n L 0 0 0 0).2.1 ⟨i, hi⟩
      simpa using this)
  have := h 0 (by simp) φ (by rw [e]; exact hφ) B hB
  rwa [← hl.nrm L] at this

theorem mat (t : Fin n → ℝˣ) (i : Fin n) (h : i.val + 1 < n) :
    (dg t)⁻¹.val * single i ⟨i.val + 1, h⟩ (rt t i).val * (dg t).val = single i ⟨i.val + 1, h⟩ (1 : ℝ) := by
  have e1 : (dg t)⁻¹.val = diagonal fun j => ((t j)⁻¹ : ℝˣ).val := rfl
  have e2 : (dg t).val = diagonal fun j => (t j).val := rfl
  rw [e1, e2]
  ext a b
  rw [mul_diagonal, diagonal_mul, single_apply, single_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    simp [rt, h]
  · simp

def kp : ℂ := 2 * Real.pi * I * dd ℝ

theorem norm_kp_pos : 0 < ‖kp‖ := by
  have : dd ℝ = 1 := by simp [dd]
  rw [kp, this]; simp [Real.pi_pos.ne', Real.pi_pos]

theorem key (hl : IsLam (n := n) μ (1 : ℝ) (lam μ 1)) (lst : JacquetFunctionals.ExponentListShiftRules) (k1b : JacquetFunctionals.LieDerivativeRules) (k1d : JacquetFunctionals.InducedSpaceStability) (htyp : JacquetFunctionals.WhittakerTypeLieAction)
    (L : List CharacterEntry) (F : GL (Fin n) ℝ → ℂ) (hF : F ∈ NormalisedPrincipalSeries L) (t : Fin n → ℝˣ) (i : Fin n) (h : i.val + 1 < n) :
    Wf μ 1 L (li (single i ⟨i.val + 1, h⟩ 1) F) (dg t) = kp * ((rt t i).val : ℝ) * Wf μ 1 L F (dg t) := by
  have hT : TpL 1 (NormalisedPrincipalSeries L) (lam (n := n) μ (1 : ℝ) L) := (htyp ℝ n 1 L _ (ctk hl lst L)).1 (hl.typ L)
  have hm : (fun x => F (x * dg t)) ∈ NormalisedPrincipalSeries L := (k1d ℝ n L F F hF hF).2.2.2.2 _
  have := hT _ hm i ⟨i.val + 1, h⟩ (rt t i).val (by simp [Fin.lt_def])
  have e : li (single i ⟨i.val + 1, h⟩ (rt t i).val) (fun x => F (x * dg t)) = fun x => li (single i ⟨i.val + 1, h⟩ 1) F (x * dg t) := by
    funext x
    rw [(k1b ℝ n F F hF.1 hF.1 _).2.1 (dg t) x, mat]
  rw [e] at this
  simpa [Wf, kp] using this

theorem wf_y (hl : IsLam (n := n) μ (1 : ℝ) (lam μ 1)) (k1d : JacquetFunctionals.InducedSpaceStability) (L : List CharacterEntry) (F : GL (Fin n) ℝ → ℂ) (hF : F ∈ NormalisedPrincipalSeries L)
    (y g : GL (Fin n) ℝ) (hy : Uni y) : ‖Wf μ 1 L F (y * g)‖ = ‖Wf μ 1 L F g‖ := by
  have hm : (fun x => F (x * g)) ∈ NormalisedPrincipalSeries L := (k1d ℝ n L F F hF hF).2.2.2.2 _
  have := hl.typ L _ hm y hy
  have e : Wf μ 1 L F (y * g) = lam μ 1 L (fun x => (fun x => F (x * g)) (x * y)) := by
    simp only [Wf, mul_assoc]
  rw [e, this, norm_mul, norm_addChar_real_eq_one, one_mul]; rfl

end GeneralLinearForms.Proofs₂.WeightedWhittakerBound
