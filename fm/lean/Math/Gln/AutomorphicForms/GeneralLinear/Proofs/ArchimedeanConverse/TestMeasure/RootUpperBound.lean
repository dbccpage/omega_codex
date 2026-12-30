import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.TorusMove

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.InverseTranspose₂ (inverseTranspose_jFin inverseTranspose_mem_maximalCompact₂)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem split (B : St_base) (u : Pl k) (h' : G k m) (hh : gv u h' = 1) (z : G k (m + 1)) :
    ∃ q', gv u q' = 1 ∧ ∀ A, finitePlaceEmbedding u A * TT h' * z = finitePlaceEmbedding u (A * (wl (m + 1) * gv u z)) * q' := by
  have hc := B.cmp k (m + 1)
  refine ⟨(finitePlaceEmbedding u (wl (m + 1) * gv u z))⁻¹ * (TT h' * z), ?_, fun A => ?_⟩
  · rw [map_mul, map_inv, (hc.jF u _).2.1, map_mul, gv_TT_eq_wl_mul_tinv B.mat, hh, map_one, transposeInverse_one, mul_one, inv_mul_cancel]
  · rw [map_mul, mul_assoc, mul_assoc, mul_inv_mul_cancel_left₂]

theorem dec (B : St_base) (u : Pl k) (h : G k m) : ∃ h', gv u h' = 1 ∧ h = finitePlaceEmbedding u (gv u h) * h' :=
  ⟨(finitePlaceEmbedding u (gv u h))⁻¹ * h, by rw [map_mul, map_inv, ((B.cmp k m).jF u _).2.1, inv_mul_cancel], (mul_inv_mul_cancel_left₂ _ _).symm⟩

theorem norm_eq_one_of_norm_sub_one_lt₈ (hb : AdeleComponentProperties k) (u : Pl k) (x : (u.adicCompletion k)ˣ) (h : ‖x.val - 1‖ < 1) : ‖x.val‖ = 1 ∧ ‖(x⁻¹).val - 1‖ = ‖x.val - 1‖ := by
  have u1 := ((hb.nrm u (x.val - 1)).2.2 1).2
  have u2 := ((hb.nrm u x.val).2.2 (-(x.val - 1))).2
  rw [sub_add_cancel, norm_one] at u1
  rw [show x.val + -(x.val - 1) = 1 by ring, norm_one, norm_neg] at u2
  have h1 : ‖x.val‖ = 1 := by
    refine le_antisymm (u1.trans (max_le h.le le_rfl)) ?_
    rcases le_max_iff.1 u2 with h2 | h2
    · exact h2
    · linarith
  refine ⟨h1, ?_⟩
  have : (x⁻¹).val - 1 = -(x⁻¹).val * (x.val - 1) := by
    rw [neg_mul, mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; ring
  rw [this, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, h1, inv_one, one_mul]

theorem scalar_mem_maximalCompact₂ (B : St_base) (u : Pl k) (x : (u.adicCompletion k)ˣ) (h : ‖x.val - 1‖ < 1) :
    (blockScalarDiagonal n x : GL (Fin n) (u.adicCompletion k)) ∈ KO u n ∧ ∀ a b, ‖((blockScalarDiagonal n x : GL (Fin n) (u.adicCompletion k)).val - 1) a b‖ ≤ ‖x.val - 1‖ := by
  obtain ⟨h1, -⟩ := norm_eq_one_of_norm_sub_one_lt₈ (B.bas k) u x h
  constructor
  · refine ((B.cmp k n).ko u _).2 fun a b => ?_
    by_cases hab : a = b
    · subst hab; simp [blockScalarDiagonal, h1]
    · simp [blockScalarDiagonal, hab]
  · intro a b
    by_cases hab : a = b
    · subst hab; simp [blockScalarDiagonal]
    · simp [blockScalarDiagonal, hab]

theorem rho_mul_diagonal_mul (hm : St_mat) {R : Type} [CommRing R] (y κ : GL (Fin m) R) (t : Fin m → Rˣ) : rho (y * dg t * κ) = rho y * dg (tp t) * rho κ := by
  rw [rho_mul, rho_mul, rho_diagonal hm]

theorem keyB (B : St_base) (hf : ConverseTheoremPreliminaries.St_f1) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M : (Ad k)ˣ} (ε₀ : ℝ) (h0 : 0 < ε₀) (h1 : ε₀ < 1) (hε : ε₀ ≤ ‖pv u M.val‖) (μ : G k (m + 1) →₀ ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → ∀ (h : G k m) y t κ, Uni y → κ ∈ KO u m → gv u h = y * dg t * κ → act μ Λ (TT h) ≠ 0 →
      ∀ i : Fin (m + 1), i.val + 1 < m + 1 → ‖(rt (tp t) i).val‖ ≤ R := by
  choose R hR1 hR2 using fun z : G k (m + 1) => norm_simpleRoot_le_of_ne_zero B hf u ε₀ h0 h1 (wl (m + 1) * gv u z)
  refine ⟨1 + ∑ z ∈ μ.support, R z, by have := Finset.sum_nonneg fun z (_ : z ∈ μ.support) => (hR1 z).le; linarith, fun Λ hT hL h y t κ hy hκ hh ne i hi => ?_⟩
  have hb := B.bas k
  have hc := B.cmp k (m + 1)
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ μ.support, Λ (TT h * z) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ne (Finset.sum_eq_zero fun z hz => by show μ z * Λ (TT h * z) = 0; rw [hcon z hz, mul_zero])
  obtain ⟨h', g1, g2⟩ := dec B u h
  obtain ⟨q', q1, q2⟩ := split B u h' g1 z
  rw [g2, TT_j B.mat (B.cmp k m) hc, q2, hh, rho_mul_diagonal_mul B.mat, mul_assoc, mul_assoc, W1 hb hc B.mat hu hT q' _ _ (rho_uni B.mat y hy).1] at hz'
  have := hR2 z (fun b => Λ (finitePlaceEmbedding u b * q')) (fun y g h => W1 hb hc B.mat hu hT q' y g h) (fun x x1 x2 g => W2 hc hu hL q' q1 g x x1 fun a b => (x2 a b).trans hε)
    (tp t) (rho κ) (rho_mem_maximalCompact B u κ hκ) (right_ne_zero_of_mul hz') i hi
  have h2 : R z ≤ ∑ z ∈ μ.support, R z := Finset.single_le_sum (f := R) (fun z _ => (hR1 z).le) hz
  linarith

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
