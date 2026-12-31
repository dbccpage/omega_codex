import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section gen
variable {K : Type} [Field K] {n : ℕ}

theorem sum_tri {M : Type} [AddCommMonoid M] (g : Tri n → M) : ∑ a : Fin n, ∑ c : Fin n, (if h : a ≤ c then g ⟨(a, c), h⟩ else 0) = ∑ p : Tri n, g p := by
  rw [← Fintype.sum_prod_type' (f := fun a c : Fin n => if h : a ≤ c then g ⟨(a, c), h⟩ else 0)]
  refine (Fintype.sum_of_injective (Subtype.val : Tri n → Fin n × Fin n) Subtype.val_injective g _ (fun x hx => ?_) fun p => ?_).symm
  · rw [dif_neg]; intro h; exact hx ⟨⟨x, h⟩, rfl⟩
  · rw [dif_pos p.2]

theorem tr_tri (b : Tri n → K) (κ : Matrix (Fin n) (Fin n) K) : (tri b * κ).trace = ∑ p : Tri n, b p * κ p.1.2 p.1.1 := by
  rw [← sum_tri]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [tri, of_apply]
  split_ifs <;> simp

theorem det_tri (b : Tri n → K) : (tri b).det = ∏ i, b (dgT i) := by
  rw [Matrix.det_of_isUpperTriangular (M := tri b) (fun i j (h : j < i) => by simp [tri, not_le.2 h])]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [tri, dgT]

theorem prod_diag {M : Type} [CommMonoid M] (D : Tri n → M) : ∏ p : Tri n, (if p.1.1 = p.1.2 then D p else 1) = ∏ i, D (dgT i) := by
  refine (Fintype.prod_of_injective (dgT : Fin n → Tri n) (fun i j h => by simpa [dgT] using congrArg (fun p : Tri n => p.1.1) h) _ _ (fun p hp => ?_) fun i => ?_).symm
  · rw [if_neg]; intro h; refine hp ⟨p.1.1, Subtype.ext (Prod.ext rfl ?_)⟩; exact h
  · simp [dgT]

theorem tri_fac (b : Tri n → K) (h : ∀ i, b (dgT i) ≠ 0) : ∃ y : GL (Fin n) K, Uni y ∧ (y * dg fun i => Units.mk0 _ (h i)).val = tri b := by
  have hd : (tri b).det ≠ 0 := by rw [det_tri]; exact Finset.prod_ne_zero_iff.2 fun i _ => h i
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (tri b) hd * (dg fun i => Units.mk0 _ (h i))⁻¹, fun a c hac => ?_, ?_⟩
  · have e : ((dg fun i => Units.mk0 _ (h i))⁻¹ : GL (Fin n) K).val = diagonal fun i => (b (dgT i))⁻¹ := by
      show (diagonal fun i => (((Units.mk0 _ (h i))⁻¹ : Kˣ) : K)) = _
      congr 1
    rw [Units.val_mul, e, mul_diagonal]
    show tri b a c * _ = _
    by_cases e' : a = c
    · subst e'
      have := h a
      simp only [dgT] at this
      simp [tri, dgT, this]
    · have : ¬ a ≤ c := fun h' => e' (le_antisymm h' hac)
      simp [tri, this, e']
  · rw [inv_mul_cancel_right]; rfl

end gen

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
