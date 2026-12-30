import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem det_tri_of {R : Type} [CommRing R] {ι α : Type} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (A : Matrix ι ι R) (f : ι → α) (hf : Function.Injective f)
    (h : ∀ p q, A p q ≠ 0 → f q ≤ f p) : A.det = ∏ p, A p p := by
  let _ : LinearOrder ι := LinearOrder.lift' f hf
  apply det_of_isLowerTriangular
  intro p q hpq
  by_contra hne
  exact (not_lt.2 (show q ≤ p from h p q hne)) (OrderDual.toDual_lt_toDual.1 hpq)

section
variable {K : Type} [Field K] {n : ℕ}

theorem tri_add (x y : Tri n → K) : tri (x + y) = tri x + tri y := by
  ext a c; simp only [tri, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem tri_smul (r : K) (x : Tri n → K) : tri (r • x) = r • tri x := by
  ext a c; simp only [tri, of_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp

def trL (u : Matrix (Fin n) (Fin n) K) : (Tri n → K) →ₗ[K] (Tri n → K) where
  toFun b p := (tri b * u) p.1.1 p.1.2
  map_add' x y := by ext p; simp only [tri_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' r x := by ext p; simp only [tri_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem tri_single (q : Tri n) (a d : Fin n) :
    tri (Pi.single q (1 : K)) a d = if a = q.1.1 ∧ d = q.1.2 then 1 else 0 := by
  simp only [tri, of_apply]
  split_ifs with h1 h2 h2
  · have : (⟨(a, d), h1⟩ : Tri n) = q := Subtype.ext (Prod.ext h2.1 h2.2)
    rw [this, Pi.single_eq_same]
  · have : (⟨(a, d), h1⟩ : Tri n) ≠ q := fun h => h2 ⟨congrArg (fun p : Tri n => p.1.1) h, congrArg (fun p : Tri n => p.1.2) h⟩
    rw [Pi.single_eq_of_ne this]
  · exact absurd (h2.1 ▸ h2.2 ▸ q.2) h1
  · rfl

theorem toMatrix_triangularRightMul_apply (u : Matrix (Fin n) (Fin n) K) (p q : Tri n) :
    LinearMap.toMatrix' (trL u) p q = if p.1.1 = q.1.1 then u q.1.2 p.1.2 else 0 := by
  rw [LinearMap.toMatrix'_apply]
  show (tri (Pi.single q (1 : K)) * u) p.1.1 p.1.2 = _
  rw [mul_apply]
  simp_rw [tri_single]
  split_ifs with h
  · rw [Finset.sum_eq_single q.1.2]
    · simp [h]
    · intro d _ hd; simp [hd]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · exact Finset.sum_eq_zero fun d _ => by simp [h]
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
