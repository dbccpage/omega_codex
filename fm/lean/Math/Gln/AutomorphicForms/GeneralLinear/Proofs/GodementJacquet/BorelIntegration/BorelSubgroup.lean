import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.WeightedMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem isUpperTriangularMatrix_one : IsUpperTriangularMatrix₂ (1 : Matrix (Fin n) (Fin n) K) := fun d c h => one_apply_ne (ne_of_gt h)

theorem isUpperTriangularMatrix_inv (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) : IsUpperTriangularMatrix₂ p.inv := by
  have hb : p.val.BlockTriangular id := fun i j hij => h i j hij
  let _ := p.invertible
  have := blockTriangular_inv_of_blockTriangular hb
  intro d c hdc
  rw [Units.inv_eq_val_inv, Matrix.coe_units_inv]
  exact this hdc

def BorelSubgroup₄ (n : ℕ) (K : Type) [NormedField K] : Subgroup (GL (Fin n) K) where
  carrier := {p | IsUpperTriangularMatrix₂ p.val}
  mul_mem' {a b} ha hb := by show IsUpperTriangularMatrix₂ (a * b).val; rw [Units.val_mul]; exact isUpperTriangularMatrix_mul ha hb
  one_mem' := isUpperTriangularMatrix_one
  inv_mem' {a} ha := isUpperTriangularMatrix_inv a ha

theorem inv_diag (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (i : Fin n) : p.inv i i * p.val i i = 1 := by
  rw [← mul_apply_diag_of_UT (isUpperTriangularMatrix_inv p h) h, p.inv_val, one_apply_eq]

theorem prod_tri_fst {M : Type} [CommMonoid M] (g : Fin n → M) :
    ∏ q : Tri n, g q.1.1 = ∏ a : Fin n, g a ^ (n - a.val) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 ≤ x.2) (by simp) (fun x => g x.1),
    Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hI : (Finset.univ.filter fun c : Fin n => a ≤ c) = Finset.Ici a := by ext; simp
  rw [← Fin.card_Ici, ← hI, ← Finset.prod_const, Finset.prod_filter]

theorem det_eq_prod_diag_of_isUpperTriangularMatrix (p : Matrix (Fin n) (Fin n) K) (h : IsUpperTriangularMatrix₂ p) : p.det = ∏ a, p a a :=
  det_of_isUpperTriangular (fun i j hij => h i j hij)

theorem scal_left (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) :
    ENNReal.ofReal ‖(LinearMap.toMatrix' (trG p.val (1 : Matrix (Fin n) (Fin n) K))).det‖⁻¹ *
      ENNReal.ofReal (∏ i : Fin n, ‖p.inv i i * (1 : Matrix (Fin n) (Fin n) K) i i‖ ^ i.val) =
      ENNReal.ofReal (‖p.val.det‖⁻¹ ^ n) := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _))]
  congr 1
  have hx : ∀ i, ‖p.inv i i‖ = ‖p.val i i‖⁻¹ := fun i => by
    exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, inv_diag p h i, norm_one])
  rw [det_toMatrix_trG_eq_prod h isUpperTriangularMatrix_one, det_eq_prod_diag_of_isUpperTriangularMatrix _ h]
  simp only [one_apply_eq, mul_one, norm_prod, hx]
  rw [prod_tri_fst (fun a => ‖p.val a a‖), ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← inv_pow, ← pow_add, Nat.sub_add_cancel a.isLt.le]
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
