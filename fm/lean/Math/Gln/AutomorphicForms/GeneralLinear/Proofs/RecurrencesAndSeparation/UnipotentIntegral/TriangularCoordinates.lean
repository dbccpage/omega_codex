import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis

abbrev Off (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

section alg
variable {K : Type} [Field K] {n : ℕ}

def glue (p : (Fin n → K) × (Off n → K)) : Tri n → K :=
  fun x => if h : x.1.1 = x.1.2 then p.1 x.1.1 else p.2 ⟨x.1, lt_of_le_of_ne x.2 h⟩
def split (b : Tri n → K) : (Fin n → K) × (Off n → K) := (fun i => b (dgT i), fun j => b ⟨j.1, j.2.le⟩)

theorem split_glue (p : (Fin n → K) × (Off n → K)) : split (glue p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [split, glue, dgT]
  · simp [split, glue, j.2.ne]

theorem glue_split (b : Tri n → K) : glue (split b) = b := by
  funext x
  by_cases h : x.1.1 = x.1.2
  · simp only [glue, split, dif_pos h]
    exact congrArg b (Subtype.ext (Prod.ext rfl h))
  · simp only [glue, split, dif_neg h]

def eS : Fin n ⊕ Off n ≃ Tri n where
  toFun := Sum.elim dgT fun j => ⟨j.1, j.2.le⟩
  invFun x := if h : x.1.1 = x.1.2 then .inl x.1.1 else .inr ⟨x.1, lt_of_le_of_ne x.2 h⟩
  left_inv := by
    rintro (i | j)
    · simp [dgT]
    · simp [j.2.ne]
  right_inv x := by
    by_cases h : x.1.1 = x.1.2
    · simp only [dif_pos h, Sum.elim_inl]
      exact Subtype.ext (Prod.ext rfl h)
    · simp only [dif_neg h, Sum.elim_inr]

theorem tri_ap (b : Tri n → K) (a c : Fin n) : tri b a c = if h : a ≤ c then b ⟨(a, c), h⟩ else 0 := rfl

theorem det_tri (b : Tri n → K) : (tri b).det = ∏ i, b (dgT i) := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun i _ => by simp [tri_ap, dgT]
  · intro a c h
    exact dif_neg (not_le.2 h)

theorem unit_tri (b : Tri n → K) : IsUnit (tri b) ↔ ∀ i, b (dgT i) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_tri, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

def xi (d : Fin n → K) : Off n → K := fun j => if j.1.1.val + 1 = j.1.2.val then (d j.1.2)⁻¹ else 0

theorem tri_fac (b : Tri n → K) (h : ∀ i, b (dgT i) ≠ 0) : ∃ y : GL (Fin n) K, Uni y ∧
    ((unit_tri b).2 h).unit = y * dg (fun i => Units.mk0 _ (h i)) ∧ sup 0 y = ∑ j, (split b).2 j * xi (split b).1 j := by
  have hv : ∀ a c, (((unit_tri b).2 h).unit * (dg fun i => Units.mk0 _ (h i))⁻¹ : GL (Fin n) K).val a c = tri b a c * (b (dgT c))⁻¹ := by
    intro a c
    show (tri b * diagonal fun i => ((Units.mk0 _ (h i))⁻¹ : Kˣ).val) a c = _
    rw [mul_diagonal]; simp
  refine ⟨((unit_tri b).2 h).unit * (dg fun i => Units.mk0 _ (h i))⁻¹, fun a c hca => ?_, by simp, ?_⟩
  · rw [hv]
    rcases hca.eq_or_lt with e | e
    · subst e
      rw [if_pos rfl, tri_ap, dif_pos le_rfl]
      exact mul_inv_cancel₀ (h c)
    · rw [if_neg e.ne', tri_ap, dif_neg (not_le.2 e), zero_mul]
  · let F : Fin n × Fin n → K := fun p => if p.1.val + 1 = p.2.val then tri b p.1 p.2 * (b (dgT p.2))⁻¹ else 0
    have e1 : ∑ j, (split b).2 j * xi (split b).1 j = ∑ j : Off n, F j.1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [split, xi, F, tri_ap, dif_pos j.2.le, mul_ite, mul_zero]
    have e2 : ∑ j : Off n, F j.1 = ∑ p, F p := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) F]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      refine if_neg fun e => hp ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.2 (by omega)
    rw [e1, e2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [hv, F, Nat.zero_le, true_and]

end alg

section nf
variable {K : Type} [NormedField K] {n : ℕ}

theorem extendByZero_triangular (L : GL (Fin n) K → ℂ) (b : Tri n → K) (h : ∀ i, b (dgT i) ≠ 0) :
    ex0 L (of.symm (tri b)) = L ((unit_tri b).2 h).unit := by
  unfold ex0
  simp only [Equiv.apply_symm_apply]
  exact dif_pos ((unit_tri b).2 h)

theorem extendByZero_triangular_eq_zero (L : GL (Fin n) K → ℂ) (b : Tri n → K) (h : ¬ ∀ i, b (dgT i) ≠ 0) :
    ex0 L (of.symm (tri b)) = 0 := by
  unfold ex0
  simp only [Equiv.apply_symm_apply]
  exact dif_neg fun hu => h ((unit_tri b).1 hu)
end nf

end GeneralLinearForms.Proofs₂.LocalUnipotentIntegral₂
