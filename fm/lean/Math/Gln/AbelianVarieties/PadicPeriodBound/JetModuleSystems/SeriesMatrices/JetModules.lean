import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.EvaluationMatrix

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {k V ι κ ν N : Type} [Field k] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {s : V → ℕ}
def pointValuesModule (pt : ν → V → k) : JetModuleSystems.PolynomialModuleStructure V k ν := (diagonalAlgHom k).comp (Pi.algHom _ _ fun q => aeval (pt q))
theorem pointValuesModule_apply (pt : ν → V → k) (p y x) : pointValuesModule pt p y x = if y = x then eval (pt y) p else 0 := diagonal_apply _ _ _
theorem evalMatrix_pointValuesModule (pt : ν → V → k) (y e) : monomialEvaluationMatrix s (pointValuesModule pt) 1 y e = ∏ v, pt y v ^ (e v : ℕ) := by
  simp [monomialEvaluationMatrix, mulVec, dotProduct, pointValuesModule_apply, eval_monomial, Finsupp.prod_fintype, mon]
theorem grid_unit (g : ∀ v, Fin (s v) → k) (i : ∀ v, (g v).Injective) : IsUnit (of fun y e : ExponentBox₅ s => ∏ v, g v (y v) ^ (e v : ℕ)) := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun x hx => funext fun e => ?_)
  have := eq_zero_of_eval_zero_at_prod_finset (∑ e, monomial (mon e) (x e)) (fun v => Finset.univ.image (g v)) (fun v => ?_) fun z hz => ?_
  · simpa [coeff_sum, coeff_monomial, mon_inj] using congrArg (·.coeff (mon e)) this
  · rw [Finset.card_image_of_injective _ (i v), Finset.card_fin]
    refine (degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff (e v).pos).2 fun c _ => lt_of_le_of_lt ?_ (c v).2)
    by_cases z : x c = 0
    · simp [z]
    · exact (degreeOf_monomial_eq _ _ z).le
  · choose y _ hy using fun v => Finset.mem_image.1 (hz v)
    simpa [mulVec, dotProduct, hy, eval_monomial, Finsupp.prod_fintype, mon, mul_comm] using congrFun hx y
variable {nd : ν → N} {od : ν → V →₀ ℕ} (i : ∀ x y, nd x = nd y → od x = od y → x = y) (c : ∀ y, ∀ m ≤ od y, ∃ x, nd y = nd x ∧ od x = m)
include i c
theorem jet_sum (P R : MvPolynomial V k) (y) :
    ∑ z, (if nd y = nd z then (P * monomial (od z) 1).coeff (od y) else 0) * R.coeff (od z) = (P * R).coeff (od y) := by
  induction R using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, a, b]
  | monomial m r =>
    have e : (P * monomial m r).coeff (od y) = (P * monomial m 1).coeff (od y) * r := by simp [coeff_mul_monomial']
    by_cases x : ∃ x, nd y = nd x ∧ od x = m
    · obtain ⟨x, u, rfl⟩ := x
      rw [Finset.sum_eq_single x (fun z _ n => ?_) (by simp), if_pos u, e, coeff_monomial, if_pos rfl]
      rw [coeff_monomial]; split_ifs with a b <;> first | exact (n (i _ _ (a.symm.trans u) b.symm)).elim | simp
    · rw [e, by_contra fun n => x (c y m (le_of_coeff n).1), zero_mul]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [coeff_monomial]; split_ifs with a b <;> first | exact (x ⟨z, a, b.symm⟩).elim | simp
theorem exists_jetModule (pt : N → V → k) : ∃ (ψ : JetModuleSystems.PolynomialModuleStructure V k ν) (w : ν → k), (∀ p y x, ψ p y x ≠ 0 → nd y = nd x) ∧
    ∀ s y e, monomialEvaluationMatrix s ψ w y e = ∏ v, (e v : ℕ).choose (od y v) * pt (nd y) v ^ (e v - od y v) := by
  let σ : N → MvPolynomial V k →ₐ[k] MvPolynomial V k := fun n => (mapAlgHom (aeval (pt n))).comp (sh (V := V) (k := k))
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun p => .of fun y x => if nd y = nd x then (σ (nd y) p * monomial (od x) (1 : k)).coeff (od y) else 0
      map_add' := fun p q => by ext; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp [add_mul]
      map_smul' := fun c p => by ext; simp } ?_ fun p q => ?_, fun x => (1 : MvPolynomial V k).coeff (od x), fun _ _ _ n => by_contra fun u => n (if_neg u),
    fun s y e => ?_⟩
  · ext y x
    change (if _ then (σ _ 1 * _).coeff _ else 0) = _
    rw [map_one, one_mul, coeff_monomial, Matrix.one_apply, ← ite_and]
    exact if_congr ⟨fun a => i _ _ a.1 a.2.symm, fun a => a ▸ ⟨rfl, rfl⟩⟩ rfl rfl
  · ext y x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.mul_apply, map_mul, mul_assoc, ← jet_sum i c (σ _ p) (_ * _)]
    split_ifs with u
    · exact Finset.sum_congr rfl fun z _ => by split_ifs with a b <;> simp_all
    · exact (Finset.sum_eq_zero fun z _ => by split_ifs with a b <;> simp_all).symm
  · refine (jet_sum i c (σ (nd y) (monomial (mon e) 1)) 1 y).trans ?_
    rw [mul_one]
    refine (coeff_map (aeval (pt (nd y))).toRingHom _ _).trans ?_
    refine (congrArg (aeval (pt (nd y))) (sh_mon _ _)).trans ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib]; rfl

end JetModuleSystems.S
