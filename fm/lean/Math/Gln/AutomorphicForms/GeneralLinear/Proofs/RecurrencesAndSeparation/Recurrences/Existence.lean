import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.PointMassAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem idele_at (Bs : AdeleComponentProperties k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : ∃ m : (Ad k)ˣ, pv v m.val = ϖ.val := by
  have fin : ∀ t : (v.adicCompletion k)ˣ, ∀ᶠ w in cofinite, ‖(if h : w = v then h ▸ t.val else 1 : w.adicCompletion k)‖ ≤ 1 := fun t => by
    refine (Set.finite_singleton v).subset fun w hw => ?_
    by_contra h
    exact hw (by show ‖(if h : w = v then h ▸ t.val else 1 : w.adicCompletion k)‖ ≤ 1; rw [dif_neg (fun e => h (Set.mem_singleton_iff.2 e))]; simp)
  obtain ⟨x, x1, x2⟩ := Bs.ex 1 (fun w => if h : w = v then h ▸ ϖ.val else 1) (fin ϖ)
  obtain ⟨x', x1', x2'⟩ := Bs.ex 1 (fun w => if h : w = v then h ▸ (ϖ⁻¹).val else 1) (fin ϖ⁻¹)
  have e : x * x' = 1 := by
    refine Bs.ext _ _ (by rw [map_mul, x1, x1', map_one, one_mul]) fun w => ?_
    rw [map_mul, x2, x2', map_one]
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  exact ⟨⟨x, x', e, by rw [mul_comm]; exact e⟩, by show pv v x = _; rw [x2]; simp⟩

noncomputable def GroupAlgebraOperator₂ (υ : G k n →₀ ℂ) : AdelicBoundedContinuous k n →ₗ[ℂ] AdelicBoundedContinuous k n := ∑ y ∈ υ.support, υ y • (RightTranslationOperator₂ y).toLinearMap
theorem coe_Tb_eq_act (υ : G k n →₀ ℂ) (ψ : AdelicBoundedContinuous k n) : ⇑(GroupAlgebraOperator₂ υ ψ) = act υ ⇑ψ := by
  funext g
  unfold GroupAlgebraOperator₂
  rw [LinearMap.sum_apply, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  rfl

theorem polynomialShift_eq_sum_range (Q : ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform Q a j = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * a (j + i) := by
  unfold auxiliaryTransform
  rw [Polynomial.sum_over_range _ (by intro; simp)]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ClassAdmissibility.ClassFiniteTranslateCombination → WhittakerRays.LevelVectorsFiniteDimensional → St_U → St_rec := by
  intro hb hc _ _ _ _ _ _ co1 _ _ adm1 hU k _ _ _ _ v f φ ϖ hϖ hCl
  have Bs := hb k
  have C := hc k f.n
  have A := co1 k f.n 1
  have hq := q_gt v
  obtain ⟨-, -, M₀, hM₀, hL₀⟩ := id hCl
  obtain ⟨m, hm⟩ := idele_at Bs v ϖ
  have nϖ : ‖ϖ.val‖ < 1 := by
    rw [((Bs.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
    exact inv_lt_one_of_one_lt₀ hq
  have nM : ‖pv v (M₀ * m).val‖ = ‖pv v M₀.val‖ * ‖ϖ.val‖ := by rw [Units.val_mul, map_mul, norm_mul, hm]
  have M1 : ‖pv v (M₀ * m).val‖ < 1 := by
    rw [nM]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hM₀.2.1 v)) nϖ
  have Lv : Lev {v} (M₀ * m) φ := fun y g hy => hL₀ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun w => ⟨(hy.2.2 w).1, fun a b => by
    by_cases e : w = v
    · subst e
      exact ((hy.2.2 w).2 a b).trans (by rw [nM]; exact mul_le_of_le_one_right (norm_nonneg _) nϖ.le)
    · rw [hy.2.1 w (fun h => e h)]; simp⟩⟩
  obtain ⟨υ, υon, keep, hυ⟩ := hU k v f.n (M₀ * m) ϖ hϖ M1
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  have fin := adm1 k f ⇑φb {v} (M₀ * m) hCl
  rw [ce] at fin
  set V := Submodule.span ℂ {ψ | ψ ∈ spn {v} ⇑φb ∧ Lev {v} (M₀ * m) ψ} with hV
  have good : ∀ i : ℕ, ⇑((GroupAlgebraOperator₂ υ ^ i) φb) ∈ spn {v} ⇑φb ∧ Lev {v} (M₀ * m) ⇑((GroupAlgebraOperator₂ υ ^ i) φb) ∧ IsInvariantRationalUnipotentFromRow f.n ⇑((GroupAlgebraOperator₂ υ ^ i) φb) := fun i => by
    induction i with
    | zero => exact ⟨Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by funext g; simp⟩, Lv, cl_inv hCl⟩
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, coe_Tb_eq_act]
      refine ⟨act_mem_spn υon ih.1, keep _ ih.2.1, fun γ g hγ => ?_⟩
      unfold act
      exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, ih.2.2 γ _ hγ]
  let cf : AdelicBoundedContinuous k f.n →ₗ[ℂ] (G k f.n → ℂ) := { toFun := fun ψ => ⇑ψ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ev : ℂ[X] →ₗ[ℂ] (G k f.n → ℂ) := cf.comp ((LinearMap.applyₗ φb).comp (Polynomial.aeval (GroupAlgebraOperator₂ υ)).toLinearMap)
  have evV : ∀ Q, ev Q ∈ V := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
    | monomial i c =>
      have : ev (monomial i c) = c • ⇑((GroupAlgebraOperator₂ υ ^ i) φb) := by
        show ⇑((Polynomial.aeval (GroupAlgebraOperator₂ υ) (monomial i c)) φb) = _
        rw [Polynomial.aeval_monomial]
        rfl
      rw [this]
      exact V.smul_mem _ (Submodule.subset_span ⟨(good i).1, (good i).2.1⟩)
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℂ[X], L ≠ 0 ∧ ev L = 0 := by
    by_contra h
    push Not at h
    have inj : Function.Injective (ev.codRestrict V evV) := (injective_iff_map_eq_zero _).2 fun Q hQ => by
      by_contra h0
      exact h Q h0 (congrArg Subtype.val hQ)
    exact Polynomial.not_finite (R := ℂ) (Module.Finite.of_injective _ inj)
  have hL' : ∑ i ∈ Finset.range (L.natDegree + 1), L.coeff i • (GroupAlgebraOperator₂ υ ^ i) φb = 0 := by
    have : (Polynomial.aeval (GroupAlgebraOperator₂ υ) L) φb = 0 := DFunLike.coe_injective hL
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply] at this
    exact this
  have Wi : ∀ (i : ℕ) y, gv v y = 1 → ∀ j : ℕ, co 1 0 ⇑((GroupAlgebraOperator₂ υ ^ i) φb) (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j))) = co 1 0 ⇑φb (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + i)))) := fun i y hy => by
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply, coe_Tb_eq_act, hυ _ (good i).2.2 (good i).2.1 y hy j, ih (j + 1)]
      congr 5
      omega
  obtain ⟨Lc, -, hLc⟩ := A.clm 0
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (√(q v) : ℂ) ^ (f.n - 1) := ⟨_, rfl⟩
  refine ⟨L.scaleRoots r, Polynomial.scaleRoots_ne_zero hL0 r, fun y hy j => ?_⟩
  have z : ∑ i ∈ Finset.range (L.natDegree + 1), L.coeff i * co 1 0 ⇑φb (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + i)))) = 0 := by
    have := congrArg (fun ψ : AdelicBoundedContinuous k f.n => (Lc ψ) (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j)))) hL'
    simp only [map_sum, map_smul, map_zero] at this
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply] at this
    rw [← Finset.sum_congr rfl fun i _ => by rw [← Wi i y hy j, ← hLc]]
    exact this
  rw [polynomialShift_eq_sum_range, Polynomial.natDegree_scaleRoots]
  have : ∀ i ∈ Finset.range (L.natDegree + 1), (L.scaleRoots r).coeff i * RecurrencesAndSeparation.sq v 1 ϖ ⇑φb y (j + i) =
      r ^ (L.natDegree + j) * (L.coeff i * co 1 0 ⇑φb (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + i))))) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    unfold RecurrencesAndSeparation.sq
    rw [Polynomial.coeff_scaleRoots, mul_comm (j + i) (f.n - 1), pow_mul, ← hr]
    have : r ^ (L.natDegree + j) = r ^ (L.natDegree - i) * r ^ (j + i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, z, mul_zero]

end GeneralLinearForms.Proofs₂.RecurrenceExistence
