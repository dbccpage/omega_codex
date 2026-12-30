import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain RamanujanSelberg Complex Polynomial MeasureTheory
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaPolynomialComparison

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem rootMultiplicity_finset_prod₂ {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, f i ≠ 0) (t : ℂ) : (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : f a ≠ 0 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul (mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr h2)), ih h2]

theorem comp_ne {Q : ℂ[X]} (hQ : Q ≠ 0) {a : ℂ} (ha : a ≠ 0) : Q.comp (C a * X) ≠ 0 := by
  intro h
  apply hQ
  have : (Q.comp (C a * X)).comp (C a⁻¹ * X) = Q := by
    rw [comp_assoc]
    simp [← mul_assoc, ← C_mul, ha]
  rw [← this, h, zero_comp]

theorem rootMultiplicity_comp_C_mul_X (P : ℂ[X]) {a : ℂ} (ha : a ≠ 0) (t : ℂ) : (P.comp (C a * X)).rootMultiplicity t = P.rootMultiplicity (a * t) := by
  have := rootMultiplicity_comp_C_mul_X_add_C P a 0 t (isUnit_iff_ne_zero.mpr ha)
  simpa using this

theorem rootMultiplicity_mul_prod_comp {n : ℕ} (A : ℂ[X]) (hA : A ≠ 0) (P : Fin n → ℂ[X]) (hP : ∀ j, P j ≠ 0) (β : Fin n → ℂ) (hβ : ∀ j, β j ≠ 0) (t : ℂ) :
    A * ∏ j, (P j).comp (C (β j) * X) ≠ 0 ∧ (A * ∏ j, (P j).comp (C (β j) * X)).rootMultiplicity t = A.rootMultiplicity t + ∑ j, (P j).rootMultiplicity (β j * t) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (P j).comp (C (β j) * X) ≠ 0 := fun j _ => comp_ne (hP j) (hβ j)
  have h2 := mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr h1)
  refine ⟨h2, ?_⟩
  rw [rootMultiplicity_mul h2, rootMultiplicity_finset_prod₂ _ _ h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => rootMultiplicity_comp_C_mul_X _ (hβ j) t

theorem main : GodementJacquet.AdicCompletionProperMeasure → St_gc := by
  intro hlc k _ _ _ v f e1 o_f o_1 B z' hf h1
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  haveI := hμ
  obtain ⟨Pf, Qf, hPf, hQf, hdf, -⟩ := hf μ
  obtain ⟨P1, Q1, hP1, hQ1, hd1, -⟩ := h1 μ
  have hq0 := q_pos v
  have hβ : ∀ j : Fin B, ((((q v) ^ (-z' j) : ℝ) : ℂ)) ≠ 0 := fun j => by
    have : (0 : ℝ) < (q v) ^ (-z' j) := Real.rpow_pos_of_pos hq0 _
    exact_mod_cast this.ne'
  have hP := fun t => rootMultiplicity_mul_prod_comp Pf hPf (fun _ : Fin B => P1) (fun _ => hP1) (fun j => (((q v) ^ (-z' j) : ℝ) : ℂ)) hβ t
  have hQ := fun t => rootMultiplicity_mul_prod_comp Qf hQf (fun _ : Fin B => Q1) (fun _ => hQ1) (fun j => (((q v) ^ (-z' j) : ℝ) : ℂ)) hβ t
  refine ⟨_, _, (hP 0).1, (hQ 0).1, fun t ht => ?_⟩
  rw [(hP _).2, (hQ _).2, hdf t ht]
  have e : ∀ j : Fin B, (((q v) ^ (-z' j) : ℝ) : ℂ) * t⁻¹ = (t * (((q v) ^ z' j : ℝ) : ℂ))⁻¹ := fun j => by
    rw [Real.rpow_neg hq0.le, Complex.ofReal_inv, mul_inv, mul_comm]
  have hne : ∀ j : Fin B, t * (((q v) ^ z' j : ℝ) : ℂ) ≠ 0 := fun j => by
    have : (0 : ℝ) < (q v) ^ z' j := Real.rpow_pos_of_pos hq0 _
    exact mul_ne_zero ht (by exact_mod_cast this.ne')
  have hs : ∑ i, o_1 (t * (((q v) ^ z' i : ℝ) : ℂ)) = ∑ i : Fin B, ((Q1.rootMultiplicity ((((q v) ^ (-z' i) : ℝ) : ℂ) * t⁻¹) : ℤ) - P1.rootMultiplicity ((((q v) ^ (-z' i) : ℝ) : ℂ) * t⁻¹)) :=
    Finset.sum_congr rfl fun i _ => by rw [hd1 _ (hne i), e]
  rw [hs, Finset.sum_sub_distrib]
  push_cast
  ring

end GeneralLinearForms.Proofs₂.GammaPolynomialComparison
