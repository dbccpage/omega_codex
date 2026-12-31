import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.UniformiserPowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem wk (K : AdelicBasicFacts) (hpR : St_hpR) (hw : GluedFunctionWhittakerValues) (X : EigenvectorFromZeros.Dat k (m + 1)) (c : k) (P) (Φ₀ Φ' : G k (m + 1 + 1) → ℂ) (hX : X.Bas)
    (hWd : X.HeckePolynomialWhittakerData c P Φ₀) (hc : Continuous Φ') (hA : ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) (κ) (hκ : κ ∈ KO X.v (m + 1))
    (y) (hy : y ∈ CentreMirabolicLocus X.S) (h1 : gv X.v y = 1) (l : Fin (m + 1) → ℤ) :
    co c 0 Φ' (y * pw X.v X.ϖ l * uh (finitePlaceEmbedding X.v κ)) * (√(q X.v) : ℂ) ^ (∑ i, (((m + 1 : ℕ) : ℤ) - 2 * i.val) * l i) =
      pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (firstCoordPowerSequence X.α) l * co c 0 Φ₀ y := by
  have h := (hw k m X c P Φ₀ (fun g => Φ' (g * uh (finitePlaceEmbedding X.v κ))) hWd (hc.comp (continuous_mul_const _)) (fun g hg => by
    have hg' := mul_mem_centreMirabolicSet_of_supported hg (gd_uh_jFin (K.cmp k _) K.mat X.v κ).1 (gd_uh_jFin (K.cmp k _) K.mat X.v κ).2
    show Φ' (g * uh (finitePlaceEmbedding X.v κ)) = X.A g
    rw [hA _ hg', firstSeries_localCompactInvariance hpR X hX κ hκ g])).2 y hy h1 l
  unfold EigenvectorFromZeros.sq at h
  rw [(K.co1 k _ c).rt] at h
  exact h

theorem sum_weight_add_ite_zero (l₀ : Fin (m + 1) → ℤ) (j : ℕ) :
    (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 2 * i.val) * (l₀ i + if i = 0 then (j : ℤ) else 0)) =
      (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℤ) - 2 * i.val) * l₀ i) + ((j * (m + 1) : ℕ) : ℤ) := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  push_cast
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  ring

theorem q0 (K : AdelicBasicFacts) (v : Pl k) : (√(q v) : ℂ) ≠ 0 := by
  have : 0 < q v := by have := (K.q1 k).1 v; linarith
  exact_mod_cast (Real.sqrt_pos.2 this).ne'

variable (K : AdelicBasicFacts) (hpR : St_hpR) (hw : GluedFunctionWhittakerValues) (X : EigenvectorFromZeros.Dat k (m + 1)) (c : k) (P : MvPolynomial (Fin (m + 1)) ℂ)
  (Φ₀ Φ' : G k (m + 1 + 1) → ℂ) (hX : X.Bas)
  (hWd : X.HeckePolynomialWhittakerData c P Φ₀) (hc : Continuous Φ') (hA : ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) (l₀ : Fin (m + 1) → ℤ) (c' : ℂ)
  (hr : ∀ n : ℕ, pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (firstCoordPowerSequence X.α) (fun i => l₀ i + if i = 0 then (n : ℤ) else 0) = c' * X.α ^ n)

include K hpR hw hX hWd hc hA hr

theorem gen (t : (X.v.adicCompletion k)ˣ) (j : ℕ) (ht : Valued.v t.val = WithZero.exp (-(j : ℤ)))
    (y) (hy : y ∈ CentreMirabolicLocus X.S) (h1 : gv X.v y = 1) :
    co c 0 (fun g => Φ' (g * pw X.v X.ϖ l₀)) (y * finitePlaceEmbedding X.v (blockScalarDiagonal 1 t)) *
      ((√(q X.v) : ℂ) ^ (∑ i, (((m + 1 : ℕ) : ℤ) - 2 * i.val) * l₀ i) * (√(q X.v) : ℂ) ^ (j * (m + 1))) = c' * X.α ^ j * co c 0 Φ₀ y := by
  obtain ⟨e, he, hte⟩ := unit_of (K.bas k) K.q1 X.v X.ϖ t hX.unif j ht
  have h := wk K hpR hw X c P Φ₀ Φ' hX hWd hc hA _ (partialScalar_one_mem_maximalCompact (K.cmp k _) X.v e he) y hy h1
    (fun i => l₀ i + if i = 0 then (j : ℤ) else 0)
  rw [hr j, sum_weight_add_ite_zero, zpow_add₀ (q0 K X.v), zpow_natCast, mul_assoc y, ← tw K.mat X.v X.ϖ t e j hte l₀] at h
  rw [(K.co1 k _ c).rt, mul_assoc y]
  exact h

theorem base (y) (hy : y ∈ CentreMirabolicLocus X.S) (h1 : gv X.v y = 1) :
    co c 0 (fun g => Φ' (g * pw X.v X.ϖ l₀)) y * (√(q X.v) : ℂ) ^ (∑ i, (((m + 1 : ℕ) : ℤ) - 2 * i.val) * l₀ i) = c' * co c 0 Φ₀ y := by
  have h := gen K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr 1 0 (by simp) y hy h1
  have e : (blockScalarDiagonal 1 (1 : (X.v.adicCompletion k)ˣ) : GL (Fin (m + 1 + 1)) (X.v.adicCompletion k)) = 1 := by
    apply Units.ext
    show (diagonal fun a : Fin (m + 1 + 1) => if a.val < 1 then ((1 : (X.v.adicCompletion k)ˣ) : X.v.adicCompletion k) else 1) = 1
    simp
  rw [e, map_one, mul_one] at h
  simpa using h

theorem ray (y) (hy : y ∈ CentreMirabolicLocus X.S) (h1 : gv X.v y = 1) : IsWhittakerRayAt X.v c (fun g => Φ' (g * pw X.v X.ϖ l₀)) X.α y := by
  intro t j ht
  have a := gen K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr t j ht y hy h1
  have b := base K hpR hw X c P Φ₀ Φ' hX hWd hc hA l₀ c' hr y hy h1
  have z := zpow_ne_zero (∑ i, (((m + 1 : ℕ) : ℤ) - 2 * i.val) * l₀ i) (q0 K X.v)
  apply mul_right_cancel₀ z
  simp only [Nat.add_sub_cancel]
  linear_combination a - X.α ^ j * b

end GeneralLinearForms.Proofs₂.LocalRayVector
