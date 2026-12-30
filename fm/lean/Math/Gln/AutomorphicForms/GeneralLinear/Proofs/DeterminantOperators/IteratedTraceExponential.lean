import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedTraceExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k]

theorem continuous_traceExp₂ : Continuous (ee : EE k → ℂ) := by
  unfold ee
  have h : Continuous (Algebra.trace ℝ (EE k)) := LinearMap.continuous_of_finiteDimensional _
  fun_prop

theorem itg {m : ℕ} (b : (Fin m → EE k) → ℂ) (u : Fin m → EE k) (hc : Continuous b) (hs : HasCompactSupport b) :
    Integrable fun x => conj (ee (x ⬝ᵥ u)) * b x := by
  have h1 : Continuous fun x : Fin m → EE k => x ⬝ᵥ u := by unfold dotProduct; fun_prop
  have h2 : Continuous fun x : Fin m → EE k => conj (ee (x ⬝ᵥ u)) := continuous_conj.comp (continuous_traceExp₂.comp h1)
  have : IsFiniteMeasureOnCompacts (volume : Measure (Fin m → EE k)) := by
    have a0 : Measure.IsAddHaarMeasure (volume : Measure (EE k)) := inferInstance
    have a1 : IsFiniteMeasureOnCompacts (volume : Measure (EE k)) := inferInstance
    have a2 : SigmaFinite (volume : Measure (EE k)) := inferInstance
    infer_instance
  exact (h2.mul hc).integrable_of_hasCompactSupport hs.mul_left

theorem fold (h1 : PartialDerivativeFourier) (hd : PartialDerivativeSmoothCommute) {m n : ℕ} (σ : k →+* ℂ) (p : Fin n → Fin m) (b : (Fin m → EE k) → ℂ) (u : Fin m → EE k)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : HasCompactSupport b) (L : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (L.foldr (fun c h => dS σ (p c) h) b) ∧ HasCompactSupport (L.foldr (fun c h => dS σ (p c) h) b) ∧
    tE (L.foldr (fun c h => dS σ (p c) h) b) u = (L.map fun c => 2 * Real.pi * I * sS σ (u (p c))).prod * tE b u := by
  induction L with
  | nil => simp [hb, hs]
  | cons c L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨d1, d2, -⟩ := hd k m σ (p c) _ i1
    refine ⟨d1, IsCompact.of_isClosed_subset i2 (isClosed_tsupport _) d2, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [h1 k m σ (p c) _ u i1 i2, i3]; ring

def sR (hS : EmbeddingRingMapSection) (σ : k →+* ℂ) : EE k →+* ℂ where
  toFun := sS σ
  map_one' := (hS k σ).1
  map_mul' := (hS k σ).2.1
  map_zero' := by have := (hS k σ).2.2.1 0 0; simpa using this
  map_add' := (hS k σ).2.2.1

theorem main : PartialDerivativeFourier → PartialDerivativeSmoothCommute → EmbeddingRingMapSection → DeterminantOperatorFourier := by
  intro h1 hd hS k _ _ n σ b u hb hs
  have hf := fun τ : Equiv.Perm (Fin n) => fold h1 hd σ (fun c => finProdFinEquiv (τ c, c)) b u hb hs (List.finRange n)
  have e1 : tE (Dsg σ b) u = ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) * tE ((List.finRange n).foldr (fun c h => dS σ (finProdFinEquiv (τ c, c)) h) b) u := by
    unfold tE Dsg
    simp only [Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    · intro τ _
      have := (itg _ u (hf τ).1.continuous (hf τ).2.1).const_mul ((τ.sign : ℤ) : ℂ)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only; ring
  rw [e1]
  have e2 : sS σ (coordinateDet u) = ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) * ∏ c, sS σ (u (finProdFinEquiv (τ c, c))) := by
    change sR hS σ (coordinateDet u) = _
    unfold coordinateDet
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
    rfl
  rw [e2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hf τ).2.2, ← Fin.prod_univ_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end GeneralLinearForms.Proofs₂.IteratedTraceExponential
