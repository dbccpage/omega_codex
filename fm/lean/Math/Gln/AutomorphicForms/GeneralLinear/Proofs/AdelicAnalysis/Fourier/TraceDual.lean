import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem eq_zero_of_forall_trace_mul_eq_zero₃ {x : EE k} (h : ∀ y, Algebra.trace ℝ (EE k) (x * y) = 0) : x = 0 := by
  have e : x * x⁻¹ * x = x := by ext <;> simp [mul_inv_mul_cancel]
  have : IsIdempotentElem (Algebra.lmul ℝ (EE k) (x * x⁻¹)) := .map (show _ * _ = _ by rw [← mul_assoc, e]) _
  rw [← e]
  exact DFunLike.congr_fun (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero this (h _)) x

theorem exists_trace_eq_int_of_archAddChar_eq_one {t : EE k} (h : ee t = 1) : ∃ n : ℤ, Algebra.trace ℝ (EE k) t = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : ((Algebra.trace ℝ (EE k) t : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2; linear_combination hn
  exact_mod_cast this

theorem dual (hT : ∀ o : 𝓞 k, ∃ n : ℤ, Algebra.trace ℝ (EE k) (mixedEmbedding k (o : k)) = n) {y : EE k}
    (hy : ∀ o : 𝓞 k, ∃ n : ℤ, Algebra.trace ℝ (EE k) (mixedEmbedding k (o : k) * y) = n) :
    ∃ η : k, mixedEmbedding k η = y := by
  set e := mixedEmbedding.latticeBasis k
  set b := RingOfIntegers.basis k
  have he : ∀ i, e i = mixedEmbedding k (b i : k) := fun i => by
    rw [mixedEmbedding.latticeBasis_apply, integralBasis_apply]
  set tr := Algebra.trace ℝ (EE k)
  choose t ht using fun i j => hT (b i * b j)
  choose m hm using fun i => hy (b i)
  set Tq : Matrix _ _ ℚ := Matrix.of fun i j => (t i j : ℚ)
  set T : Matrix _ _ ℝ := Tq.map (Rat.castHom ℝ)
  have hTe : ∀ i j, T i j = tr (e i * e j) := fun i j => by
    simp only [T, Tq, Matrix.map_apply, Matrix.of_apply, he]
    rw [← map_mul, ← (show ((b i * b j : 𝓞 k) : k) = (b i : k) * b j from rfl), ht]; simp
  have key : ∀ (r : _ → ℝ) i, (T *ᵥ r) i = tr (e i * ∑ j, r j • e j) := fun r i => by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hTe, smul_eq_mul, mul_comm]
  have inj : ∀ r : _ → ℝ, T *ᵥ r = 0 → r = 0 := by
    intro r hr
    have hu : ∑ j, r j • e j = 0 := by
      refine eq_zero_of_forall_trace_mul_eq_zero₃ fun w => ?_
      rw [← e.sum_repr w, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_smul_comm, map_smul, mul_comm, ← key, hr]; simp
    exact funext fun i => Fintype.linearIndependent_iff.mp e.linearIndependent r hu i
  have hdet : Tq.det ≠ 0 := by
    intro h0
    have : T.det = 0 := by rw [show T.det = (Rat.castHom ℝ) Tq.det from (RingHom.map_det _ _).symm, h0, map_zero]
    obtain ⟨r, hr0, hr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
    exact hr0 (inj r hr)
  set c : _ → ℚ := Tq⁻¹ *ᵥ fun i => (m i : ℚ)
  have hc : Tq *ᵥ c = fun i => (m i : ℚ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hTr : T *ᵥ (e.repr y) = fun i => (m i : ℝ) := by
    funext i; rw [key, e.sum_repr, ← hm i, he]
  have hcT : T *ᵥ (fun i => (c i : ℝ)) = fun i => (m i : ℝ) := by
    funext i
    have h1 := RingHom.map_mulVec (Rat.castHom ℝ) Tq c i
    rw [hc] at h1
    simpa [Function.comp_def, T] using h1.symm
  have hcr : ∀ i, (c i : ℝ) = e.repr y i := by
    have := inj (fun i => (c i : ℝ) - e.repr y i) (by rw [show (fun i => (c i : ℝ) - e.repr y i) = (fun i => (c i : ℝ)) - ⇑(e.repr y) from rfl, Matrix.mulVec_sub, hcT, hTr, sub_self])
    exact fun i => sub_eq_zero.mp (congrFun this i)
  refine ⟨∑ i, c i • integralBasis k i, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← e.sum_repr y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, ← hcr, Rat.cast_smul_eq_qsmul, he, integralBasis_apply]

end GeneralLinearForms.Proofs₂.AdelicFourierSeparation
