import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.EulerProductLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem pw (Q κ : ℝ) (hQ : 0 < Q) (s : ℂ) (j : ℤ) :
    exp ((s - κ) * ((-(j : ℝ) * Real.log Q : ℝ) : ℂ)) = (((Q ^ κ : ℝ) : ℂ) * (Q : ℂ) ^ (-s)) ^ j := by
  have h0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Complex.ofReal_cpow hQ.le, ← Complex.cpow_add _ _ h0, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_int_mul,
    ← Complex.ofReal_log hQ.le]
  congr 1; push_cast; ring

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem rule (hmv : ∀ v : Pl k, MatApi (v.adicCompletion k) m) (hm : MatApi (Ad k) m) (hc : AdelicGLComponentProperties k m)
    (H' : G k m → ℂ) (hH : IsInvariantUnipotentTrivialColumns 0 H') (v : Pl k) (d : Fin m → (v.adicCompletion k)ˣ) (c : ℂ)
    (h : ∀ g, gv v g ∈ KO v m → H' (finitePlaceEmbedding v (dg d) * g) = c * H' g) (g : G k m) (hg : NK v g) :
    H' (finitePlaceEmbedding v (dg d) * g) = c * H' g := by
  obtain ⟨y, hy, hk⟩ := hg
  have z1 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v y : G k m) := (hm.z0 _).2.1.1 (emb_uni _ y hy)
  have z2 : IsUnipotentTrivialColumns₂ 0 (finitePlaceEmbedding v (dg d * y⁻¹ * (dg d)⁻¹) : G k m) :=
    (hm.z0 _).2.1.1 (emb_uni _ _ (((hmv v).z0 _).2.1.2 (diagonalGL_conj_unipotent (hmv v) d _ (((hmv v).zs 0).2.2 y (((hmv v).z0 y).2.1.1 hy)))))
  have e1 : gv v (finitePlaceEmbedding v y * g) ∈ KO v m := by rw [map_mul, (hc.jF v y).2.1]; exact hk
  have e2 : finitePlaceEmbedding v (dg d) * g = finitePlaceEmbedding v (dg d * y⁻¹ * (dg d)⁻¹) * (finitePlaceEmbedding v (dg d) * (finitePlaceEmbedding v y * g)) := by
    simp only [map_mul, map_inv]; group
  rw [e2, hH _ _ z2, h _ e1, hH _ _ z1]
end

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_eu → EulerProductFromLocalFactors := by
  intro hb hc hq hl hm ho he k _ _ _ m S t κ H E s hHm hHi hL hI hne
  have hlm := (ho k m).lnd.2.1
  have hT := unipotentInvariant_diagonalGL_translate (hm _ m) H hHi t
  refine he k m S (fun g => H (dg t * g) * exp ((s - κ) * lnd g)) (fun v => E v (qs v s)) ?_ ?_ hI ?_ hne
  · refine (hHm.comp (continuous_const_mul _).measurable).mul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (ho k m).lnd.1))).measurable
  · intro y g hy
    have e : H (dg t * (y * g)) = H (dg t * g) := hT y g hy
    show H (dg t * (y * g)) * exp ((s - κ) * lnd (y * g)) = H (dg t * g) * exp ((s - κ) * lnd g)
    rw [e, hlm, logNormDet_eq_zero_of_unipotentStep (hl k) (hm _ m) y hy, zero_add]
  · intro v hv
    obtain ⟨ϖ, c, hu, h1, h2⟩ := hL v hv
    have hq0 : 0 < q v := lt_of_lt_of_le two_pos ((hq k).1 v)
    refine ⟨ϖ, fun l => c l * (((q v ^ κ : ℝ) : ℂ) * qs v s) ^ ∑ j, l j, hu, ?_, ?_⟩
    · intro g l hg
      have this : H (dg t * (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) = c l * H (dg t * g) := rule (fun v => hm _ m) (hm _ m) (hc k m) (fun g => H (dg t * g)) hT v (fun j => ϖ ^ l j) (c l)
        (fun g hg => by simpa only [mul_assoc] using h1 g l hg) g hg
      show H (dg t * (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) * exp ((s - κ) * lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)) =
        c l * (((q v ^ κ : ℝ) : ℂ) * qs v s) ^ (∑ j, l j) * (H (dg t * g) * exp ((s - κ) * lnd g))
      rw [this, hlm, logNormDet_embedding (hb k) (hc k m) (hl k) v hq0 ϖ hu l, Complex.ofReal_add, mul_add, Complex.exp_add, pw _ _ hq0]
      unfold qs; ring
    · intro L hs
      have hX : qs v s ≠ 0 := by
        unfold qs
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne')]; exact Complex.exp_ne_zero _
      refine h2 (qs v s) L hX ?_
      convert hs using 2 with l
      ring

end GeneralLinearForms.Proofs₂.IntegralEulerProduct
