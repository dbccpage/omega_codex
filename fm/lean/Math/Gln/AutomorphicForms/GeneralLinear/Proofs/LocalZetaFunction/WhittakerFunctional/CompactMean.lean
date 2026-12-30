import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctional
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.UnipotentMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.FiniteIndexMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_psi (x : Ad k) : ‖psi x‖ = 1 := by
  unfold psi
  split_ifs
  · unfold ee
    generalize Algebra.trace ℝ (EE k) _ = r
    have : (2 * Real.pi * I * r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · exact norm_one

theorem chr_cont {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) : Continuous χ := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := χ x)).congr ?_
  filter_upwards [Metric.ball_mem_nhds x h.pos] with y hy
  have : ‖y - x‖ ≤ ρ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le
  rw [show y = x + (y - x) by ring, h.add, h.one _ this, mul_one]

theorem sup_cont : Continuous fun y : GL (Fin n) (v.adicCompletion k) => sup 0 y := by
  unfold sup
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem a b
  · exact continuous_const

theorem sup_small (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} {z : GL (Fin n) (v.adicCompletion k)} (hz : z ∈ PrincipalCongruenceSubgroup₉ v n t) : ‖sup 0 z‖ ≤ ‖t‖ := by
  unfold sup
  refine norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun a _ => norm_sum_le_ultrametric Bs _ _ (norm_nonneg _) fun b _ => ?_
  split_ifs with h
  · have hab : a ≠ b := fun e => by rw [e] at h; omega
    have := hz.2 a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
  · rw [norm_zero]; exact norm_nonneg _

theorem rel (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : t ≠ 0) (J : Subgroup (GL (Fin n) (v.adicCompletion k))) (hK : IsCompact (J : Set (GL (Fin n) (v.adicCompletion k)))) :
    (KlS Bs C v t).relIndex J ≠ 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hK
  have o : IsOpen (((KlS Bs C v t).subgroupOf J : Subgroup J) : Set J) := (isOpen_congruenceSubgroup₄ Bs C v ht).preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Subgroup.finiteIndex_of_finite_quotient (H := (KlS Bs C v t).subgroupOf J)
  exact this.index_ne_zero

theorem mean {J : Subgroup (GL (Fin n) (v.adicCompletion k))} {ν : Measure (GL (Fin n) (v.adicCompletion k))} (hν : IsHaarProbabilityOn J ν) (hJc : IsCompact (J : Set (GL (Fin n) (v.adicCompletion k))))
    {ε : GL (Fin n) (v.adicCompletion k) →₀ ℂ} (h1 : ∀ y ∈ ε.support, y ∈ J) (hs : ∑ x ∈ ε.support, ε x = 1) {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Continuous f)
    (h3 : ∀ κ ∈ J, act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) (1 * κ) = act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) 1) :
    ∫ y, f y ∂ν = ∑ x ∈ ε.support, ε x * f x := by
  have := hν.prob
  have hi : Integrable (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) ν := (integrable_indicator_iff hJc.measurableSet).2 (hf.continuousOn.integrableOn_compact hJc)
  have tr : ∀ x ∈ J, Integrable (fun y => Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f (y * x)) ν ∧
      ∫ y, Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f (y * x) ∂ν = ∫ y, Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f y ∂ν := fun x hx => by
    have hm : ν.map (Homeomorph.mulRight x) = ν := (hν.inv x hx).2
    constructor
    · have := (Homeomorph.mulRight x).measurableEmbedding.integrable_map_iff (μ := ν) (g := Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f)
      rw [hm] at this
      exact this.1 hi
    · have := (Homeomorph.mulRight x).measurableEmbedding.integral_map (μ := ν) (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f)
      rw [hm] at this
      exact this.symm
  have e1 : ∫ y, f y ∂ν = ∫ y, Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f y ∂ν :=
    integral_congr_ae (hν.ae.mono fun y hy => (Set.indicator_of_mem (show y ∈ (J : Set _) from hy) f).symm)
  have e2 : ∫ y, act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) y ∂ν = act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) 1 := by
    rw [integral_congr_ae (hν.ae.mono fun y hy => by have := h3 y hy; rwa [one_mul] at this : (fun y => act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) y) =ᵐ[ν] fun _ => act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) 1)]
    simp
  have e3 : ∫ y, act ε (Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f) y ∂ν = ∫ y, Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f y ∂ν := by
    unfold act Finsupp.sum
    rw [integral_finset_sum _ fun x hx => (tr x (h1 x hx)).1.const_mul _]
    rw [Finset.sum_congr rfl fun x hx => by rw [integral_const_mul, (tr x (h1 x hx)).2], ← Finset.sum_mul, hs, one_mul]
  rw [e1, ← e3, e2]
  unfold act Finsupp.sum
  exact Finset.sum_congr rfl fun x hx => by
    show ε x * Set.indicator (J : Set (GL (Fin n) (v.adicCompletion k))) f (1 * x) = _
    rw [one_mul, Set.indicator_of_mem (show x ∈ (J : Set _) from h1 x hx)]

end GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum
