import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.Periodisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

theorem continuous_conj_addChar_dotProduct (hp : St_psi) (y : ι → Ad k) : Continuous fun x : ι → Ad k => conj (psi (x ⬝ᵥ y)) :=
  continuous_conj.comp ((hp k).2.2.1.comp (continuous_id.dotProduct continuous_const))

theorem cf_periodisation (hb : St_box) (hsa : St_sa) (hp : St_psi) (ha : St_avg) (H : (ι → Ad k) → ℂ) (h : Continuous H)
    (hc : HasCompactSupport H) (η : ι → k) : cf (Periodisation H) η = ft H (ra η) := by
  have A := ha k ι
  obtain ⟨R, hR⟩ := (hsa k).2.2.1
  have hV : IsCompact (Set.univ.pi fun _ : ι => box (k := k) R) := isCompact_univ_pi fun _ => hb k R
  obtain ⟨T, hT⟩ := exists_finset_translates_eq_zero_on_compact hsa H hc _ hV
  have hD : (Set.univ.pi fun _ : ι => D0 k) ⊆ Set.univ.pi fun _ : ι => box (k := k) R := Set.pi_mono fun _ _ => hR
  have hDm : MeasurableSet (Set.univ.pi fun _ : ι => D0 k) := MeasurableSet.univ_pi fun _ => (hsa k).2.1
  have hch := continuous_conj_addChar_dotProduct hp (ra η)
  have key : ∀ (ξ : ι → k) (x : ι → Ad k), psi ((ra ξ + x) ⬝ᵥ ra η) = psi (ra η ⬝ᵥ x) := by
    intro ξ x
    rw [add_dotProduct, (hp k).1, rationalVector_dotProduct₂, (hp k).2.2.2.1, one_mul, dotProduct_comm]
  unfold ft
  rw [unfold ha (fun x => H x * conj (psi (x ⬝ᵥ ra η))) (h.mul hch) hc.mul_right]
  rw [tsum_eq_sum (s := T)]
  · rw [← integral_finsetSum]
    · unfold cf avg
      refine setIntegral_congr_fun hDm fun x hx => ?_
      simp only [key]
      rw [← Finset.sum_mul]
      congr 1
      exact tsum_eq_sum fun ξ hξ => hT x (hD hx) ξ hξ
    · intro ξ _
      exact A.int _ ((h.mul hch).comp (continuous_const.add continuous_id))
  · intro ξ hξ
    refine (setIntegral_congr_fun hDm fun x hx => ?_).trans (integral_zero _ _)
    simp only [hT x (hD hx) ξ hξ, zero_mul]

theorem ft_comp_vecMul_eq_exp_mul {m : ℕ} (hp : St_psi) (hl : St_lin) (F : (Fin m → Ad k) → ℂ) (hF : Continuous F) (g : G k m) (y : Fin m → Ad k) :
    ft (fun x => F (x ᵥ* g.val)) y = Real.exp (-lnd g) * ft F (g.inv *ᵥ y) := by
  have hφ : Continuous fun x : Fin m → Ad k => x ᵥ* g.val := continuous_id.matrix_vecMul continuous_const
  have hh : Continuous fun x : Fin m → Ad k => F x * conj (psi (x ⬝ᵥ (g.inv *ᵥ y))) := hF.mul (continuous_conj_addChar_dotProduct hp _)
  have e := integral_map (μ := muP k (Fin m)) hφ.aemeasurable hh.aestronglyMeasurable
  rw [hl k m g, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul] at e
  unfold ft
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : (x ᵥ* g.val) ⬝ᵥ (g.inv *ᵥ y) = x ⬝ᵥ y := by
    rw [← dotProduct_mulVec, mulVec_mulVec, g.val_inv, one_mulVec]
  simp only [this]

theorem cs_lin {m : ℕ} (F : (Fin m → Ad k) → ℂ) (hc : HasCompactSupport F) (g : G k m) :
    HasCompactSupport fun x => F (x ᵥ* g.val) := by
  have hφ : Continuous fun x : Fin m → Ad k => x ᵥ* g.inv := continuous_id.matrix_vecMul continuous_const
  refine HasCompactSupport.intro ((show IsCompact (tsupport F) from hc).image hφ) fun x hx => ?_
  by_contra h0
  apply hx
  refine ⟨x ᵥ* g.val, subset_tsupport _ h0, ?_⟩
  simp only [vecMul_vecMul, g.val_inv, vecMul_one]

theorem main : AdelicAnalysis.St_box → AdelicAnalysis.St_sa → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.St_four → St_lin → St_poi := by
  intro hb hsa hp ha hf hl k _ _ _ m F g hF hc hs
  have hH : Continuous fun x : Fin m → Ad k => F (x ᵥ* g.val) := hF.comp (continuous_id.matrix_vecMul continuous_const)
  have hHc := cs_lin F hc g
  obtain ⟨T, hT⟩ := exists_finset_translates_eq_zero_on_compact hsa _ hHc {0} isCompact_singleton
  have hT' : ∀ ξ ∉ T, F (ra ξ ᵥ* g.val) = 0 := fun ξ hξ => by
    have := hT 0 rfl ξ hξ
    simpa using this
  refine ⟨summable_of_ne_finset_zero (s := T) fun ξ hξ => by rw [hT' ξ hξ, norm_zero], ?_⟩
  have hcf : ∀ ξ : Fin m → k, cf (Periodisation fun x : Fin m → Ad k => F (x ᵥ* g.val)) ξ = Real.exp (-lnd g) * ft F (g.inv *ᵥ ra ξ) :=
    fun ξ => by rw [cf_periodisation hb hsa hp ha _ hH hHc, ft_comp_vecMul_eq_exp_mul hp hl F hF]
  have hsum : Summable fun ξ : Fin m → k => ‖cf (Periodisation fun x : Fin m → Ad k => F (x ᵥ* g.val)) ξ‖ := by
    simp only [hcf, norm_mul]
    exact hs.mul_left _
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hp k).2.2.2.1 0
    simpa using this
  have := hf k (Fin m) _ (Ps_cont hsa _ hH hHc) (Ps_per _) hsum 0
  simp only [dotProduct_zero, hp0, mul_one, hcf] at this
  rw [← tsum_mul_left, this.tsum_eq]
  simp [Periodisation]

end GeneralLinearForms.Proofs₂.PoissonUnfolding
