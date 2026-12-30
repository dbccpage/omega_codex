import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.ThetaSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem summable_nz (f : (Fin m → k) → ℝ) (h : Summable fun ξ : NonzeroVector k m => f ξ.1) : Summable f :=
  (Set.finite_singleton (0 : Fin m → k)).summable_compl_iff.1 h

theorem tsum_nz (f : (Fin m → k) → ℂ) (h : Summable f) : ∑' ξ, f ξ = f 0 + ∑' ξ : NonzeroVector k m, f ξ.1 := by
  rw [h.tsum_eq_add_tsum_ite 0]
  congr 1
  have := tsum_subtype {ξ : Fin m → k | ξ ≠ 0} f
  refine Eq.trans ?_ this.symm
  refine tsum_congr fun ξ => ?_
  by_cases hξ : ξ = 0 <;> simp [hξ]

theorem rationalVector_fin_zero : ra (0 : Fin m → k) = 0 := by funext i; simp [ra]
theorem pinf_comp_zero : (pinf ∘ (0 : Fin m → Ad k)) = 0 := by funext i; simp

variable [AdeleTopologyProperties k]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem A_term (hm : St_mat) (hr : St_rep) (h0 : 0 < m) (M : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V)
    (hinv : ∀ x, IsInvariantRationalUnipotentFromRow m (L (v x))) (Am : G k m → ℂ) (hA : ∀ g, Am g = if cut M (lastRow₄ g) then L (v (pinf ∘ lastRow₄ g)) g else 0)
    (g : G k m) (ξ : NonzeroVector k m) : Am (rat (up le_rfl (rep ξ.1)) * g) = CutoffArchimedeanFunction M (fg L v g) (ra ξ.1 ᵥ* g.val) := by
  have e1 : lastRow₄ (rat (rep ξ.1) : G k m) = ra ξ.1 := by
    have := (((hm k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 (rep ξ.1)).1
    rw [(hr k m m le_rfl h0).1 ξ.1 ξ.2] at this
    exact this
  rw [hA, (hm k m).reductionTheoryField1.1, (hm (Ad k) m).lrow, e1, hinv _ _ _ ((hm k m).z0 _).2.2.2.2.1]
  rfl

theorem Fx_fg_ra_zero_vecMul_eq_zero (M : (Ad k)ˣ) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv0 : v 0 = 0) (g : G k m) :
    CutoffArchimedeanFunction M (fg L v g) (ra (0 : Fin m → k) ᵥ* g.val) = 0 := by
  rw [rationalVector_fin_zero, zero_vecMul, CutoffArchimedeanFunction, pinf_comp_zero, fg, hv0]; simp

theorem T_zero (hb : AdeleComponentProperties k) (hp : St_psi) {c : ℝ} (hc : FtC k m c) (D M : (Ad k)ˣ) (hD : IsDif D) (hM : pinf M.val = 1)
    (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (g : G k m) :
    T M L v g 0 = c * Real.exp (m * ln M) * L (∫ x, v x) g := by
  have p0 : psi (0 : Ad k) = 1 := by
    have := (hp k).2.2.2.1 0
    rwa [map_zero] at this
  rw [T_eq hb hc D M hD hM L v hv hs, rationalVector_fin_zero, mulVec_zero, pinf_comp_zero, vectorFourier_zero_eq_integral, dotProduct_zero, p0, if_pos]
  · simp
  · intro i; simpa using zero_integralAdele

theorem poisson (hb : AdeleComponentProperties k) (hbox : St_box) (hm : St_mat) (hr : St_rep) (hpoi : St_poi) (h0 : 0 < m) (M M' : (Ad k)ˣ)
    (hM : IsIntegralAdele₂ M.val) (L : V →L[ℂ] AdelicBoundedContinuous k m) (v : (Fin m → EE k) → V) (hv : Continuous v) (hs : HasCompactSupport v) (hv0 : v 0 = 0)
    (hinv : ∀ x, IsInvariantRationalUnipotentFromRow m (L (v x))) (Am : G k m → ℂ) (hA : ∀ g, Am g = if cut M (lastRow₄ g) then L (v (pinf ∘ lastRow₄ g)) g else 0)
    (N : ℕ) (K : ℝ) (h : ∀ g ξ, ‖T M L v g ξ‖ ≤ K * ∏ i, gz N M' ((g.inv *ᵥ ra ξ) i)) (g : G k m) (hg : ThetaMajorantSum N M' g ≠ ⊤) :
    ∑' ξ : NonzeroVector k m, Am (rat (up le_rfl (rep ξ.1)) * g) = Real.exp (-lnd g) * (T M L v g 0 + DualThetaSeries M L v g) := by
  have sT : Summable fun ξ : Fin m → k => ‖T M L v g ξ‖ := summable_nz _ (T_summable M M' L v N K h g hg)
  obtain ⟨s1, e⟩ := hpoi k m (CutoffArchimedeanFunction M (fg L v g)) g (continuous_cutoffTensor hb M _ (fg_cont L v hv g)) (hasCompactSupport_Fx hb hbox M hM _ (fg_supp L v hs g)) sT
  simp only [A_term hm hr h0 M L v hinv Am hA g]
  have e1 := tsum_nz (fun ξ : Fin m → k => CutoffArchimedeanFunction M (fg L v g) (ra ξ ᵥ* g.val)) s1.of_norm
  rw [Fx_fg_ra_zero_vecMul_eq_zero M L v hv0 g, zero_add] at e1
  rw [← e1, e, tsum_nz (fun ξ : Fin m → k => ft (CutoffArchimedeanFunction M (fg L v g)) (g.inv *ᵥ ra ξ)) sT.of_norm]
  rfl

end GeneralLinearForms.Proofs₂.ContinuationEqualRank
