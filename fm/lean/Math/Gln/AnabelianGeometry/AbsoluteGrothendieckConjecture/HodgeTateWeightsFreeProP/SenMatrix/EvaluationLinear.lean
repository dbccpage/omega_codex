import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (c : ℂ_[p]) (z : Fin h → ℂ_[p])

theorem c0_fin (v : Fin R → ℂ_[p]) : tendstoZeroCofinite p v := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem evalRescaledVector_term_le (hz : ∀ k, ‖z k / c‖ ≤ 1) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (i : Fin R)
    (M : Fin h →₀ ℕ) : ‖v (i, M) * ∏ k, (z k / c) ^ M k‖ ≤ ‖v (i, M)‖ := by
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hz k)

theorem evalRescaledVector_summable (hz : ∀ k, ‖z k / c‖ ≤ 1) {v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (i : Fin R) : Summable fun M => v (i, M) * ∏ k, (z k / c) ^ M k := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have h1 : Tendsto (fun M : Fin h →₀ ℕ => v (i, M)) cofinite (𝓝 0) :=
    hv.comp (Function.Injective.tendsto_cofinite fun M M' e => (Prod.ext_iff.1 e).2)
  have h2 : Tendsto (fun M : Fin h →₀ ℕ => ‖v (i, M)‖) cofinite (𝓝 0) := by
    simpa using h1.norm
  exact squeeze_zero_norm (fun M => evalRescaledVector_term_le c z hz v i M) h2

theorem evalRescaledVector_add (hz : ∀ k, ‖z k / c‖ ≤ 1) {v w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    evalRescaledVector p c z (v + w) = evalRescaledVector p c z v + evalRescaledVector p c z w := by
  funext i
  simp only [evalRescaledVector, Pi.add_apply, add_mul]
  exact (evalRescaledVector_summable c z hz hv i).tsum_add (evalRescaledVector_summable c z hz hw i)

theorem evalRescaledVector_smul (a : ℂ_[p]) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    evalRescaledVector p c z (a • v) = a • evalRescaledVector p c z v := by
  funext i
  simp only [evalRescaledVector, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

theorem evalRescaledVector_zero : evalRescaledVector p c z (0 : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) = 0 := by
  funext i
  simp [evalRescaledVector]

theorem evalRescaledVector_sub (hz : ∀ k, ‖z k / c‖ ≤ 1) {v w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]}
    (hv : tendstoZeroCofinite p v) (hw : tendstoZeroCofinite p w) :
    evalRescaledVector p c z (v - w) = evalRescaledVector p c z v - evalRescaledVector p c z w := by
  have e := evalRescaledVector_add c z hz (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_sub hv hw) hw
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem evalRescaledVector_sum (hz : ∀ k, ‖z k / c‖ ≤ 1) {ι : Type} (s : Finset ι)
    {v : ι → Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hv : ∀ l ∈ s, tendstoZeroCofinite p (v l)) :
    evalRescaledVector p c z (∑ l ∈ s, v l) = ∑ l ∈ s, evalRescaledVector p c z (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact evalRescaledVector_zero c z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalRescaledVector_add c z hz (hv a (Finset.mem_insert_self a s))
        (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_sum s fun l hl => hv l (Finset.mem_insert_of_mem hl)),
      ih fun l hl => hv l (Finset.mem_insert_of_mem hl)]

def constantCoeffVector (y : Fin R → ℂ_[p]) : Fin R × (Fin h →₀ ℕ) → ℂ_[p] :=
  fun x => if x.2 = 0 then y x.1 else 0

theorem constantCoeffVector_c0 (y : Fin R → ℂ_[p]) : tendstoZeroCofinite p (constantCoeffVector (h := h) y) := by
  refine AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_c0_fin (Set.range fun i : Fin R => ((i, 0) : Fin R × (Fin h →₀ ℕ)))
    (Set.finite_range _) fun x hx => ?_
  unfold constantCoeffVector
  split_ifs with h0
  · exact absurd ⟨x.1, by rw [← h0]⟩ hx
  · rfl

theorem evalRescaledVector_lift (y : Fin R → ℂ_[p]) : evalRescaledVector p c z (constantCoeffVector (h := h) y) = y := by
  funext i
  unfold evalRescaledVector constantCoeffVector
  rw [tsum_eq_single 0]
  · simp
  · intro M hM
    simp [hM]

theorem infiniteMatrixMulVec_single {J : Type} [DecidableEq J] (Th : J → J → ℂ_[p]) (j : J) :
    infiniteMatrixMulVec p Th (Pi.single j 1) = fun x => Th x j := by
  funext x
  unfold infiniteMatrixMulVec
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [hk]

theorem app_fin (A : Fin R → Fin R → ℂ_[p]) (v : Fin R → ℂ_[p]) :
    infiniteMatrixMulVec p A v = fun i => ∑ j, A i j * v j := by
  funext i
  exact tsum_fintype _

theorem semilinearMatrixAction_eq_sum (V : padicInertiaSubgroup p → Fin R → Fin R → ℂ_[p]) (σ : padicInertiaSubgroup p) (v : Fin R → ℂ_[p]) :
    semilinearMatrixAction p V σ v = fun i => ∑ j, V σ i j * σ • v j := by
  funext i
  exact tsum_fintype _

theorem prod_div_pow_eq_mul_inv_pow_degree (M : Fin h →₀ ℕ) :
    ∏ k, (z k / c) ^ M k = (∏ k, z k ^ M k) * (c ^ M.degree)⁻¹ := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [div_pow, div_eq_mul_inv]

theorem evalRescaledVector_col (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (i j : Fin R) : evalRescaledVector p c z (fun x => Th x (j, 0)) i = senMatrixAt p c z Th i j := by
  unfold evalRescaledVector senMatrixAt evalCpPowerSeries senMatrixSeries
  refine tsum_congr fun M => ?_
  rw [prod_div_pow_eq_mul_inv_pow_degree c z M]
  show Th (i, M) (j, 0) * ((∏ k, z k ^ M k) * (c ^ M.degree)⁻¹) =
    Th (i, M) (j, 0) * (c ^ M.degree)⁻¹ * ∏ k, z k ^ M k
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
