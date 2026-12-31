import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem chi_rat {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (γ : GL (Fin n) k) (g : G k n) :
    χ (GeneralLinearGroup.det (rat γ * g)) = χ (GeneralLinearGroup.det g) := by
  rw [map_mul, map_mul, rat, GeneralLinearGroup.map_det]
  have := h.triv (GeneralLinearGroup.det γ)
  rw [show χ (Units.map (algebraMap k (Ad k) : k →* Ad k) (GeneralLinearGroup.det γ)) = 1 from this, one_mul]

theorem chi_cont {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) : Continuous fun g : G k n => χ (GeneralLinearGroup.det g) :=
  h.cont.comp GeneralLinearGroup.continuous_det

theorem up_rat (hm : St_mat) (h : m ≤ n) (γ : GL (Fin m) k) : (up h (rat γ) : G k n) = rat (up h γ) :=
  (((hm k n).map (Ad k) (algebraMap k (Ad k))).2.1 m h γ).symm

variable [AdeleTopologyProperties k]

theorem co_le (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) (g : G k n) : ‖co c p φ g‖ ≤ ‖φ‖ := by
  obtain ⟨L, hL, e⟩ := (h1 k n c).clm p
  rw [← e φ]
  refine ((L φ).norm_coe_le_norm g).trans ((L.le_opNorm φ).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) hL

theorem co_cont (h1 : St_co1) (c : k) (p : ℕ) (φ : AdelicBoundedContinuous k n) : Continuous (co c p φ) := by
  obtain ⟨L, _, e⟩ := (h1 k n c).clm p
  rw [← e φ]; exact (L φ).continuous

theorem hasAllGauges_mul_of_norm_le {a b : ℕ → G k m → ℂ} {Kb : ℝ} (ha : HasAllGauges a) (hb : ∀ p g, ‖b p g‖ ≤ Kb) :
    HasAllGauges fun p g => a p g * b p g := by
  intro p hp N
  obtain ⟨M, K, h⟩ := ha p hp N
  refine ⟨M, K * Kb, fun y t o hy ho => ?_⟩
  have h1 := h y t o hy ho
  rw [norm_mul]
  calc _ ≤ (K * ∏ i : Fin m with p ≤ i.val ∧ i.val < m, gz N M (rt t i).val) * Kb :=
        mul_le_mul h1 (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := by ring

def AA (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (p : ℕ) (g : G k m) : ℂ :=
  co 1 p w (up h g) * (co (-1) p φ' g * χ (GeneralLinearGroup.det g))
def RestrictedProductIntegrand (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (g : G k m) : ℂ :=
  co 1 m w (up h g) * (φ' g * χ (GeneralLinearGroup.det g))

theorem half_coefficients_cusp_upperBlock (hh : St_half) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (hw : IsCuspidalFunction₂ w) : Half 1 fun p (g : G k m) => co 1 p w (up h g) :=
  hh k m n h 1 (fun _ => w) continuous_const (fun _ => hw.1)

theorem tow (hm : St_mat) (h3 : CoefficientColumnMeanZero) (hP : ProductOfCoefficientTowers) (hh : St_half) (hM : TowerCharacterTwist) (h : m ≤ n) (w : AdelicBoundedContinuous k n)
    (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (hw : IsCuspidalFunction₂ w) (hφ : IsCuspidalFunction₂ φ') (hχ : IsChar χ) : Tow (AA h w φ' χ) := by
  have hb : Half (-1) fun p (g : G k m) => co (-1) p φ' g := by
    have := hh k m m le_rfl (-1) (fun _ => φ') continuous_const (fun _ => hφ.1)
    simpa only [(hm (Ad k) m).reductionTheoryField1.1] using this
  have := hM k m _ χ (hP k m _ _ (half_coefficients_cusp_upperBlock hh h w hw) hb (fun p hp hp0 g => h3 k m (-1) φ' hφ p g hp0 hp)) hχ
  have e : AA h w φ' χ = fun p g => co 1 p w (up h g) * co (-1) p φ' g * χ (GeneralLinearGroup.det g) := by
    funext p g; unfold AA; ring
  rw [e]; exact this

theorem rel (hm : St_mat) (h1 : St_co1) (h4 : CoefficientFourierRelation) (h : m < n) (h0 : 0 < m) (w : AdelicBoundedContinuous k n)
    (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (hw : IsCuspidalFunction₂ w) (hφ : IsCuspidalFunction₂ φ') (hχ : IsChar χ) :
    Rel m le_rfl (RestrictedProductIntegrand h.le w φ' χ) (AA h.le w φ' χ (m - 1)) := by
  intro g hs
  have e : ∀ ξ : NonzeroVector k m, AA h.le w φ' χ (m - 1) (rat (up le_rfl (rep ξ.1)) * g) =
      co 1 (m - 1) w (rat (up h.le (rep ξ.1)) * up h.le g) * (φ' g * χ (GeneralLinearGroup.det g)) := by
    intro ξ
    unfold AA
    rw [(hm k m).reductionTheoryField1.1, map_mul, up_rat hm, (h1 k m (-1)).top (m - 1) φ' (by omega), chi_rat hχ,
      hφ.1 _ g ((hm k m).z0 _).2.2.2.2.1]
  simp only [e] at hs ⊢
  by_cases hc : φ' g * χ (GeneralLinearGroup.det g) = 0
  · unfold RestrictedProductIntegrand; simp only [hc, mul_zero]; exact hasSum_zero
  · refine ((h4 k n 1 w one_ne_zero hw).1 m h h0 (up h.le g) ?_).mul_right _
    simp only [norm_mul] at hs
    exact (summable_mul_right_iff (by simpa [norm_mul] using hc)).1 hs

theorem th_meas (h1 : St_co1) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) :
    Measurable (RestrictedProductIntegrand h w φ' χ) :=
  (((co_cont h1 1 m w).comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_up h)).mul (φ'.continuous.mul (chi_cont hχ))).measurable

theorem th_inv (hm : St_mat) (h2 : St_co2) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (hw : IsCuspidalFunction₂ w)
    (hφ : IsCuspidalFunction₂ φ') (hχ : IsChar χ) : IsInvariantRationalUnipotentFromRow m (RestrictedProductIntegrand h w φ' χ) := by
  intro γ g hγ
  unfold RestrictedProductIntegrand
  rw [map_mul, up_rat hm, chi_rat hχ, hφ.1 γ g hγ,
    (h2 k n 1 w hw.1 m).1 (up h γ) _ ((((hm k n).up m h γ).2.1 m le_rfl).2 hγ)]

theorem th_bd (h : m ≤ n) (w : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (CB l : ℝ)
    (hb : ∀ g : G k m, ‖co 1 m w (up h g)‖ ≤ CB * Real.exp (n * lnd g - CB * l)) :
    0 ≤ CB ∧ ∀ g, lnd g ≤ 0 → ‖RestrictedProductIntegrand h w φ' χ g‖ ≤ CB * Real.exp (CB * -l) * ‖φ'‖ * Real.exp (((n : ℝ) - m) / 2 * lnd g) := by
  have h0 : 0 ≤ CB := by
    have := (norm_nonneg _).trans (hb 1)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨h0, fun g hg => ?_⟩
  unfold RestrictedProductIntegrand
  rw [norm_mul, norm_mul, hχ.abs, mul_one]
  have e1 : Real.exp (n * lnd g - CB * l) ≤ Real.exp (CB * -l) * Real.exp (((n : ℝ) - m) / 2 * lnd g) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc _ ≤ CB * (Real.exp (CB * -l) * Real.exp (((n : ℝ) - m) / 2 * lnd g)) * ‖φ'‖ :=
        mul_le_mul ((hb g).trans (mul_le_mul_of_nonneg_left e1 h0)) (φ'.norm_coe_le_norm g) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
