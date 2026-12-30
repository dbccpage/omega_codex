import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.CauchyFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.UniformVerticalStripBound GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison

theorem ExpBoundedOnVerticalLine.mul {F G : ℂ → ℂ → ℂ} {x : ℝ} (hF : ExpBoundedOnVerticalLine F x) (hG : ExpBoundedOnVerticalLine G x) : ExpBoundedOnVerticalLine (fun z w => F z w * G z w) x where
  ct := fun z hz => (hF.ct z hz).mul (hG.ct z hz)
  dz := fun y => (hF.dz y).mul (hG.dz y)
  bd := by
    obtain ⟨C₁, c₁, h₁⟩ := hF.bd
    obtain ⟨C₂, c₂, h₂⟩ := hG.bd
    refine ⟨C₁ * C₂, c₁ + c₂, fun z hz y => ?_⟩
    rw [norm_mul]
    calc _ ≤ (C₁ * Real.exp (c₁ * |y|)) * (C₂ * Real.exp (c₂ * |y|)) := mul_le_mul (h₁ z hz y) (h₂ z hz y) (norm_nonneg _) (le_trans (norm_nonneg _) (h₁ z hz y))
      _ = _ := by rw [add_mul, Real.exp_add]; ring

theorem ExpBoundedOnVerticalLine.expBounded_mul_const {F : ℂ → ℂ → ℂ} {x : ℝ} (hF : ExpBoundedOnVerticalLine F x) (k : ℂ) : ExpBoundedOnVerticalLine (fun z w => F z w * k) x where
  ct := fun z hz => (hF.ct z hz).mul continuous_const
  dz := fun y => (hF.dz y).mul_const k
  bd := by
    obtain ⟨C₁, c₁, h₁⟩ := hF.bd
    refine ⟨C₁ * ‖k‖, c₁, fun z hz y => ?_⟩
    rw [norm_mul]
    calc _ ≤ (C₁ * Real.exp (c₁ * |y|)) * ‖k‖ := by gcongr; exact h₁ z hz y
      _ = _ := by ring

theorem expBoundedOnVerticalLine_prod_Lz {Θ : ℂ → ℤ × ℂ → ℂ} (h : Fam Θ) (L : List (ℤ × ℂ)) (v : List ℂ) (x : ℝ) : ExpBoundedOnVerticalLine (fun z w => ((ShiftedAlongLine L v z).map (Θ w)).prod) x where
  ct := fun z _ => (differentiable_prod_map_family h (ShiftedAlongLine L v z)).continuous.comp (by fun_prop)
  dz := fun y => (differentiable_prod_map_deform h _ L v).differentiableOn
  bd := by
    obtain ⟨C, c, -, -, H⟩ := fam_bd h x L v
    exact ⟨C, c, fun z hz y => H z (mem_ball_zero_iff.mp hz) y⟩

theorem cancelOn (O : Set ℂ) (hO : IsOpen O) (D eL : ℂ → ℂ) (hD : ContinuousOn D O) (hZ : HasCountableZeros eL) (h : ∀ w ∈ O, D w * eL w = 0) : ∀ w ∈ O, D w = 0 := by
  intro s hs
  by_contra hne
  have hV := hD.isOpen_inter_preimage hO (isOpen_compl_singleton (x := (0 : ℂ)))
  obtain ⟨w, hw, hwZ⟩ := (hZ.dense_compl ℝ).inter_open_nonempty _ hV ⟨s, hs, hne⟩
  exact hw.2 ((mul_eq_zero.mp (h w hw.1)).resolve_right hwZ)

def vv' (δ : ℝ) (L : List (ℤ × ℂ)) : List ℂ := L.mapIdx fun b x => ((δ / ((b : ℝ) + 2) : ℝ) : ℂ) - x.2

theorem length_deformed_parameters (δ : ℝ) (L : List (ℤ × ℂ)) : (vv' δ L).length = L.length := by simp [vv']

theorem eventually_nhds_one_re_lt_and_pairwise (δ : ℝ) (hδ : 0 < δ) (L : List (ℤ × ℂ)) : ∀ᶠ z in 𝓝 (1 : ℂ), (∀ x ∈ ShiftedAlongLine L (vv' δ L) z, |x.2.re| < δ) ∧ (ShiftedAlongLine L (vv' δ L) z).Pairwise fun x y => y.2.re < x.2.re := by
  set q := L.length
  let φ : Fin q → ℂ → ℝ := fun b z => (L[b.val].2 + z * (((δ / ((b.val : ℝ) + 2) : ℝ) : ℂ) - L[b.val].2)).re
  have hc : ∀ b, Continuous (φ b) := fun b => Complex.continuous_re.comp (by fun_prop)
  have h1 : ∀ b, φ b 1 = δ / ((b.val : ℝ) + 2) := fun b => by
    show (L[b.val].2 + 1 * (((δ / ((b.val : ℝ) + 2) : ℝ) : ℂ) - L[b.val].2)).re = _
    have : L[b.val].2 + 1 * (((δ / ((b.val : ℝ) + 2) : ℝ) : ℂ) - L[b.val].2) = ((δ / ((b.val : ℝ) + 2) : ℝ) : ℂ) := by ring
    rw [this, Complex.ofReal_re]
  have hget : ∀ (z : ℂ) (i : ℕ) (hi : i < (ShiftedAlongLine L (vv' δ L) z).length) (hi' : i < q), ((ShiftedAlongLine L (vv' δ L) z)[i]).2.re = φ ⟨i, hi'⟩ z := by
    intro z i hi hi'
    simp [ShiftedAlongLine, vv', φ]
  have e1 : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ b : Fin q, |φ b z| < δ := by
    rw [Filter.eventually_all]
    intro b
    have : |φ b 1| < δ := by
      rw [h1, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      nlinarith
    exact ((continuous_abs.comp (hc b)).continuousAt.eventually_lt continuousAt_const this)
  have e2 : ∀ᶠ z in 𝓝 (1 : ℂ), ∀ bb : Fin q × Fin q, bb.1 < bb.2 → φ bb.2 z < φ bb.1 z := by
    rw [Filter.eventually_all]
    intro bb
    by_cases hlt : bb.1 < bb.2
    · have : φ bb.2 1 < φ bb.1 1 := by
        rw [h1, h1]
        have h0 : (0 : ℝ) ≤ bb.1.val := Nat.cast_nonneg _
        have hlt' : (bb.1.val : ℝ) < bb.2.val := by exact_mod_cast hlt
        exact div_lt_div_of_pos_left hδ (by linarith) (by linarith)
      exact ((hc bb.2).continuousAt.eventually_lt (hc bb.1).continuousAt this).mono fun z hz _ => hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hlt
  filter_upwards [e1, e2] with z hz1 hz2
  have hl : (ShiftedAlongLine L (vv' δ L) z).length = q := length_Lz L _ z (length_deformed_parameters δ L)
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [hget z i hi (hl ▸ hi)]
    exact hz1 _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget z i hi (hl ▸ hi), hget z j hj (hl ▸ hj)]
    exact hz2 (⟨i, hl ▸ hi⟩, ⟨j, hl ▸ hj⟩) hij

end GeneralLinearForms.Proofs₂.UniformStripBound
