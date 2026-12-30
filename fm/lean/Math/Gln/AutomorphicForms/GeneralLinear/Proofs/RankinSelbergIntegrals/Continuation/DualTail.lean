import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.DualLastRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationDualIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability

variable {k : Type} [Field k] [NumberField k]

variable {p : ℕ}

def DecayWeightProduct {m : ℕ} (N : ℕ) (M : (Ad k)ˣ) (v : Fin m → Ad k) : ℝ := ∏ i, gz N M (v i)
theorem zero_le_Pr {m : ℕ} (N : ℕ) (M : (Ad k)ˣ) (v : Fin m → Ad k) : 0 ≤ DecayWeightProduct N M v := Finset.prod_nonneg fun _ _ => zero_le_decayWeight _ _ _
def AA (N : ℕ) (g : G k (p + 1)) : ℂ := ((DecayWeightProduct N 1 (lastRow₄ g) : ℝ) : ℂ)

theorem lastRow_rational_mul₂ (hA : MatApi (Ad k) (p + 1)) (hk : MatApi k (p + 1)) (γ : GL (Fin (p + 1)) k) (hγ : IsUnipotentFromRow p γ) (g : G k (p + 1)) :
    lastRow₄ (rat γ * g) = lastRow₄ g := by
  have h1 : lastRow₄ γ = lastRow₄ 1 := ((hk.z0 γ).2.2.2.2.2.1 (Nat.succ_pos p)).1 hγ
  have h2 : ∀ r : GL (Fin (p + 1)) k, lastRow₄ (rat r : G k (p + 1)) = algebraMap k (Ad k) ∘ lastRow₄ r := fun r =>
    ((hk.map (Ad k) (algebraMap k (Ad k))).2.2.2 r).1
  have h3 : lastRow₄ (rat γ : G k (p + 1)) = lastRow₄ (1 : G k (p + 1)) := by rw [h2, h1, ← h2, map_one]
  rw [hA.lrow, h3, ← hA.lrow, one_mul]

theorem lastRow_rat_up_mul_eq_ra_vecMul (hA : MatApi (Ad k) (p + 1)) (hk : MatApi k (p + 1)) (r : GL (Fin (p + 1)) k) (g : G k (p + 1)) :
    lastRow₄ (rat (up le_rfl r) * g) = ra (lastRow₄ r) ᵥ* g.val := by
  have h2 : lastRow₄ (rat r : G k (p + 1)) = ra (lastRow₄ r) := ((hk.map (Ad k) (algebraMap k (Ad k))).2.2.2 r).1
  rw [hk.reductionTheoryField1.1, hA.lrow, h2]

theorem dualTail_function_invariant (hA : MatApi (Ad k) (p + 1)) (hk : MatApi k (p + 1)) (N : ℕ) : IsInvariantRationalUnipotentFromRow p (AA (k := k) (p := p) N) := fun γ g hγ => by
  unfold AA; rw [lastRow_rational_mul₂ hA hk γ hγ]

theorem Ga_AA_of_one_le_cR (hb : AdeleComponentProperties k) (hA : MatApi (Ad k) (p + 1)) (hC : 1 ≤ cR k (p + 1)) (N : ℕ) :
    Ga p N 1 (cR k (p + 1) ^ N) (AA (k := k) (p := p) N) := by
  intro y t o hy ho
  have e1 : lastRow₄ (y * dg t * o) = fun i => (t (Fin.last p)).val * o.val (Fin.last p) i := by
    have h1 : lastRow₄ y = lastRow₄ 1 := ((hA.z0 y).2.2.2.2.2.1 (Nat.succ_pos p)).1
      (fun a b ha hb' => ((hA.z0 y).1.1 hy) a b (Nat.zero_le _) hb')
    rw [mul_assoc, hA.lrow, h1, ← hA.lrow, one_mul, lastRow_eq_val_last₃]
    funext i
    show ((diagonal fun i => (t i).val) * o.val) (Fin.last p) i = _
    rw [diagonal_mul]
  have e2 : (Finset.univ.filter fun i : Fin (p + 1) => p ≤ i.val ∧ i.val < p + 1) = {Fin.last p} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; exact Fin.ext (by simp; omega)
    · rintro rfl; simp
  have e3 : rt t (Fin.last p) = t (Fin.last p) := by
    unfold rt; rw [dif_neg (by simp)]; simp
  rw [e2, Finset.prod_singleton, e3, AA, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_Pr _ _ _), e1]
  refine prod_gauge_row_le_pow_mul_gauge hb N 1 _ hC _ _ (fun i => o.inv i (Fin.last p)) (fun i => (ho i (Fin.last p)).2) ?_
  have := congrFun (congrFun o.val_inv (Fin.last p)) (Fin.last p)
  rw [mul_apply] at this
  simpa using this

variable [AdeleTopologyProperties k]

theorem tail (ho : OmApi k (p + 1)) (hi : St_int) (hi0 : St_int0) : ∃ (N : ℕ) (B σ : ℝ), 0 ≤ B ∧ 1 ≤ σ ∧ ∀ (K x : ℝ) (A : G k (p + 1) → ℂ),
    IsInvariantRationalUnipotentFromRow p A → Ga p N 1 K A → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖A g‖ₑ ∂qm k (p + 1) p ≤
      ENNReal.ofReal (B * K * Real.exp (-σ * x)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨N, hN⟩ := hi0 k 1 2 (by norm_num)
    obtain ⟨B, hB, h⟩ := hN 1
    refine ⟨N, B, 2, hB, by norm_num, fun K x A hA hG => ?_⟩
    have h1 := h K A hG fun γ g hγ => congrArg norm (hA γ g hγ)
    have hS : MeasurableSet {g : G k (0 + 1) | lnd g ∈ Set.Icc x (x + 1)} := (isClosed_Icc.preimage ho.lnd.1).measurableSet
    calc ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖A g‖ₑ ∂qm k (0 + 1) 0
        ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ENNReal.ofReal (Real.exp (-2 * x)) *
            (‖A g‖ₑ * ENNReal.ofReal (Real.exp (2 * lnd g))) ∂qm k (0 + 1) 0 := by
          refine setLIntegral_mono' hS fun g hg => ?_
          have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-2 * x)) * ENNReal.ofReal (Real.exp (2 * lnd g)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
            linarith [hg.1]
          calc ‖A g‖ₑ = ‖A g‖ₑ * 1 := (mul_one _).symm
            _ ≤ ‖A g‖ₑ * (ENNReal.ofReal (Real.exp (-2 * x)) * ENNReal.ofReal (Real.exp (2 * lnd g))) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (Real.exp (-2 * x)) * ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)},
            (‖A g‖ₑ * ENNReal.ofReal (Real.exp (2 * lnd g))) ∂qm k (0 + 1) 0 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-2 * x)) * ENNReal.ofReal (B * K) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans h1
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  · obtain ⟨N, hN⟩ := hi k (p + 1) p hp (Nat.le_succ p)
    obtain ⟨B, hB, h⟩ := hN 1
    refine ⟨N, B, 1, hB, le_rfl, fun K x A hA hG => ?_⟩
    have := h K x A hA hG
    have e : -(((p + 1 : ℕ) : ℝ) - p) * x = -1 * x := by push_cast; ring
    rwa [e] at this

end GeneralLinearForms.Proofs₂.ContinuationDualIntegral
