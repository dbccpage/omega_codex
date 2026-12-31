import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugePadding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

section ring
variable {R R' : Type} [CommRing R] [CommRing R'] {m n : ℕ}
theorem exists_rt_sp_castLE_eq_map_rt_mul (h : m ≤ n) (f : R →+* R') (s : Fin m → Rˣ) (t' : Fin n → R'ˣ) (i : Fin m) (hi : i.val + 1 < n) :
    ∃ c : R'ˣ, (c = 1 ∨ c = (if hm : m < n then t' ⟨m, hm⟩ else 1)⁻¹) ∧
      rt (sp f s t') (Fin.castLE h i) = Units.map f.toMonoidHom (rt s i) * c := by
  have h1 : (Fin.castLE h i).val + 1 < n := hi
  have h2 : (Fin.castLE h i).val < m := i.2
  by_cases hm : i.val + 1 < m
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h3 : (⟨(Fin.castLE h i).val + 1, h1⟩ : Fin n).val < m := hm
    unfold rt sp
    rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hm, mul_one, map_mul, map_inv]
    rfl
  · have hmn : m < n := by omega
    have e : i.val + 1 = m := by have := i.2; omega
    refine ⟨_, Or.inr rfl, ?_⟩
    have h3 : ¬ (⟨(Fin.castLE h i).val + 1, h1⟩ : Fin n).val < m := hm
    unfold rt sp
    rw [dif_pos h1, dif_pos h2, dif_neg h3, dif_neg hm, dif_pos hmn, inv_one, mul_one]
    congr 3
    exact Fin.ext e
end ring

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem integralAdele_natCast₂ (hb : AdeleComponentProperties k) (N : ℕ) : IsIntegralAdele₂ ((N : Ad k)) := fun v => by
  rw [map_natCast]; exact ((hb.nrm v _).1).2 (natCast_mem _ N)
theorem one_integralAdele : IsIntegralAdele₂ (1 : Ad k) := fun v => by rw [map_one, norm_one]
theorem integral_adele_pow {x : Ad k} (hx : IsIntegralAdele₂ x) (e : ℕ) : IsIntegralAdele₂ (x ^ e) := by
  induction e with
  | zero => rw [pow_zero]; exact one_integralAdele
  | succ e ih => rw [pow_succ]; exact isIntegralAdele_mul ih hx

def natCastIdele (k : Type) [Field k] [NumberField k] (N : ℕ) (hN : N ≠ 0) : (Ad k)ˣ :=
  Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (N : k) (Nat.cast_ne_zero.2 hN))
theorem natCastIdele_val (N : ℕ) (hN : N ≠ 0) : (natCastIdele k N hN).val = (N : Ad k) := by
  show algebraMap k (Ad k) (N : k) = _
  rw [map_natCast]

theorem smoothSeminorm_nonneg {n : ℕ} (N : ℕ) (w : AdelicBoundedContinuous k n) : 0 ≤ pN N w := Real.iSup_nonneg fun y => by positivity

theorem gauge_gz_le_one (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : gz N M a ≤ 1 := by
  unfold gz; split_ifs
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (pinf a)]))
  · exact zero_le_one

theorem norm_coefficient_le_prod_gauge [AdeleTopologyProperties k] (hG : FourierCoefficientGaugeBound) (n : ℕ) (c : k) (D : (Ad k)ˣ) (C : ℝ) (hc : c ≠ 0) (hD : IsDif D) :
    ∃ M₀ : (Ad k)ˣ, ∀ N : ℕ, ∃ (N' : ℕ) (B : ℝ), 0 ≤ B ∧
    ∀ (w : AdelicBoundedContinuous k n) (M₂ : (Ad k)ˣ) (p : ℕ) (y o : G k n) (t : Fin n → (Ad k)ˣ), IsInvariantRationalUnipotentFromRow n w → IsSmoothVector₃ w → IsIntegralAdele₂ M₂.val → Lev Set.univ M₂ w →
      Uni y → o ∈ BoundedEntriesSet₂ C → ‖co c p w (y * dg t * o)‖ ≤
        B * (‖w‖ + pN N' w) * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, gz N (M₀ * M₂) (rt t i).val := by
  obtain ⟨N0', B0, M0, hB0, h0⟩ := hG k n c D C 0 hc hD
  refine ⟨M0, fun N => ?_⟩
  obtain ⟨N', B, M, hB, h1⟩ := hG k n c D C N hc hD
  refine ⟨N', B, hB, fun w M₂ p y o t a1 a2 a3 a4 a5 a6 => ?_⟩
  have b0 := h0 w M₂ p y o t a1 a2 a3 a4 a5 a6
  have b1 := h1 w M₂ p y o t a1 a2 a3 a4 a5 a6
  have nn : 0 ≤ B * (‖w‖ + pN N' w) := mul_nonneg hB (add_nonneg (norm_nonneg _) (smoothSeminorm_nonneg _ _))
  by_cases hz : ∀ i ∈ Finset.univ.filter (fun i : Fin n => p ≤ i.val ∧ i.val + 1 < n), IsIntegralAdele₂ ((M0 * M₂).val * (rt t i).val)
  · refine b1.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i hi => ?_) nn)
    unfold gz
    rw [if_pos (hz i hi)]
    split_ifs
    · exact le_rfl
    · positivity
  · push Not at hz
    obtain ⟨i, hi, hn⟩ := hz
    rw [Finset.prod_eq_zero hi (by unfold gz; rw [if_neg hn]), mul_zero] at b0
    exact b0.trans (mul_nonneg nn (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _))

theorem gauge_extension_le_gauge (X : Ext k k') (hitg : ∀ x, IsIntegralAdele₂ (X.ι x) ↔ IsIntegralAdele₂ x) (N N₀ : ℕ) (hN₀ : N₀ ≠ 0) (M₀' : (Ad k')ˣ) (Me a : (Ad k)ˣ)
    (c : (Ad k')ˣ) (hc : pinf c.val = 1) (hcl : IsIntegralAdele₂ ((N₀ : Ad k') * (M₀'⁻¹ * c⁻¹).val)) :
    gz N (M₀' * X.ιu Me) (X.ιu a * c).val ≤ gz N (natCastIdele k N₀ hN₀ * Me) a.val := by
  by_cases h : IsIntegralAdele₂ ((M₀' * X.ιu Me).val * (X.ιu a * c).val)
  · have h2 : IsIntegralAdele₂ ((natCastIdele k N₀ hN₀ * Me).val * a.val) := by
      rw [← hitg]
      have e1 : (M₀'⁻¹).val * M₀'.val = 1 := Units.inv_mul _
      have e2 : (c⁻¹).val * c.val = 1 := Units.inv_mul _
      have : X.ι ((natCastIdele k N₀ hN₀ * Me).val * a.val) =
          (N₀ : Ad k') * (M₀'⁻¹ * c⁻¹).val * ((M₀' * X.ιu Me).val * (X.ιu a * c).val) := by
        rw [Units.val_mul, natCastIdele_val, map_mul, map_mul, map_natCast, Units.val_mul, Units.val_mul, Units.val_mul]
        show _ = (N₀ : Ad k') * ((M₀'⁻¹).val * (c⁻¹).val) * (M₀'.val * X.ι Me.val * (X.ι a.val * c.val))
        calc (N₀ : Ad k') * X.ι Me.val * X.ι a.val
            = (N₀ : Ad k') * X.ι Me.val * X.ι a.val * (((M₀'⁻¹).val * M₀'.val) * ((c⁻¹).val * c.val)) := by rw [e1, e2]; ring
          _ = _ := by ring
      rw [this]; exact isIntegralAdele_mul hcl h
    unfold gz
    rw [if_pos h, if_pos h2]
    have : pinf (X.ιu a * c).val = X.ιE (pinf a.val) := by
      rw [Units.val_mul, map_mul, hc, mul_one]; exact X.inf _
    rw [this, X.iso]
  · unfold gz
    rw [if_neg h]
    exact decayWeight_nonneg₃ _ _ _

end GeneralLinearForms.Proofs₂.TestFunctionGauge
