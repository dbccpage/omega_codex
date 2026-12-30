import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Approximation.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.BandIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IdeleNorms.ScalarDeterminant
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIdentityVolume
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint (logDet_map_mul logDet_rational_eq_zero continuous_logDet_of_ideleLogNorm)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem ind_congr {α : Type} (s t : Set α) (x y : α) (h : x ∈ s ↔ y ∈ t) : s.indicator (1 : α → ℝ≥0∞) x = t.indicator 1 y := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun e => hx (h.2 e)]

theorem vol (kit : AdelicBasicFacts) (hm : 0 < m) (a : ℝ) : qm k m m {h | lnd h ∈ Set.Icc a (a + 1)} = qm k m m {h | lnd h ∈ Set.Icc (0 : ℝ) 1} := by
  have hl := kit.ln k
  have ms : ∀ a b : ℝ, MeasurableSet {h : G k m | lnd h ∈ Set.Icc a b} := fun a b => measurableSet_Icc.preimage (continuous_logDet_of_ideleLogNorm hl).measurable
  have hy : lnd (blockScalarDiagonal m (zr k (-a / m)) : G k m) = -a := by
    rw [GeneralLinearForms.GodementJacquet.ScalarMatrixDeterminant.lnd_dia_eq_mul_ln hl, (hl.zr _).1]; field_simp
  have h := (kit.right k m m (Set.indicator {h : G k m | lnd h ∈ Set.Icc (0 : ℝ) 1} 1) (measurable_one.indicator (ms 0 1))
    (fun γ g _ => by
      have e : lnd (rat γ * g) = lnd g := by rw [logDet_map_mul hl, logDet_rational_eq_zero hl, zero_add]
      exact ind_congr _ _ _ _ (by show lnd (rat γ * g) ∈ Set.Icc (0 : ℝ) 1 ↔ lnd g ∈ Set.Icc (0 : ℝ) 1; rw [e]))).1 (blockScalarDiagonal m (zr k (-a / m)))
  rw [lintegral_indicator_one (ms 0 1)] at h
  rw [← h, ← lintegral_indicator_one (ms a (a + 1))]
  refine lintegral_congr fun g => ?_
  refine ind_congr _ _ _ _ ?_
  show lnd g ∈ Set.Icc a (a + 1) ↔ lnd (g * blockScalarDiagonal m (zr k (-a / m))) ∈ Set.Icc (0 : ℝ) 1
  rw [logDet_map_mul hl, hy]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

theorem main : AdelicBasicFactsHold → RankinSelbergIntegrandIntegrable := by
  intro kit k _ _ _ _ m X φ hm hB hD hV cφ hφ g hg σ
  have hl := kit.ln k
  have cl : Continuous (lnd : G k m → ℝ) := continuous_logDet_of_ideleLogNorm hl
  obtain ⟨Cφ, hCφ⟩ := hφ
  obtain ⟨b₀, hb₀⟩ := hV g (ApproximationUniqueness.centreMirabolicSet_of_trivialOnSet hg)
  obtain ⟨ν, hν⟩ := exists_nat_gt (-σ)
  obtain ⟨C, r, hC⟩ := hD g hg.2 ν b₀
  have c0 : (col m (0 : Fin m → Ad k) : G k (m + 1)) = 1 := by
    have := ((kit.mat (Ad k) (m + 1)).col m (0 : Fin m → Ad k) 0).2.1
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have cΦ : Continuous X.Φ := hB.mg.choose_spec.1
  have cu : Continuous fun h : G k m => uh h * g := (GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_adelicBlockEmbed).mul continuous_const
  set f : G k m → ℂ := fun h => X.Φ (uh h * g) * φ h * exp (σ * lnd h) with hf
  have cf : Continuous f := ((cΦ.comp cu).mul cφ).mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp cl)))
  have z : ∀ h, b₀ < lnd h → f h = 0 := fun h hh => by
    have := hb₀ h 0 hh
    rw [c0, one_mul] at this
    simp only [hf, this, zero_mul]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |C * nm (1 : GL (Fin (m + 1)) (EE k)) ^ r| * |Cφ| := ⟨_, rfl⟩
  have bd : ∀ h, lnd h ≤ b₀ → ‖f h‖ ≤ K * Real.exp ((ν + σ) * lnd h) := fun h hh => by
    have h1 := hC 1 h hh
    rw [map_one, one_mul] at h1
    simp only [hf, norm_mul]
    have e1 : ‖exp ((σ : ℂ) * (lnd h : ℂ))‖ = Real.exp (σ * lnd h) := by rw [← ofReal_mul, ← ofReal_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [e1, add_mul, Real.exp_add]
    have h2 : ‖X.Φ (uh h * g)‖ ≤ |C * nm 1 ^ r| * Real.exp (ν * lnd h) := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have h3 : ‖φ h‖ ≤ |Cφ| := (hCφ h).trans (le_abs_self _)
    calc ‖X.Φ (uh h * g)‖ * ‖φ h‖ * Real.exp (σ * lnd h) ≤ (|C * nm 1 ^ r| * Real.exp (ν * lnd h)) * |Cφ| * Real.exp (σ * lnd h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = K * (Real.exp (ν * lnd h) * Real.exp (σ * lnd h)) := by rw [hK]; ring
  have hc : 0 < (ν : ℝ) + σ := by linarith
  have K0 : 0 ≤ K := hK ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  set A : ℕ → Set (G k m) := fun n => {h | lnd h ∈ Set.Icc (b₀ - (n + 1)) (b₀ - (n + 1) + 1)} with hA
  have mA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_Icc.preimage cl.measurable
  have fin : qm k m m {h | lnd h ∈ Set.Icc (0 : ℝ) 1} < ⊤ := ((kit.band k m hm).1 0 1)
  have vA : ∀ n, qm k m m (A n) = qm k m m {h | lnd h ∈ Set.Icc (0 : ℝ) 1} := fun n => vol kit hm _
  have bA : ∀ n, ∀ h ∈ A n, ‖f h‖ ≤ K * Real.exp ((ν + σ) * b₀) * Real.exp (-(ν + σ)) ^ n := fun n h hh => by
    have h2 : lnd h ≤ b₀ - n := by have := hh.2; linarith
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine (bd h (by linarith)).trans ?_
    have e : K * Real.exp ((ν + σ) * b₀) * Real.exp (-(ν + σ)) ^ n = K * Real.exp ((ν + σ) * (b₀ - n)) := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hc.le)) K0
  have iA : ∀ n, IntegrableOn f (A n) (qm k m m) := fun n =>
    Measure.integrableOn_of_bounded (by rw [vA]; exact fin.ne) cf.aestronglyMeasurable ((ae_restrict_iff' (mA n)).2 (Eventually.of_forall (bA n)))
  have hsum : Summable fun n => ∫ h in A n, ‖f h‖ ∂qm k m m := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (r := Real.exp (-((ν : ℝ) + σ))) (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left
        (K * Real.exp ((ν + σ) * b₀) * (qm k m m).real {h | lnd h ∈ Set.Icc (0 : ℝ) 1}))
    have := norm_setIntegral_le_of_norm_le_const (μ := qm k m m) (s := A n) (f := fun h => ‖f h‖) (by rw [vA n]; exact fin) (fun h hh => by rw [norm_norm]; exact bA n h hh)
    rw [Measure.real, vA n] at this
    refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
    rw [Measure.real]; ring
  have hU := integrableOn_iUnion_of_summable_integral_norm iA hsum
  refine (integrableOn_iff_integrable_of_support_subset fun h hh => ?_).1 hU
  have h1 : lnd h ≤ b₀ := by
    by_contra h2
    exact hh (z h (not_le.1 h2))
  obtain ⟨n, hn⟩ := exists_nat_gt (b₀ - lnd h - 1)
  have : ∃ n : ℕ, b₀ - lnd h - 1 ≤ n ∧ (n : ℝ) ≤ b₀ - lnd h := ⟨⌊b₀ - lnd h⌋₊, by
    have := Nat.lt_floor_add_one (b₀ - lnd h); linarith, Nat.floor_le (by linarith)⟩
  obtain ⟨n, h3, h4⟩ := this
  exact Set.mem_iUnion.2 ⟨n, ⟨by linarith, by linarith⟩⟩

end GeneralLinearForms.Proofs₂.BandIdentityVolume
