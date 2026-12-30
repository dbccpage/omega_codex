import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralHeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem norm_unit_ae (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v a.val‖ = 1 := by
  filter_upwards [hb.ae a.val, hb.ae (a⁻¹).val] with v h1 h2
  have h : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, a.mul_inv, map_one, norm_one]
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg (pv v a.val), norm_nonneg (pv v (a⁻¹).val)]

theorem psi_zero (hpsi : St_psi) : psi (0 : Ad k) = 1 := by
  have := (hpsi k).2.2.2.1 0
  rwa [map_zero] at this

theorem psi_ne (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) {D : (Ad k)ˣ} (hD : IsDif D) : ¬ ∀ x : Ad k, psi x = 1 := by
  intro h
  have := (hq k).2.1
  obtain ⟨v⟩ : Nonempty (Pl k) := inferInstance
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have h1 : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
  have h2 : ‖(ϖ⁻¹).val‖ ≤ 1 := (hD.2.2 v (ϖ⁻¹).val).1 fun x _ => h _
  have h3 : ‖ϖ.val‖ * ‖(ϖ⁻¹).val‖ = 1 := by rw [← norm_mul, ϖ.mul_inv, norm_one]
  have h4 := (hq k).1 v
  rw [h1, _root_.zpow_neg, zpow_one] at h3
  have : (q v)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h4
  nlinarith [norm_nonneg (ϖ⁻¹).val, inv_pos.2 (by linarith : 0 < q v)]

theorem base_one {n : ℕ} {c : k} {D : (Ad k)ˣ} {S : Set (Pl k)} (h : ∀ w ∉ S, ‖pv w (algebraMap k (Ad k) c)‖ = ‖pv w D.val‖) :
    Base c D S (1 : Fin n → (Ad k)ˣ) := by
  intro i
  refine ⟨by simp, fun v _ => by simp, fun _ v hv => ?_⟩
  have : rt (1 : Fin n → (Ad k)ˣ) i = 1 := by simp [rt]
  rw [this, Units.val_one, mul_one]; exact h v hv

theorem ideleLogNorm_pow_modulus {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : ln (M ^ e) = e * ln M := by
  have hf : (Function.mulSupport fun v : Pl k => ‖pv v M.val‖).Finite :=
    S.finite_toSet.subset fun v hv => by
      by_contra hn
      exact hv (h.2.2 v hn)
  unfold ln
  simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.1, one_pow, map_one, one_mul]
  rw [← finprod_pow hf, Real.log_pow]

theorem modulus_pow₅ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : IsModulus₂ S (M ^ e) := by
  refine ⟨by simp [h.1], fun v => ?_, fun v hv => ?_⟩
  · simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · simp only [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem modulus_mul₁₁ {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by simp [h.1, h'.1], fun v => ?_, fun v hv => ?_⟩
  · simp only [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · simp only [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem modulus_univ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ Set.univ M := ⟨h.1, h.2.1, fun v hv => absurd trivial hv⟩

theorem near_mono {n : ℕ} {S : Set (Pl k)} {ε ε' : ℝ} {M : (Ad k)ˣ} {y : G k n} (he : ε ≤ ε') (h : Near S ε M y) : Near S ε' M y :=
  ⟨h.1.trans he, h.2⟩

theorem near_one {n : ℕ} (S : Set (Pl k)) {ε : ℝ} (he : 0 ≤ ε) (M : (Ad k)ˣ) : Near S ε M (1 : G k n) :=
  ⟨by simpa using he, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by simp⟩⟩

theorem one_le_lg₂ (hq : NumberFieldPlaces.St_q1) (S : Finset (Pl k)) : 1 ≤ lg S := by
  unfold lg
  have : 0 ≤ ∑ v ∈ S, Real.log (q v) := Finset.sum_nonneg fun v _ => Real.log_nonneg (by linarith [(hq k).1 v])
  linarith

end GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation
