import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.DeterminantSlices.ExponentialIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantSlices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

variable (k n) in
def centralRealScalar (t : ℝ) : G k n := blockScalarDiagonal n (zr k (t / n))

theorem logNorm_pow₄ (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) (j : ℕ) : ln (a ^ j) = j * ln a := by
  induction j with
  | zero => have := hl.mul 1 1; simp only [mul_one] at this; simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
  | succ j ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem lnd_zz_eq_self (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (hn : 0 < n) (t : ℝ) : lnd (centralRealScalar k n t) = t := by
  unfold centralRealScalar lnd
  rw [hm.dg.2.2.1, hm.dg.2.1]
  have : ∏ i : Fin n, (if i.val < n then zr k (t / n) else 1) = zr k (t / n) ^ n := by simp
  rw [this, logNorm_pow₄ hl, (hl.zr _).1]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem measurable_logNormDet₂ (ho : OmApi k n) : Measurable (lnd : G k n → ℝ) := ho.lnd.1.measurable

variable [AdeleTopologyProperties k]

theorem lintegral_central_mul_invariant (hr : St_right) (t : ℝ) (f : G k n → ℝ≥0∞) (hf : Measurable f) (hi : ∀ (γ : GL (Fin n) k) g, f (rat γ * g) = f g) :
    ∫⁻ g, f (centralRealScalar k n t * g) ∂qm k n n = ∫⁻ g, f g ∂qm k n n := by
  simp_rw [centralRealScalar, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]
  exact (hr k n n f hf (fun γ g _ => hi γ g)).1 _

theorem fin_vol (hint : St_int) (hn : 0 < n) : ∃ B : ℝ, 0 ≤ B ∧ qm k n n {g | lnd g ∈ Set.Icc (0 : ℝ) 1} ≤ ENNReal.ofReal B := by
  obtain ⟨N, hN⟩ := hint k n n hn le_rfl
  obtain ⟨B, hB0, hB⟩ := hN 1
  refine ⟨B, hB0, ?_⟩
  have := hB 1 0 (fun _ => 1) (fun _ _ _ => rfl) (by
    intro y t o _ _
    have : (Finset.univ.filter fun i : Fin n => n ≤ i.val ∧ i.val < n) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun i _ h => by omega)
    rw [this]; simp)
  simpa using this

theorem pos (hq : ReductionTheoryDef4) (U : Set (G k n)) (hU : IsOpen U) (hne : U.Nonempty)
    (hinv : ∀ (γ : GL (Fin n) k) g, rat γ * g ∈ U ↔ g ∈ U) : 0 < qm k n n U := by
  obtain ⟨-, -, h3, -⟩ := hq k n n
  by_contra h0
  have h0 : qm k n n U = 0 := by simpa using h0
  have h1 := h3 (U.indicator 1) (measurable_one.indicator hU.measurableSet)
  rw [lintegral_indicator_one hU.measurableSet] at h1
  have h2 : (fun g => ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow n γ}, U.indicator (1 : G k n → ℝ≥0∞) (rat γ.1 * g)) =
      U.indicator (fun _ => ∑' γ : {γ : GL (Fin n) k // IsUnipotentFromRow n γ}, 1) := by
    funext g
    by_cases hg : g ∈ U
    · simp [Set.indicator_apply, hg, hinv]
    · simp [Set.indicator_apply, hg, hinv]
  rw [h2, lintegral_indicator hU.measurableSet, setLIntegral_measure_zero _ _ h0] at h1
  exact (hU.measure_pos _ hne).ne' h1

end GeneralLinearForms.Proofs₂.DeterminantSlices
