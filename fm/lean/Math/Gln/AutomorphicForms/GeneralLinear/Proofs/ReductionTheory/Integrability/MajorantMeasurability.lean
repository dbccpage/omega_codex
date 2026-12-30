import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MeasurableMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem diagonal_inv_eq_inv_diagonal₂ {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) : (dg t⁻¹ : GL (Fin n) R) = (dg t)⁻¹ := by
  apply Units.ext
  rfl

theorem diagonalGL_one₅ {R : Type} [CommRing R] {n : ℕ} : (dg (1 : Fin n → Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  simp [dg]

theorem mirabolic_of_mirabolic_zero {R : Type} [CommRing R] {n : ℕ} (p : ℕ) {g : GL (Fin n) R} (h : IsUnipotentFromRow 0 g) : IsUnipotentFromRow p g :=
  fun a b _ hb => h a b (Nat.zero_le _) hb

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem continuous_diagonal_idele : Continuous (dg : (Fin n → (Ad k)ˣ) → G k n) := by
  rw [Units.continuous_iff]
  constructor
  · exact Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i))
  · exact Continuous.matrix_diagonal (continuous_pi fun i =>
      Units.continuous_val.comp (continuous_inv.comp (continuous_apply i)))

def EE' (C : ℝ) : Set (G k n) := {g | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C}

theorem diagonal_inv_mul_mem_unipotentBounded (hm : MatApi (Ad k) n) (ho : OmApi k n) {C : ℝ} (y o : G k n) (t c : Fin n → (Ad k)ˣ) (hy : Uni y)
    (hoo : o ∈ BoundedEntriesSet₂ C) (hc : dg c ∈ (BoundedEntriesSet₂ 2 : Set (G k n))) : dg (t * c)⁻¹ * (y * dg t * o) ∈ (EE' (n * 2 * C) : Set (G k n)) := by
  refine ⟨(dg (t * c))⁻¹ * y⁻¹ * dg (t * c), ?_, ?_⟩
  · rw [(hm.z0 _).2.1]
    exact hm.dg.2.2.2 0 _ _ ((hm.zs 0).2.2 _ (((hm.z0 _).2.1).1 hy))
  · have e : (dg (t * c))⁻¹ * y⁻¹ * dg (t * c) * (dg (t * c)⁻¹ * (y * dg t * o)) = (dg c)⁻¹ * o := by
      rw [diagonal_inv_eq_inv_diagonal₂, hm.dg.1]; group
    rw [e]
    exact ((ho.mul 2 C _ hc).1 |> fun h => (ho.mul 2 C _ h).2 o hoo)

theorem indicator_unipotentBounded_invariant (hm : MatApi (Ad k) n) (C : ℝ) : IsInvariantUnipotentTrivialColumns 0 ((EE' C : Set (G k n)).indicator fun _ => (1 : ℝ≥0∞)) := by
  intro y g hy
  have : (y * g ∈ (EE' C : Set (G k n))) ↔ g ∈ (EE' C : Set (G k n)) := by
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨z * y, ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ (((hm.z0 _).2.1).1 hz) hy), by rwa [mul_assoc]⟩
    · rintro ⟨z, hz, h⟩
      refine ⟨z * y⁻¹, ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ (((hm.z0 _).2.1).1 hz) ((hm.zs 0).2.2 _ hy)), by simpa [mul_assoc] using h⟩
  by_cases h : g ∈ (EE' C : Set (G k n))
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.1 h'))]

theorem logNorm_inv_eq_neg_logNorm (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = -ln a := by
  have h1 : ln (1 : (Ad k)ˣ) = 0 := by have := hl.mul 1 1; rw [mul_one] at this; linarith
  have := hl.mul a⁻¹ a
  rw [inv_mul_cancel, h1] at this; linarith

variable [AdeleTopologyProperties k]

theorem meas2 {F : (Fin n → (Ad k)ˣ) → ℝ≥0∞} (hF : Measurable F) {E : Set (G k n)} (hE : MeasurableSet E) :
    Measurable (fun x : (Fin n → (Ad k)ˣ) × G k n => F x.1 * E.indicator (fun _ => (1 : ℝ≥0∞)) (dg x.1⁻¹ * x.2)) := by
  have c : Continuous fun x : (Fin n → (Ad k)ˣ) × G k n => dg x.1⁻¹ * x.2 :=
    (continuous_diagonal_idele.comp (continuous_inv.comp continuous_fst)).mul continuous_snd
  exact (hF.comp measurable_fst).mul ((measurable_const.indicator hE).comp c.measurable)

end GeneralLinearForms.Proofs₂.MeasurableMajorant
