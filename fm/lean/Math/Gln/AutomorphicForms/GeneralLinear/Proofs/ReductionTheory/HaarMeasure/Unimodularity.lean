import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain RamanujanSelberg MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGLUnimodular
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

section ring
variable {R : Type} [CommRing R] {n : ℕ}

theorem invTranspose_involutive_apply (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g :=
  Units.ext (transpose_transpose _)

theorem invTranspose_map_mul (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h :=
  Units.ext (transpose_mul h.inv g.inv)

theorem invTranspose_diagonal₃ (t : Fin n → Rˣ) : transposeInverse₃ (dg t) = (dg t)⁻¹ :=
  Units.ext (diagonal_transpose _)

theorem continuous_invTranspose₅ [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (transposeInverse₃ : GL (Fin n) R → GL (Fin n) R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) R)).matrix_transpose
  · exact (Units.continuous_val (M := Matrix (Fin n) (Fin n) R)).matrix_transpose

def tE [TopologicalSpace R] [IsTopologicalRing R] : GL (Fin n) R ≃ₜ* GL (Fin n) R where
  toFun := transposeInverse₃
  invFun := transposeInverse₃
  left_inv := invTranspose_involutive_apply
  right_inv := invTranspose_involutive_apply
  map_mul' := invTranspose_map_mul
  continuous_toFun := continuous_invTranspose₅
  continuous_invFun := continuous_invTranspose₅
end ring

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem map_right (g : G k n) : (Measure.haar : Measure (G k n)).map (· * g) =
    Measure.modularCharacterFun g • (Measure.haar : Measure (G k n)) := by
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (Measure.haar : Measure (G k n)) g]
  exact Measure.isMulLeftInvariant_eq_smul _ _

theorem smul_cancel {a b : ℝ≥0} (h : a • (Measure.haar : Measure (G k n)) = b • Measure.haar) :
    a = b := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G k n)
  have h0 : (Measure.haar : Measure (G k n)) K ≠ 0 := (Measure.measure_pos_of_mem_nhds _ hK1).ne'
  have ht : (Measure.haar : Measure (G k n)) K ≠ ∞ := hK.measure_lt_top.ne
  have e : (a • (Measure.haar : Measure (G k n))) K = (b • (Measure.haar : Measure (G k n))) K := by rw [h]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  exact_mod_cast (ENNReal.mul_left_inj h0 ht).1 e

theorem modularCharacterFun_aut (φ : G k n ≃ₜ* G k n) (g : G k n) :
    Measure.modularCharacterFun (φ g) = Measure.modularCharacterFun g := by
  apply smul_cancel (k := k)
  have hc := mulEquivHaarChar_smul_map (Measure.haar : Measure (G k n)) φ
  have hφ : Measurable φ := φ.continuous.measurable
  have hm : ∀ x : G k n, Measurable (· * x) := fun x => measurable_mul_const x
  calc Measure.modularCharacterFun (φ g) • (Measure.haar : Measure (G k n))
      = (Measure.haar : Measure (G k n)).map (· * φ g) := (map_right _).symm
    _ = (mulEquivHaarChar φ • (Measure.haar : Measure (G k n)).map φ).map (· * φ g) := by rw [hc]
    _ = mulEquivHaarChar φ • ((Measure.haar : Measure (G k n)).map (· * g)).map φ := by
        rw [Measure.map_smul _ (hm _).aemeasurable, Measure.map_map (hm _) hφ, Measure.map_map hφ (hm _)]
        congr 2
        funext x
        simp [Function.comp, map_mul]
    _ = Measure.modularCharacterFun g • (mulEquivHaarChar φ • (Measure.haar : Measure (G k n)).map φ) := by
        rw [map_right, Measure.map_smul _ hφ.aemeasurable, smul_smul, smul_smul, mul_comm]
    _ = _ := by rw [hc]

theorem modularCharacterFun_dg_eq_one (t : Fin n → (Ad k)ˣ) : Measure.modularCharacterFun (dg t : G k n) = 1 := by
  have h1 := modularCharacterFun_aut (tE : G k n ≃ₜ* G k n) (dg t)
  have h2 : (tE : G k n ≃ₜ* G k n) (dg t) = (dg t)⁻¹ := invTranspose_diagonal₃ t
  rw [h2] at h1
  have h3 := Measure.modularCharacterFun_map_mul ((dg t : G k n)⁻¹) (dg t)
  rw [inv_mul_cancel, Measure.modularCharacterFun_map_one, h1] at h3
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by rw [sq]; exact h3.symm)

theorem modularCharacterFun_bounded_on_boundedSet (om : OmApi k n) (C : ℝ) :
    ∃ b : ℝ, ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), (Measure.modularCharacterFun o : ℝ) ≤ b := by
  have hK0 : (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ 2) ≠ 0 := (Measure.measure_pos_of_mem_nhds _ om.nhd).ne'
  have hKt : (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ 2) ≠ ∞ := (om.cpt 2).measure_lt_top.ne
  have hT : (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * 2 * C)) ≠ ∞ := (om.cpt _).measure_lt_top.ne
  refine ⟨((Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * 2 * C))).toReal /
    ((Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ 2)).toReal, fun o ho => ?_⟩
  have hmeas : MeasurableSet (BoundedEntriesSet₂ 2 : Set (G k n)) := (om.cpt 2).isClosed.measurableSet
  have e : ((Measure.haar : Measure (G k n)).map (· * o)) (BoundedEntriesSet₂ 2) =
      (Measure.modularCharacterFun o • (Measure.haar : Measure (G k n))) (BoundedEntriesSet₂ 2) := by rw [map_right]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  rw [Measure.map_apply (measurable_mul_const o) hmeas] at e
  have sub : (fun x => x * o) ⁻¹' (BoundedEntriesSet₂ 2 : Set (G k n)) ⊆ BoundedEntriesSet₂ (n * 2 * C) := by
    intro x hx
    have := (om.mul 2 C (x * o) hx).2 o⁻¹ (om.mul C C o ho).1
    simpa using this
  have le : (Measure.modularCharacterFun o : ℝ≥0∞) * (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ 2) ≤
      (Measure.haar : Measure (G k n)) (BoundedEntriesSet₂ (n * 2 * C)) := by
    rw [← e]; exact measure_mono sub
  rw [le_div_iff₀ (ENNReal.toReal_pos hK0 hKt)]
  have := ENNReal.toReal_mono hT le
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this

theorem main : St_mat → ReductionTheoryDef3 → St_iw → ReductionTheoryDef5 := by
  intro _ hom hiw k _ _ _ n
  have om := hom k n
  have pos : ∀ g : G k n, (0 : ℝ) < Measure.modularCharacterFun g := fun g => by
    exact_mod_cast Measure.modularCharacterFun_pos g
  have inv : ∀ o : G k n, (Measure.modularCharacterFun o⁻¹ : ℝ) = (Measure.modularCharacterFun o : ℝ)⁻¹ := by
    intro o
    have h3 := Measure.modularCharacterFun_map_mul o⁻¹ o
    rw [inv_mul_cancel, Measure.modularCharacterFun_map_one] at h3
    have h4 : (Measure.modularCharacterFun o⁻¹ : ℝ) * Measure.modularCharacterFun o = 1 := by
      exact_mod_cast h3.symm
    exact eq_inv_of_mul_eq_one_left h4
  have hf : (fun g : G k n => Real.log (Measure.modularCharacterFun g : ℝ)) = 0 := by
    refine (hiw k n).2 _ (fun g h => ?_) (fun C => ?_) (fun t => ?_)
    · simp only [Measure.modularCharacterFun_map_mul, NNReal.coe_mul]
      exact Real.log_mul (pos g).ne' (pos h).ne'
    · obtain ⟨b, hb⟩ := modularCharacterFun_bounded_on_boundedSet om C
      refine ⟨Real.log b, fun o ho => abs_le.2 ⟨?_, Real.log_le_log (pos o) (hb o ho)⟩⟩
      have hi := hb o⁻¹ (om.mul C C o ho).1
      rw [inv] at hi
      have := Real.log_le_log (inv_pos.2 (pos o)) hi
      rw [Real.log_inv] at this
      linarith
    · simp [modularCharacterFun_dg_eq_one t]
  have one : ∀ g : G k n, Measure.modularCharacterFun g = 1 := fun g => by
    have := Real.eq_one_of_pos_of_log_eq_zero (pos g) (congrFun hf g)
    exact_mod_cast this
  refine ⟨⟨fun g => by rw [map_right, one g, one_smul]⟩, continuous_invTranspose₅, ?_⟩
  have hc : mulEquivHaarChar (tE : G k n ≃ₜ* G k n) = 1 := by
    have h := mulEquivHaarChar_trans (φ := (tE : G k n ≃ₜ* G k n)) (ψ := tE)
    have e : (tE : G k n ≃ₜ* G k n).trans tE = ContinuousMulEquiv.refl _ :=
      ContinuousMulEquiv.ext fun x => invTranspose_involutive_apply x
    rw [e, mulEquivHaarChar_refl] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by rw [sq]; exact h.symm)
  refine ⟨continuous_invTranspose₅.measurable, ?_⟩
  have := mulEquivHaarChar_smul_map (Measure.haar : Measure (G k n)) tE
  rw [hc, one_smul] at this
  exact this

end GeneralLinearForms.Proofs₂.AdelicGLUnimodular
