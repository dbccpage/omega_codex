import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.UnipotentStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightInvariantFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃ GeneralLinearForms.Proofs₂.EulerProductAllPlaces GeneralLinearForms.Proofs₂.EulerProductOnePlace

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem integral_quotient_mul_right [AdeleTopologyProperties k] (K : AdelicBasicFacts) (G' : G k n → ℂ) (hG : Measurable G') (hi : IsInvariantRationalUnipotentFromRow 0 G') (y : G k n) :
    (Integrable (fun h => G' (h * y)) (qm k n 0) ↔ Integrable G' (qm k n 0)) ∧ ∫ h, G' (h * y) ∂qm k n 0 = ∫ h, G' h ∂qm k n 0 := by
  have := K.trans _ _ (qm k n 0) (qm k n 0) (fun h => G' (h * y)) G' 1 one_pos (hG.comp (continuous_mul_const y).measurable) hG
    (fun φ hφ _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (K.right k n 0 (fun g => φ (G' g)) (hφ.comp hG) (fun γ g hγ => by simp only [hi γ g hγ])).1 y)
  simpa using this

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → ReductionTheory.St_eu1 → EigenvectorFromZeros.IntegralReductionToCongruenceLevel := by
  intro K h1 k _ _ _ J Sg u M' T c₁ f hu hM' hTK hcount hf fz fi
  have hmD : MeasurableSet (DD Sg (J + 1)) := measurableSet_domainAwayFromPlaces h1 Sg
  have hmD1 : MeasurableSet (DD (insert u Sg) (J + 1) ∩ U1 u M') := (measurableSet_domainAwayFromPlaces h1 _).inter (u1_open K u M').measurableSet
  have hD1D : DD (insert u Sg) (J + 1) ∩ U1 u M' ⊆ DD Sg (J + 1) := by
    rintro h ⟨ha, y, hy, hk⟩ w hw
    by_cases e : w = u
    · subst e; exact ⟨y, hy, hk.1⟩
    · exact ha w (fun x => (Finset.mem_insert.1 x).elim e hw)
  let E : GL (Fin (J + 1)) (u.adicCompletion k) → Set (G k (J + 1)) := fun κ =>
    DD Sg (J + 1) ∩ (fun h => h * finitePlaceEmbedding u κ) ⁻¹' (DD (insert u Sg) (J + 1) ∩ U1 u M')
  have hmE : ∀ κ, MeasurableSet (E κ) := fun κ => hmD.inter (hmD1.preimage (continuous_mul_const _).measurable)
  have key : ∀ h, (c₁ : ℂ) * (DD Sg (J + 1)).indicator f h = ∑ κ ∈ T, (E κ).indicator f h := by
    intro h
    by_cases hh : h ∈ DD Sg (J + 1)
    · obtain ⟨κ₀, hκ₀, hiff⟩ := mem_iff K Sg u hu M' h hh
      rw [Set.indicator_of_mem hh]
      have : ∀ κ ∈ T, (E κ).indicator f h = if K1 u M' (κ₀ * κ) then f h else 0 := fun κ hκ => by
        rw [Set.indicator_apply]
        exact if_congr ⟨fun x => (hiff κ (hTK κ hκ)).1 x.2, fun x => ⟨hh, (hiff κ (hTK κ hκ)).2 x⟩⟩ rfl rfl
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, hcount κ₀ hκ₀, nsmul_eq_mul]
    · rw [Set.indicator_of_notMem hh, mul_zero]
      exact (Finset.sum_eq_zero fun κ _ => Set.indicator_of_notMem (fun x => hh x.1) _).symm
  have hEinv : ∀ κ, IsInvariantRationalUnipotentFromRow 0 ((E κ).indicator f) := by
    intro κ γ g hγ
    have hν := unipotentRadical_zero_rational_of_mirabolic_zero K γ hγ
    have m : rat γ * g ∈ E κ ↔ g ∈ E κ := by
      refine and_congr (d_left K Sg _ _ hν) ?_
      show rat γ * g * finitePlaceEmbedding u κ ∈ DD (insert u Sg) (J + 1) ∩ U1 u M' ↔ g * finitePlaceEmbedding u κ ∈ DD (insert u Sg) (J + 1) ∩ U1 u M'
      rw [mul_assoc]
      exact and_congr (d_left K _ _ _ hν) (u1_left K u M' _ _ hν)
    simp only [Set.indicator_apply, m, fz (rat γ) g hν]
  have shift : ∀ κ ∈ T, (fun h => (E κ).indicator f (h * finitePlaceEmbedding u κ⁻¹)) =
      (DD (insert u Sg) (J + 1) ∩ U1 u M').indicator (fun h => f (h * finitePlaceEmbedding u κ⁻¹)) := by
    intro κ hκ
    funext h
    have e : h * finitePlaceEmbedding u κ⁻¹ * finitePlaceEmbedding u κ = h := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    have : h * finitePlaceEmbedding u κ⁻¹ ∈ E κ ↔ h ∈ DD (insert u Sg) (J + 1) ∩ U1 u M' :=
      ⟨fun hh => by have h2 : h * finitePlaceEmbedding u κ⁻¹ * finitePlaceEmbedding u κ ∈ DD (insert u Sg) (J + 1) ∩ U1 u M' := hh.2; rwa [e] at h2,
        fun hh => ⟨d_right K Sg u κ⁻¹ (inv_mem (hTK κ hκ)) h (hD1D hh), by
          show h * finitePlaceEmbedding u κ⁻¹ * finitePlaceEmbedding u κ ∈ DD (insert u Sg) (J + 1) ∩ U1 u M'
          rw [e]; exact hh⟩⟩
    simp only [Set.indicator_apply, this]
  have I1 : ∀ κ ∈ T, Integrable ((E κ).indicator f) (qm k (J + 1) 0) := fun κ _ =>
    (IntegrableOn.mono_set fi (fun h hh => hh.1)).integrable_indicator (hmE κ)
  have R := fun κ => integral_quotient_mul_right K _ (hf.indicator (hmE κ)) (hEinv κ) (finitePlaceEmbedding u κ⁻¹)
  have I2 : ∀ κ ∈ T, Integrable (fun h => f (h * finitePlaceEmbedding u κ⁻¹)) ((qm k (J + 1) 0).restrict (DD (insert u Sg) (J + 1) ∩ U1 u M')) := fun κ hκ => by
    have := (R κ).1.2 (I1 κ hκ)
    rw [shift κ hκ, integrable_indicator_iff hmD1] at this
    exact this
  refine ⟨hmD1, ?_⟩
  show (c₁ : ℂ) * ∫ h in DD Sg (J + 1), f h ∂qm k (J + 1) 0 =
    ∫ h in DD (insert u Sg) (J + 1) ∩ U1 u M', ∑ κ ∈ T, f (h * finitePlaceEmbedding u κ⁻¹) ∂qm k (J + 1) 0
  calc _ = ∫ h, (c₁ : ℂ) * (DD Sg (J + 1)).indicator f h ∂qm k (J + 1) 0 := by rw [integral_const_mul, integral_indicator hmD]
    _ = ∫ h, ∑ κ ∈ T, (E κ).indicator f h ∂qm k (J + 1) 0 := by simp only [key]
    _ = ∑ κ ∈ T, ∫ h, (E κ).indicator f h ∂qm k (J + 1) 0 := integral_finsetSum _ I1
    _ = ∑ κ ∈ T, ∫ h in DD (insert u Sg) (J + 1) ∩ U1 u M', f (h * finitePlaceEmbedding u κ⁻¹) ∂qm k (J + 1) 0 :=
      Finset.sum_congr rfl fun κ hκ => by rw [← (R κ).2, shift κ hκ, integral_indicator hmD1]
    _ = _ := (integral_finsetSum _ I2).symm

end GeneralLinearForms.Proofs₂.RightInvariantFunctions
