import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Periodicity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem exists_deep_common_modulus (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) (hwap : CongruenceSubgroupWeakApproximation) (S : Finset (Pl k)) (u u' : Pl k) (m₀ : G k m →₀ ℂ) (x₀ : G k m)
    {M₁ M₂ : (Ad k)ˣ} (hM₁ : IsModulus₂ (↑S : Set (Pl k)) M₁) (hM₂ : IsModulus₂ (↑S : Set (Pl k)) M₂) :
    ∃ M : (Ad k)ˣ, IsModulus₂ (insert u (insert u' (↑S : Set (Pl k)))) M ∧ (∀ v ∈ insert u (insert u' S), ‖pv v M.val‖ < 1) ∧
      Deep (insert u (insert u' S)) u u' m₀ x₀ M ∧ (∀ v, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖) ∧ (∀ v, ‖pv v M.val‖ ≤ ‖pv v M₂.val‖) := by
  have hST : (↑S : Set (Pl k)) ⊆ insert u (insert u' (↑S : Set (Pl k))) := fun v hv => Or.inr (Or.inr hv)
  obtain ⟨ε, ε0, hε⟩ := deep_ex Bs C hwap (insert u (insert u' S)) u u' (by simp) (by simp) m₀ x₀
  obtain ⟨M₀, hM₀, h0⟩ := exM Bs (insert u (insert u' S)) ε ε0
  rw [Finset.coe_insert, Finset.coe_insert] at hM₀
  have hM := modulus_mul₄ (modulus_mul₄ hM₀ (modulus_mono₄ hST hM₁)) (modulus_mono₄ hST hM₂)
  have nrm : ∀ v, ‖pv v (M₀ * M₁ * M₂).val‖ = ‖pv v M₀.val‖ * ‖pv v M₁.val‖ * ‖pv v M₂.val‖ := fun v => by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul]
  have l0 : ∀ v, ‖pv v (M₀ * M₁ * M₂).val‖ ≤ ‖pv v M₀.val‖ := fun v => by
    rw [nrm, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (hM₁.2.1 v) (norm_nonneg _) (hM₂.2.1 v))
  refine ⟨M₀ * M₁ * M₂, hM, fun v hv => (l0 v).trans_lt (h0 v hv).1, hε _ fun v hv => (l0 v).trans (h0 v hv).2, fun v => ?_, fun v => ?_⟩
  · rw [nrm]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hM₂.2.1 v)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hM₀.2.1 v))
  · rw [nrm]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hM₀.2.1 v) (norm_nonneg _) (hM₁.2.1 v))

theorem unramified_insert_insert {S : Finset (Pl k)} (u u' : Pl k) (h : IsUnramifiedCharacterOff (1 : k) (↑S : Set (Pl k))) :
    IsUnramifiedCharacterOff (1 : k) (↑(insert u (insert u' S) : Finset (Pl k)) : Set (Pl k)) :=
  ⟨h.1, fun D hD v hv => h.2 D hD v fun h' => hv (by rw [Finset.coe_insert, Finset.coe_insert]; exact Or.inr (Or.inr h'))⟩

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
