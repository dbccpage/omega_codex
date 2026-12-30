import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.FunctionalOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem getD_ne (β : List ℂ) (h0 : (0 : ℂ) ∉ β) (i : ℕ) : β.getD i 1 ≠ 0 := by
  by_cases hi : i < β.length
  · rw [List.getD_eq_getElem _ _ hi]
    intro h; exact h0 (h ▸ List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact one_ne_zero

theorem torusChar_multiplicative (v : Pl k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (β : List ℂ) (h0 : (0 : ℂ) ∉ β) : ChM v (chX v ξ β) := by
  refine ⟨fun i t t' => ?_, fun i t => ?_⟩
  · unfold chX IwahoriForms.chU
    have e1 : ((-Real.log ‖(t * t').val‖ / Real.log (q v) : ℝ) : ℂ) = ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) + ((-Real.log ‖t'.val‖ / Real.log (q v) : ℝ) : ℂ) := by
      rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 t.ne_zero) (norm_ne_zero_iff.2 t'.ne_zero), ← Complex.ofReal_add]; congr 1; ring
    rw [e1, Complex.cpow_add _ _ (getD_ne β h0 i), map_mul]; ring
  · unfold chX IwahoriForms.chU
    refine mul_ne_zero ?_ ?_
    · intro h
      have : ξ i t * ξ i t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [h, zero_mul] at this; exact zero_ne_one this
    · rw [Complex.cpow_def_of_ne_zero (getD_ne β h0 i)]; exact Complex.exp_ne_zero _

theorem torusChar_trivial_on_congruence (hbas : AdelicAnalysis.St_bas) (v : Pl k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (β : List ℂ) (t₁ : v.adicCompletion k) (ht : ‖t₁‖ < 1) (h : IsTrivialOnOneUnits v t₁ (fun i t => ξ i t)) : IsTrivialOnOneUnits v t₁ (chX v ξ β) := by
  intro i x hx
  have um : ∀ a b : v.adicCompletion k, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => (((hbas k).nrm v a).2.2 b).2
  have h1 : ‖x.val‖ ≤ 1 := by
    have := um (x.val - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (hx.trans ht.le) le_rfl)
  have h2 : 1 ≤ ‖x.val‖ := by
    have := um x.val (-(x.val - 1))
    rw [norm_neg] at this
    have e : x.val + -(x.val - 1) = 1 := by ring
    rw [e, norm_one] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd (h'.trans hx) (not_le.2 ht)
  unfold chX IwahoriForms.chU
  have h3 : ξ i x = 1 := h i x hx
  rw [h3, le_antisymm h1 h2]; simp

theorem e0Spec (hnrE : UnipotentSubgroupsCompact) (he0 : St_e0) (v : Pl k) (t₁ : v.adicCompletion k) (ht0 : t₁ ≠ 0) (ht : ‖t₁‖ < 1) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (hM : ChM v χ) (h1 : IsTrivialOnOneUnits v t₁ χ) :
    (∃ U, IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U (E0 (n := n) v t₁ χ)) ∧ HasLevelAlong v (MonoidHom.id _) t₁ (E0 (n := n) v t₁ χ) := by
  obtain ⟨U, hU, hUc⟩ := (hnrE k v n).2 t₁ ht.le
  have hUu : ∀ y ∈ U, Uni y := fun y hy => ((hU y).1 hy).1
  obtain ⟨⟨F, hs, hi, ho⟩, -, -⟩ := he0 k v n χ U hM hUu
  have hex : ∃ F, ∃ U, IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U F := ⟨F, U, hU, ⟨hi, ⟨hUu, hUc, t₁, ht0, fun y hy h => (hU y).2 ⟨hy, h⟩⟩, ho, hs⟩⟩
  have hsp := Classical.epsilon_spec hex
  refine ⟨hsp, ?_⟩
  obtain ⟨U', hU', hCT⟩ := hsp
  exact (he0 k v n χ U' hM hCT.uni.1).2.2 t₁ ht0 ht h1 hU' _ hCT

end GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter
