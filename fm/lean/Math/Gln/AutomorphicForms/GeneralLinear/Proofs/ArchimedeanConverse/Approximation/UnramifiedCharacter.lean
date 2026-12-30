import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.UnramifiedAdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationUnramifiedCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {K : Type} [Field K] [NumberField K]

theorem mul_ev (hb : AdeleComponentProperties K) (D : Ad K) (u : Pl K) (z : u.adicCompletion K) : D * ev u z = ev u (pv u D * z) := by
  refine hb.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (hb.ev u z).1, (hb.ev u _).1, mul_zero]
  · by_cases h : v = u
    · subst h; rw [map_mul, (hb.ev v z).2.1, (hb.ev v _).2.1]
    · rw [map_mul, (hb.ev u z).2.2 v h, (hb.ev u _).2.2 v h, mul_zero]

theorem idele_component_ne_zero (D : (Ad K)ˣ) (u : Pl K) : pv u D.val ≠ 0 := by
  intro h
  have : pv u D.val * pv u (D⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem le_of (hb : AdeleComponentProperties K) {D D₀ : (Ad K)ˣ} (h : IsDif D) (h₀ : IsDif D₀) (u : Pl K) : ‖pv u D₀.val‖ ≤ ‖pv u D.val‖ := by
  have hd := idele_component_ne_zero D u
  have c0 : ∀ x : u.adicCompletion K, ‖x‖ ≤ 1 → psi (D₀.val * ev u (1 * x)) = 1 := (h₀.2.2 u 1).2 (by simp)
  have c1 : ∀ x : u.adicCompletion K, ‖x‖ ≤ 1 → psi (D.val * ev u (((pv u D.val)⁻¹ * pv u D₀.val) * x)) = 1 := fun x hx => by
    have := c0 x hx
    rw [mul_ev hb] at this ⊢
    rw [← this]; congr 2
    field_simp
  have := (h.2.2 u _).1 c1
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hd), mul_one] at this
  exact this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdditiveCharacterUnramifiedOffFinite := by
  intro hbas _ hdif K _ _
  have hb := hbas K
  obtain ⟨D₀, h₀⟩ := hdif K
  have hf : {v : Pl K | ¬ (‖pv v D₀.val‖ ≤ 1 ∧ ‖pv v (D₀⁻¹).val‖ ≤ 1)}.Finite := ((hb.ae D₀.val).and (hb.ae (D₀⁻¹).val))
  refine ⟨hf.toFinset, one_ne_zero, fun D hD u hu => ?_⟩
  have hu' : ‖pv u D₀.val‖ ≤ 1 ∧ ‖pv u (D₀⁻¹).val‖ ≤ 1 := by
    by_contra hc
    exact hu (by simpa using hc)
  have hm : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  have h1 : ‖pv u D₀.val‖ = 1 := by
    refine le_antisymm hu'.1 ?_
    by_contra hc
    push_neg at hc
    have : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ < 1 := by
      calc _ ≤ ‖pv u D₀.val‖ * 1 := mul_le_mul_of_nonneg_left hu'.2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hc
    linarith
  rw [map_one, map_one, norm_one, ← h1]
  exact le_antisymm (le_of hb hD h₀ u) (le_of hb h₀ hD u)

end GeneralLinearForms.Proofs₂.ApproximationUnramifiedCharacter
