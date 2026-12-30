import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.ScaledAdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalUnramifiedCharacters
open GeneralLinearForms.SphericalVectors GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.LocalZetaCharacterComponent

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → LocalZetaFunction.ScaledCharacterConductor → UnramifiedLocalAdditiveCharacter := by
  intro hbas hpsi hdif _ k _ _ v c hU
  have B := hbas k
  obtain ⟨D, hDD⟩ := hdif k
  have hcD : ‖pv v (algebraMap k (Ad k) c)‖ = ‖pv v D.val‖ := hU.2 D hDD v (by simp)
  obtain ⟨-, -, hD⟩ := hDD
  have hD0 : pv v D.val ≠ 0 := fun h => by
    have : pv v D.val * pv v D⁻¹.val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rw [h, zero_mul] at this; exact zero_ne_one this
  have hn : 0 < ‖pv v D.val‖ := norm_pos_iff.2 hD0
  have key : ∀ y : v.adicCompletion k, (∀ x, ‖x‖ ≤ 1 → psi (ev v (pv v D.val * (y * x))) = 1) ↔ ‖y‖ ≤ 1 := fun y => by
    rw [← hD v y]; simp only [mul_ev B]
  have nn : ∀ x : v.adicCompletion k, ‖pv v (algebraMap k (Ad k) c) * x / pv v D.val‖ = ‖x‖ := fun x => by
    rw [norm_div, norm_mul, hcD, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hn.ne']
  refine ⟨one_pos, fun x y => by rw [ev_add B, mul_add]; exact (hpsi k).1 _ _, fun x hx => ?_, fun x hx => ?_⟩
  · have := (key (pv v (algebraMap k (Ad k) c) * x / pv v D.val)).2 (by rw [nn]; exact hx) 1 (by rw [norm_one])
    rw [mul_one, mul_div_cancel₀ _ hD0] at this
    show psi (algebraMap k (Ad k) c * ev v x) = 1
    rwa [mul_ev B]
  · have := (not_congr (key (pv v (algebraMap k (Ad k) c) * x / pv v D.val))).2 (by rw [nn, not_le]; exact hx)
    push_neg at this
    obtain ⟨y, hy, hne⟩ := this
    refine ⟨y, hy, ?_⟩
    rw [← mul_assoc, mul_div_cancel₀ _ hD0, mul_assoc] at hne
    show psi (algebraMap k (Ad k) c * ev v (x * y)) ≠ 1
    rwa [mul_ev B]

end GeneralLinearForms.Proofs₂.SphericalUnramifiedCharacters
