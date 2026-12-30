import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaCharacterComponent
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem mul_ev {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (a : Ad k) (z : v.adicCompletion k) : a * ev v z = ev v (pv v a * z) := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (B.ev v z).1, (B.ev v _).1, mul_zero]
  · by_cases h : w = v
    · subst h; rw [map_mul, (B.ev w z).2.1, (B.ev w _).2.1]
    · rw [map_mul, (B.ev v z).2.2 w h, (B.ev v _).2.2 w h, mul_zero]

theorem ev_add {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_add, (B.ev v x).1, (B.ev v y).1, (B.ev v _).1, add_zero]
  · by_cases h : w = v
    · subst h; rw [map_add, (B.ev w x).2.1, (B.ev w y).2.1, (B.ev w _).2.1]
    · rw [map_add, (B.ev v x).2.2 w h, (B.ev v y).2.2 w h, (B.ev v _).2.2 w h, add_zero]

theorem chr0 (hbas : AdelicAnalysis.St_bas) (hpsi : AdelicAnalysis.St_psi) (hdif : AdelicAnalysis.St_dif) (k : Type) [Field k] [NumberField k] (v : Pl k) : ∃ ρ, Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ := by
  have B := hbas k
  obtain ⟨D, -, -, hD⟩ := hdif k
  have hD0 : pv v D.val ≠ 0 := fun h => by
    have : pv v D.val * pv v D⁻¹.val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rw [h, zero_mul] at this; exact zero_ne_one this
  have hn : 0 < ‖pv v D.val‖ := norm_pos_iff.2 hD0
  have key : ∀ y : v.adicCompletion k, (∀ x, ‖x‖ ≤ 1 → psi (ev v (pv v D.val * (y * x))) = 1) ↔ ‖y‖ ≤ 1 := fun y => by
    rw [← hD v y]; simp only [mul_ev B]
  refine ⟨‖pv v D.val‖, hn, fun x y => by rw [ev_add B]; exact (hpsi k).1 _ _, fun x hx => ?_, fun x hx => ?_⟩
  · have := (key (x / pv v D.val)).2 (by rw [norm_div]; exact (div_le_one hn).2 hx) 1 (by rw [norm_one])
    rwa [mul_one, mul_div_cancel₀ _ hD0] at this
  · have := (not_congr (key (x / pv v D.val))).2 (by rw [norm_div, not_le]; exact (one_lt_div hn).2 hx)
    push_neg at this
    obtain ⟨y, hy, hne⟩ := this
    refine ⟨y, hy, ?_⟩
    rwa [← mul_assoc, mul_div_cancel₀ _ hD0] at hne

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → ScaledCharacterConductor := by
  intro hbas hpsi hdif _ _ _ _ _ _ k _ _ v c hc
  have B := hbas k
  obtain ⟨ρ, hρ⟩ := chr0 hbas hpsi hdif k v
  have hc0 : (algebraMap k (v.adicCompletion k) c) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hc
  have hn : 0 < ‖algebraMap k (v.adicCompletion k) c‖ := norm_pos_iff.2 hc0
  have e : ∀ x : v.adicCompletion k, psi (algebraMap k (Ad k) c * ev v x) = psi (ev v (algebraMap k (v.adicCompletion k) c * x)) := fun x => by
    rw [mul_ev B, (B.alg c).2.1 v]
  refine ⟨ρ / ‖algebraMap k (v.adicCompletion k) c‖, div_pos hρ.pos hn, fun x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [e]; rw [mul_add]; exact hρ.add _ _
  · simp only [e]
    exact hρ.one _ (by rw [norm_mul, mul_comm]; exact (le_div_iff₀ hn).1 hx)
  · obtain ⟨y, hy, hne⟩ := hρ.non (algebraMap k (v.adicCompletion k) c * x) (by rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hn).1 hx)
    refine ⟨y, hy, ?_⟩
    simp only [e]; rwa [← mul_assoc]

end GeneralLinearForms.Proofs₂.LocalZetaCharacterComponent
