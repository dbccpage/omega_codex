import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.UnramifiedAdditiveCharacterProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem mul_ev (Bs : AdeleComponentProperties k) (v : Pl k) (D : Ad k) (z : v.adicCompletion k) : D * ev v z = ev v (pv v D * z) := by
  refine Bs.ext _ _ (by rw [map_mul, (Bs.ev v _).1, (Bs.ev v _).1, mul_zero]) fun w => ?_
  by_cases h : w = v
  · subst h; rw [map_mul, (Bs.ev w _).2.1, (Bs.ev w _).2.1]
  · rw [map_mul, (Bs.ev v _).2.2 w h, (Bs.ev v _).2.2 w h, mul_zero]

theorem dif_le (Bs : AdeleComponentProperties k) (v : Pl k) {D D' : (Ad k)ˣ} (h : IsDif D) (h' : IsDif D') : ‖pv v D.val‖ ≤ ‖pv v D'.val‖ := by
  have d0 : pv v D'.val ≠ 0 := (D'.isUnit.map (pv v)).ne_zero
  have p1 := (h.2.2 v 1).2 (by simp)
  have := (h'.2.2 v ((pv v D'.val)⁻¹ * pv v D.val)).1 fun x hx => by
    have := p1 x hx
    rw [mul_ev Bs] at this ⊢
    rw [← this]
    congr 2
    field_simp
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 d0), mul_one] at this
  exact this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ExistsUnramifiedAdditiveCharacter := by
  intro hb _ dif k _ _ v
  have Bs := hb k
  obtain ⟨D₀, hD₀⟩ := dif k
  have d0 : pv v D₀.val ≠ 0 := (D₀.isUnit.map (pv v)).ne_zero
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have π0 : π ≠ 0 := fun e => by rw [e, map_zero] at hπ; exact WithZero.exp_ne_zero.symm hπ
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v (pv v D₀.val) = WithZero.exp (-j) :=
    ⟨-WithZero.log (Valued.v (pv v D₀.val)), by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 d0)]⟩
  refine ⟨π ^ j, zpow_ne_zero _ π0, fun D hD u hu => ?_⟩
  have e : u = v := by simpa using hu
  subst e
  rw [le_antisymm (dif_le Bs u hD hD₀) (dif_le Bs u hD₀ hD), ((Bs.nrm u _).2.1 j).1 hj, (Bs.alg _).2.1]
  refine ((Bs.nrm u _).2.1 j).1 ?_
  show Valued.v ((π ^ j : k) : u.adicCompletion k) = _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp

end GeneralLinearForms.Proofs₂.UnramifiedAdditiveCharacterProof
