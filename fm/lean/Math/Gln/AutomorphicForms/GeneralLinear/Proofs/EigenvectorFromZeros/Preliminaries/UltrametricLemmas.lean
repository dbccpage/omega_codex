import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.UniformiserExists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.AuxiliaryChoice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem prime_under (v : Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  have key : ∀ N : ℕ, N ≠ 0 → (N : 𝓞 k) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
    intro N
    induction N using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one =>
      intro _ h
      rw [Nat.cast_one] at h
      exact absurd ((Ideal.eq_top_iff_one _).2 h) v.isPrime.ne_top
    | prime_mul p a hp ih =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases v.isPrime.mem_or_mem h with h | h
      · exact ⟨p, hp, h⟩
      · exact ih (fun e => h0 (by rw [e, mul_zero])) h
  refine key (Ideal.absNorm v.asIdeal) ?_ (Ideal.absNorm_mem _)
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem not_two (u : Pl k) {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p') (h : (p : 𝓞 k) ∈ u.asIdeal) (h' : (p' : 𝓞 k) ∈ u.asIdeal) : False := by
  have hc : IsCoprime (p : ℤ) (p' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp').2 hne)
  obtain ⟨a, b, e⟩ := hc
  have e' : (a : 𝓞 k) * (p : 𝓞 k) + (b : 𝓞 k) * (p' : 𝓞 k) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
  exact v_ne u (e' ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ h) (u.asIdeal.mul_mem_left _ h'))
where v_ne (u : Pl k) (h : (1 : 𝓞 k) ∈ u.asIdeal) : False := u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem D_ev (hb : St_bas) (v : Pl k) (D : Ad k) (x : v.adicCompletion k) : D * ev v x = ev v (pv v D * x) := by
  refine (hb k).ext _ _ ?_ fun w => ?_
  · rw [map_mul, ((hb k).ev v _).1, ((hb k).ev v _).1, mul_zero]
  · rw [map_mul]
    by_cases hw : w = v
    · subst hw; rw [((hb k).ev w _).2.1, ((hb k).ev w _).2.1]
    · rw [((hb k).ev v _).2.2 w hw, ((hb k).ev v _).2.2 w hw, mul_zero]

theorem exists_level_and_uniformizer (hb : St_bas) (hq : NumberFieldPlaces.St_q1) (hd : AdelicAnalysis.St_dif) (v : Pl k) : ∃ δ ϖ : (v.adicCompletion k)ˣ, HasAddCharConductorMaximalIdeal v δ ∧ Unif v ϖ := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserExistence.unif_ex v
  obtain ⟨D, hD⟩ := hd k
  have hn : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((hb k).nrm v ϖ.val).2.1 1).1 hϖ
  have hq2 := (hq k).1 v
  refine ⟨Units.map (pv v).toMonoidHom D * ϖ⁻¹, ϖ, ⟨fun x hx => ?_, ?_⟩, hϖ⟩
  · have h1 : ‖(ϖ⁻¹).val * x‖ ≤ 1 := by
      have hv : Valued.v x ≤ Valued.v ϖ.val := by
        rw [hϖ, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
        have : ¬ (‖(1 : v.adicCompletion k)‖ ≤ ‖x‖) := by rw [norm_one]; exact not_le.2 hx
        rw [(((hb k).nrm v 1).2.2 x).1, map_one] at this
        simpa using this
      have := ((((hb k).nrm v x).2.2 ϖ.val).1).2 hv
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ϖ.ne_zero), mul_one]
      exact this
    have := (hD.2.2 v 1).2 (by rw [norm_one]) _ h1
    rw [one_mul, D_ev hb] at this
    rw [← this]; congr 2
    show pv v D.val * (ϖ⁻¹).val * x = _
    ring
  · have h := mt (hD.2.2 v (ϖ⁻¹).val).1 (by
      rw [Units.val_inv_eq_inv_val, norm_inv, hn, _root_.zpow_neg_one, inv_inv]; linarith)
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    refine ⟨x, hx, ?_⟩
    rw [D_ev hb] at hne
    convert hne using 3
    show pv v D.val * (ϖ⁻¹).val * x = _
    ring

theorem dif_uniq (hb : St_bas) {D D' : (Ad k)ˣ} (hD : IsDif D) (hD' : IsDif D') (v : Pl k) : ‖pv v D.val‖ = ‖pv v D'.val‖ := by
  have key : ∀ {D D' : (Ad k)ˣ}, IsDif D → IsDif D' → ‖pv v D.val‖ ≤ ‖pv v D'.val‖ := by
    intro D D' hD hD'
    have h0 : pv v D'.val ≠ 0 := (D'.isUnit.map (pv v)).ne_zero
    have h1 := (hD.2.2 v 1).2 (by rw [norm_one])
    have h2 := (hD'.2.2 v ((pv v D'.val)⁻¹ * pv v D.val)).1 (fun x hx => by
      rw [← h1 x hx, D_ev hb, D_ev hb]; congr 2; field_simp)
    rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h0), mul_one] at h2
  exact le_antisymm (key hD hD') (key hD' hD)

theorem iso (hb : St_bas) {v : Pl k} {x y : v.adicCompletion k} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · have := (((hb k).nrm v (x - y)).2.2 y).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := (((hb k).nrm v (y - x)).2.2 x).2
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h' | h'
    · exact absurd h' (not_le.2 h)
    · exact h'

end GeneralLinearForms.Proofs₂.AuxiliaryChoice
