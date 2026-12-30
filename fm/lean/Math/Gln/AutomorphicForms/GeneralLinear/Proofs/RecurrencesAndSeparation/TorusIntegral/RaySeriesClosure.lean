import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceNormality
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.Admissibility

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceTranslateAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem normCpow_place_ne_zero (v : Pl k) (s : ℂ) : qs v s ≠ 0 := by
  have q0 : (q v : ℂ) ≠ 0 := by
    unfold q
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  simp [qs, Complex.cpow_eq_zero_iff, q0]

theorem act_mapDomain_mul_right {H : Type} [Group H] (ν : H →₀ ℂ) (κ : H) (Λ : H → ℂ) : act (ν.mapDomain (· * κ)) Λ = act ν fun g => Λ (g * κ) := by
  funext g
  unfold act
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intros; ring)]
  simp [mul_assoc]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → RaySeriesSumClosure := by
  intro hb hc k _ _ v n ϖ t
  refine ⟨⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, 0, fun i => i.elim0, fun Λ _ _ s _ => by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro 𝓘 𝓘' ⟨N, m, ν, N', m', ν', σ, hf, h⟩ ⟨N₂, m₂, ν₂, N₂', m₂', ν₂', σ₂, hf₂, h₂⟩
    refine ⟨N + N₂, Fin.append m m₂, Fin.append ν ν₂, N' + N₂', Fin.append m' m₂', Fin.append ν' ν₂', max σ σ₂, fun i => ?_, fun Λ hW hL s hs => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hf i
      · rw [Fin.append_right]; exact hf₂ i
    · beta_reduce
      rw [h Λ hW hL s (lt_of_le_of_lt (le_max_left _ _) hs), h₂ Λ hW hL s (lt_of_le_of_lt (le_max_right _ _) hs), Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring
  · rintro 𝓘 c e ⟨N, m, ν, N', m', ν', σ, hf, h⟩
    refine ⟨N, fun i => e + m i, fun i => c • ν i, N', fun i => e + m' i, fun i => c • ν' i, σ, fun i Λ hL u hu g => ?_, fun Λ hW hL s hs => ?_⟩
    · rw [act_smul_left]
      show c * act (ν i) Λ (g * blockScalarDiagonal 1 u) = c * act (ν i) Λ g
      rw [hf i Λ hL u hu g]
    · beta_reduce
      rw [h Λ hW hL s hs, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_add₀ (normCpow_place_ne_zero v s), act_smul_left]
        have : ∀ j : ℕ, qs v s ^ j * (√(q v) ^ (j * (n - 1)) * (c • act (ν i) Λ) (blockScalarDiagonal 1 (ϖ ^ j))) = c * (qs v s ^ j * (√(q v) ^ (j * (n - 1)) * act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j)))) := fun j => by
          show _ * (_ * (c * _)) = _
          ring
        simp only [this, tsum_mul_left]
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_add₀ (normCpow_place_ne_zero v s), act_smul_left]
        show _ = _ * (c * _)
        ring
  · rintro 𝓘 κ hκ ⟨N, m, ν, N', m', ν', σ, hf, h⟩
    refine ⟨N, m, fun i => (ν i).mapDomain (· * κ), N', m', fun i => (ν' i).mapDomain (· * κ), σ, fun i Λ hL u hu g => ?_, fun Λ hW hL s hs => ?_⟩
    · rw [act_mapDomain_mul_right]
      exact hf i _ (congruence_invariant_translate (hb k) (hc k n) hκ hL) u hu g
    · beta_reduce
      rw [h _ (wt_tr hW) (congruence_invariant_translate (hb k) (hc k n) hκ hL) s hs]
      simp only [act_mapDomain_mul_right]
  · rintro 𝓘 𝓘' σ₀ he ⟨N, m, ν, N', m', ν', σ, hf, h⟩
    exact ⟨N, m, ν, N', m', ν', max σ σ₀, hf, fun Λ hW hL s hs => by
      rw [he Λ hW hL s (lt_of_le_of_lt (le_max_right _ _) hs), h Λ hW hL s (lt_of_le_of_lt (le_max_left _ _) hs)]⟩

end GeneralLinearForms.Proofs₂.RecurrenceTranslateAction
