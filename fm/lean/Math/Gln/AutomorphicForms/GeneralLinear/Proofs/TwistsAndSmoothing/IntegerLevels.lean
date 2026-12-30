import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Moduli
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.WeakAdditive

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothingIntegerLevels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem nat_lt (B : AdeleComponentProperties k) (N : ℕ) (v : Pl k) (h : (N : 𝓞 k) ∈ v.asIdeal) :
    ‖(N : v.adicCompletion k)‖ < 1 := by
  have e : (N : v.adicCompletion k) = algebraMap k (v.adicCompletion k) ((N : 𝓞 k) : k) := by simp
  have hv : Valued.v (N : v.adicCompletion k) < 1 := by
    have hc : Valued.v (algebraMap k (v.adicCompletion k) ((N : 𝓞 k) : k)) = v.valuation k ((N : 𝓞 k) : k) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [e, hc]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem v _).2 h
  have key := ((B.nrm v 1).2.2 (N : v.adicCompletion k)).1
  rw [norm_one, map_one] at key
  exact lt_of_not_ge fun h' => (not_le.2 hv) (key.1 h')

theorem norm_pv_pos (M : (Ad k)ˣ) (v : Pl k) : 0 < ‖pv v M.val‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := congrArg (pv v) M.mul_inv
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GeneralLinearForms.TwistsAndSmoothing.IntegerLevelIdeleExists := by
  intro _ hb _ k _ _ N hN
  have B := hb k
  refine ⟨?_, ?_⟩
  · obtain ⟨M, h0, hv⟩ := GeneralLinearForms.Proofs₂.AdelicGroupComponents.mkM B Set.univ N hN
    exact ⟨M, h0, fun v => by rw [hv, if_pos (Set.mem_univ v)]⟩
  · intro S M hM hS
    have ex : ∀ v ∈ S, ∃ e : ℕ, ‖(N : v.adicCompletion k)‖ ^ e < ‖pv v M.val‖ := fun v hv =>
      exists_pow_lt_of_lt_one (norm_pv_pos M v) (nat_lt B N v (hS v hv))
    choose! e he using ex
    refine ⟨S.sup e, fun v => ?_⟩
    rw [norm_pow]
    have h1 : ‖(N : v.adicCompletion k)‖ ≤ 1 := GeneralLinearForms.Proofs₂.AdelicWeakApproximation.nat_le B N v
    by_cases hv : v ∈ S
    · have hle : e v ≤ S.sup e + 1 := (Finset.le_sup hv).trans (Nat.le_succ _)
      exact ((pow_le_pow_of_le_one (norm_nonneg _) h1 hle).trans (he v hv).le)
    · rw [hM.2.2 v (by simpa using hv)]
      exact pow_le_one₀ (norm_nonneg _) h1

end GeneralLinearForms.Proofs₂.SmoothingIntegerLevels
