import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.FourLocalIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

namespace GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation

theorem prod_insert_update {ι : Type} {A B : ι → Type} (v : ι) (T : Finset ι) (hv : v ∉ T) (F : ∀ u, A u → B u → ℂ) (ν : ∀ u, A u) (x : A v) (ν' : ∀ u, B u) (y : B v)
    (cv : ℂ) (g : ι → ℂ) (h1 : F v x y = cv) (h2 : ∀ u ∈ T, F u (ν u) (ν' u) = g u) :
    ∏ u ∈ insert v T, F u (Function.update ν v x u) (Function.update ν' v y u) = cv * ∏ u ∈ T, g u := by
  rw [Finset.prod_insert hv, Function.update_self, Function.update_self, h1]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have : u ≠ v := fun h => hv (h ▸ hu)
  rw [Function.update_of_ne this, Function.update_of_ne this, h2 u hu]

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem unit_condition_neg {c : k} {S : Set (Pl k)} (h : IsUnramifiedCharacterOff c S) : IsUnramifiedCharacterOff (-c) S :=
  ⟨neg_ne_zero.2 h.1, fun D hD u hu => by rw [map_neg, map_neg, norm_neg]; exact h.2 D hD u hu⟩

theorem exists_cutoff_localCharacter_eq_one (hb : St_bas) (hd : St_dif) (hcutv : ExistsCutoffVector) (l : Pl k) (c : k) (ϖ : (l.adicCompletion k)ˣ) (χ : (Ad k)ˣ →* ℂ) {S : Finset (Pl k)}
    (hU : IsUnramifiedCharacterOff c (S : Set (Pl k))) (hl : l ∉ S) (hm : 0 < m) (hϖ : Unif l ϖ)
    (hsm : ∃ t : l.adicCompletion k, t ≠ 0 ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1) :
    ∃ (μ : GL (Fin (m + 1)) (l.adicCompletion k) →₀ ℂ) (V : ℂ) (t : l.adicCompletion k), LocalIntegralIsConstantMultiple l ϖ c t μ V ∧
      ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1 := by
  obtain ⟨t, ht, hx⟩ := hsm
  obtain ⟨t', ht', h1, h2⟩ : ∃ t' : l.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ 1 ∧ ‖t'‖ ≤ ‖t‖ := by
    by_cases h : ‖t‖ ≤ 1
    · exact ⟨t, ht, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, norm_one.le, by rw [norm_one]; exact (not_le.1 h).le⟩
  have hU' : IsUnramifiedCharacterOff c ({l}ᶜ : Set (Pl k)) := ⟨hU.1, fun D hD u hu => by
    have : u = l := by simpa using hu
    subst this
    exact hU.2 D hD u (by simpa using hl)⟩
  have hp := (GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.dif_iff hb hd hU' 1).2 norm_one.le
  obtain ⟨μ, V, h⟩ := hcutv k l m c ϖ t' hU.1 hm hϖ ht' h1 fun x hx' => by
    have := hp x (hx'.trans h1)
    rwa [one_mul] at this
  exact ⟨μ, V, t', h, fun x hx' => hx x (hx'.trans h2)⟩

end GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation
