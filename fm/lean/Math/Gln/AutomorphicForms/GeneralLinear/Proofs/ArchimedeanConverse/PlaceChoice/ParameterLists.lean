import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PlaceChoice.SetsOfPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem quad_norm {K : Type} [Field K] [NumberField K] [Algebra k K] {κ : Pl k → ℂ} {T : Finset (Pl k)} (h : QuadLaw K κ T) (v : Pl k) (hv : v ∉ T) : ‖κ v‖ = 1 := by
  rcases h v hv with h | h <;> simp [h.1]

theorem eig {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  refine (S.finite_toSet).subset fun v hv => ?_
  by_contra hS
  exact hv ⟨a v, h v hS⟩

theorem split {α : Type} (M : Multiset α) (x : α) : ∃ L₀ : List α, ((L₀ ++ List.replicate (M.count x) x : List α) : Multiset α) = M := by
  refine ⟨(M.filter (¬ · = x)).toList, ?_⟩
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_replicate, ← Multiset.filter_eq', add_comm, Multiset.filter_add_not]

theorem lists {ι α : Type} (M : ι → Multiset α) (τ : ι) (x : α) : ∃ (R : ι → List α) (L₀ : List α), (∀ i, (R i : Multiset α) = M i) ∧ R τ = L₀ ++ List.replicate ((M τ).count x) x := by
  obtain ⟨L₀, h⟩ := split (M τ) x
  refine ⟨Function.update (fun i => (M i).toList) τ (L₀ ++ List.replicate ((M τ).count x) x), L₀, fun i => ?_, by simp⟩
  by_cases hi : i = τ
  · subst hi; simpa using h
  · simp [Function.update_of_ne hi]

end GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
