import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.ConstantTermIntegral

open NumberField RamanujanSelberg MeasureTheory

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

theorem isCusp_of_isCuspForm {n : ℕ} {φ : G ℚ n → ℂ} (h : IsCuspForm φ) : IsCusp φ := by
  have := s_Ra_adelesLocallyCompact ℚ
  refine ⟨h.ne, h.cont, h.bdd, h.inv, ?_⟩
  intro _ _ μ _ i hi hin g
  refine (integral_const_term h.cont h.bdd h.inv μ i g).trans ?_
  rw [((adelicAnalysis_cusp_holds ℚ n φ).1 h).2 i hi hin g, smul_zero]

theorem exists_list {n : ℕ} (a : Multiset ℂ) (h : a.card = n) : ∃ α : Fin n → ℂ, Finset.univ.val.map α = a := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep a
  have hl : l.length = n := h
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr hl, List.ofFn_get]
  rfl

theorem eigenformOfFormStatement_holds : EigenformOfFormStatement := by
  intro f S a h
  have : ∀ v, ∃ α : Fin f.n → ℂ, v ∉ S → Finset.univ.val.map α = a v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h' => absurd hv h'⟩
    · exact (exists_list _ (h v hv).1).imp fun _ e _ => e
  choose α hα using this
  refine ⟨⟨f.φ, S, α, isCusp_of_isCuspForm f.cusp, fun v hv => ⟨(h v hv).2.1, fun ϖ hϖ j _ hj g => ?_⟩⟩, hα⟩
  rw [← Finset.esymm_map_val, hα v hv]
  exact (h v hv).2.2 ϖ hϖ j hj g

end GeneralLinearForms.LanglandsGroupStatements
