import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem glue : EigenformOfFormStatement → St_den → St_cen → CuspConstantTermsVanish → FormOfEigenformImplication → WeakProductsOverRat → St_uni → RepresentedSystemCompletion → CompletionEulerProductEquation → St_move → St_off → St_nz → St_t1 →
    St_step → St_cmp → St_fast → St_poly → St_exps → InfinitePlaceStep → St_end → RationalFieldConclusion := by
  intro toE den cen cu ofE wpr uni cpl nd move off nz t1 step cmp fast poly exps tinf fin F
  have key : ∀ (f : Form ℚ) S a, Par f S a → ∃ ρ : Param F.group f.n, ∀ᶠ v in cofinite, v ∉ S ∧ (∃ u, F.IsFrob v u) ∧
      ∀ u, F.IsFrob v u → (ρ u).val.charpoly.roots = a v := fun f S a h => by
    obtain ⟨E, hE⟩ := toE f S a h
    obtain ⟨ρ, hρ, -⟩ := F.cover f.n f.pos E
    exact ⟨ρ, (S.eventually_cofinite_notMem.and hρ).mono fun v ⟨hv, h1, h2⟩ => ⟨hv, h1, fun u hu => (h2 u hu).trans (hE v hv)⟩⟩
  have good : Good := by
    refine ⟨fun _ f _ hf => ?_, fun f S a h hu => ?_⟩
    · have hfin : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hf
      have : ∀ v, ∃ a, v ∉ hfin.toFinset → Sat v f.φ a := fun v => by
        by_cases h : ∃ a, Sat v f.φ a
        · exact h.imp fun _ h _ => h
        · exact ⟨0, fun h' => absurd (hfin.mem_toFinset.2 h) h'⟩
      choose a ha using this
      obtain ⟨ρ, hρ⟩ := key f _ a ha
      exact hρ.mono fun v ⟨hv, ⟨u, hu⟩, h⟩ => ⟨a v, ha v hv, h u hu ▸ uni _ (ρ u)⟩
    · obtain ⟨ρ, hρ⟩ := key f S a h
      exact off nd move S a (cpl uni F a ⟨_, ρ, hρ.mono fun v h => h.2.2⟩) hu
  exact fin good.1 (wpr F toE (ofE (cen den) cu)) (t1 nz good) (tinf (exps step cmp fast poly) good)

end GeneralLinearForms.LanglandsGroupStatements
