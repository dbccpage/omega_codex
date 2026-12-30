import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

namespace GeneralLinearForms.Link.R

theorem VecP.fixed {k : Type} [Field k] [NumberField k] {n : ℕ} {e : Place k →₀ ℕ} {φ : G k n → ℂ} (h : HasLevel e φ) {v : Place k} (hv : e v = 0) :
    Fixed (congruence n {v} 0) φ := by
  rintro a ⟨h1, h2⟩
  refine h a ⟨fun w hw => h1 w fun ⟨u, _, hu⟩ => hw ⟨u, trivial, hu⟩, fun w => ⟨(h2 w).1, fun i j => ?_⟩⟩
  by_cases e' : w = v
  · subst e'; rw [hv]; exact (h2 w).2 i j
  · have := h1 (some w) (by simpa using e') i j
    have z : ((a.1 - 1) i j).2 w = 0 := sub_eq_zero.2 this
    rw [Divides, z, map_zero]
    exact zero_le

theorem s_vec : St_vec := by
  rintro cusp sat k _ _ _ F V ⟨P⟩ hV n σ h
  have M := hV.meaning n σ
  have hn := M.rank h
  have h1 : 1 ≤ n := hn ▸ P.rank_pos σ
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨e, he⟩ := (M.cuspidal φ hφ).level
  have (v : Place k) : ∃ α : Fin n → ℂ, F.α σ v = Finset.univ.val.map α := by
    have := (P.card_α σ v).trans hn
    induction hs : F.α σ v using Quotient.inductionOn with | h l =>
    rw [hs] at this
    obtain rfl : l.length = n := this
    exact ⟨l.get, by simp [Fin.univ_val_map]⟩
  choose α hα using this
  refine ⟨n, h1, ⟨_, e.support, α, cusp k n φ (M.cuspidal φ hφ) h0, fun v hv => ?_⟩, .of_forall hα⟩
  have hf := VecP.fixed he (Finsupp.notMem_support_iff.1 hv)
  exact sat k n h1 v φ (α v) hf fun j => hα v ▸ M.hecke v j φ hφ hf

end GeneralLinearForms.Link.R
