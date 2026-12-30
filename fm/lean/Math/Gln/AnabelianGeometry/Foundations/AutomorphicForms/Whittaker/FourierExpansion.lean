import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem fourier_expansion_implication_holds : FourOf := by
  intro hC hU hF ka K Om _ _ _ _ gen K0 om ψ k fr N φ hφ
  obtain ⟨hA, hc⟩ := (hC ka K Om gen K0 om ψ (k + 1) fr N φ).1.1 hφ
  have hM : IsMirabolicCuspidal₂ N φ := ⟨⟨hA.1, fun g hg γ _ h hh => hA.2 g hg γ (Subgroup.mem_top γ) h hh⟩,
    fun j h0 hj => hc j h0 (Nat.lt_succ_of_le hj)⟩
  obtain ⟨W, hW⟩ := hF ka K Om gen K0 om ψ k fr N φ hM
  refine ⟨W, hW, fun W' hW' => ?_⟩
  have h1 := (hU ka K Om gen K0 om ψ k fr φ W φ W' hW).2.1 (-1) hW'
  have h2 := (hU ka K Om gen K0 om ψ k fr _ _ φ W h1).1 (fun g _ => by simp)
  rw [neg_one_smul, neg_add_eq_zero] at h2
  exact h2.symm
end PadicSections.G.FunctionFieldLanglands.B2
